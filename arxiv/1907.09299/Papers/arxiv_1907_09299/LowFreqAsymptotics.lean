module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomonori Fukushima, Ryo Ikehata, Hironori
   Michihisa, "Thresholds for low regularity solutions to wave equations with structural
   damping", arXiv:1907.09299, https://arxiv.org/abs/1907.09299, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124669. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_09299.LowFreqProfiles

import Papers.arxiv_1907_09299.AppendixBounds
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Higher-Order Low-Frequency Asymptotics for Structurally Damped Wave Kernels

Low-frequency $L^2(\overline{B}(0, 1))$ Taylor remainder estimates for the wave evolution kernels
$E_0(t, \xi)$ and $E_1(t, \xi)$, higher-order asymptotic expansions and little-$o$ decay rates in
weighted $L^{1,\gamma}(\mathbb{R}^n)$ spaces, and reusable low-ball profile bounds from Sections 4
and 5 of `main.tex` (`arXiv:1907.09299`) under standard Lean axioms.

## Main declarations

* `l2_closedBall_waveKernel₀_sub_sum_lowFreqTerm₀_le`,
  `l2_closedBall_waveKernel₁_sub_sum_lowFreqTerm₁_le`: $L^2(\overline{B}(0, 1))$ remainder bounds
  for the low-frequency Taylor expansions of $E_0(t, \xi)$ and $E_1(t, \xi)$.
* `l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀_le`,
  `tendsto_l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀`: higher-order
  low-frequency $O((1 + t)^{-n/8 - \gamma/4})$ and $o(t^{-n/8 - \gamma/4})$ asymptotics for
  $E_0(t, \xi)\widehat{u_0}(\xi) - A_0^{\lfloor\gamma\rfloor}(t, \xi)$.
* `l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁_le`,
  `tendsto_l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁`: higher-order
  low-frequency $O((1 + t)^{-n/8 + 1/4 - \gamma/4})$ and $o(t^{-n/8 + 1/4 - \gamma/4})$
  asymptotics for $E_1(t, \xi)\widehat{u_1}(\xi) - A_1^{\lfloor\gamma\rfloor}(t, \xi)$.
* `l2_closedBall_quartic_waveKernel₁_bochnerFourier_le`,
  `l2_closedBall_lowFreqProfileB₀_le`, `l2_closedBall_lowFreqProfileB₁_le`: reusable low-ball
  $L^2$ decay bounds for the quartic-damping initial-displacement term and homogeneous profile
  components $B_0^k$, $B_1^k$.

## Source correspondence

* `main.tex` (`arXiv:1907.09299v1`):
  * Section 4 (Theorem 4.1, Eq. (4.1)–(4.2)):
    `l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀_le`,
    `tendsto_l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀`.
  * Section 4 (Theorem 4.2, Eq. (4.3)–(4.5)):
    `l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁_le`,
    `tendsto_l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁`.
  * Section 5 (Lemma 5.1, Eq. (5.1)–(5.2)):
    `l2_closedBall_waveKernel₀_sub_sum_lowFreqTerm₀_le`,
    `l2_closedBall_waveKernel₁_sub_sum_lowFreqTerm₁_le`.

## Formalization notes

* See `LowFreqProfiles.lean` and `Moments.lean` regarding the $(2\pi)^{-n/2}$ Fourier
  normalization factor in `lowFreqProfileA₀`, `lowFreqProfileA₁`, `lowFreqProfileB₀`, and
  `lowFreqProfileB₁`.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Pointwise Real

namespace Papers.arxiv_1907_09299

section Helpers

private lemma ae_ne_zero_space {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
      (by simp only [finrank_euclideanSpace, Fintype.card_fin]; exact hn)
  exact compl_mem_ae_iff.2 (measure_singleton 0)

private lemma ae_ne_zero_closedBall {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)), ξ ≠ 0 :=
  ae_restrict_of_ae (ae_ne_zero_space hn)

private def lowFreqPhaseExpLocal {n : ℕ} (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (a : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi a : ℝ) : ℂ))

private lemma contDiffOn_lowFreqPhaseExpLocal {n : ℕ} (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ⊤ (lowFreqPhaseExpLocal t ξ) (Set.Ioo (-2) 2) :=
  (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_lowFreqPhi)))).cexp

private lemma iteratedDeriv_clm_local (L : ℂ →L[ℝ] ℝ) {f : ℝ → ℂ} {s : Set ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ⊤ f s) : ∀ (j : ℕ) {x : ℝ}, x ∈ s →
      iteratedDeriv j (fun t ↦ L (f t)) x = L (iteratedDeriv j f x)
  | 0, _, _ => by simp
  | j + 1, x, hx => by
      have hev : iteratedDeriv j (fun t ↦ L (f t)) =ᶠ[𝓝 x]
          fun t ↦ L (iteratedDeriv j f t) := by
        filter_upwards [hs.mem_nhds hx] with y hy
        exact iteratedDeriv_clm_local L hs hf j hy
      have hd : DifferentiableAt ℝ (iteratedDeriv j f) x :=
        ((hf.differentiableOn_iteratedDerivWithin (m := j) (by simp)
          hs.uniqueDiffOn x hx).differentiableAt (hs.mem_nhds hx)).congr_of_eventuallyEq <| by
          filter_upwards [hs.mem_nhds hx] with y hy
          exact (iteratedDerivWithin_of_isOpen hs hy).symm
      rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
      exact (L.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv

private lemma continuous_iteratedDeriv_lowFreqPhaseExpLocal_zero {n : ℕ} (j : ℕ) (t : ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      iteratedDeriv j (lowFreqPhaseExpLocal t ξ) 0) := by
  let g : ℝ → ℂ := fun a ↦ -Complex.I * ((deriv lowFreqPhi a : ℝ) : ℂ)
  have hg : ContDiffOn ℝ ⊤ g (Set.Ioo (-2) 2) :=
    contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_lowFreqPhi.deriv_of_isOpen isOpen_Ioo (by simp)))
  have hid : ∀ ξ : EuclideanSpace ℝ (Fin n),
      iteratedDeriv j (lowFreqPhaseExpLocal t ξ) 0 =
        (∑ p ∈ Finset.range (j + 1), ((t * ‖ξ‖ ^ 4 : ℝ) : ℂ) ^ p * odeIterCoeff g j p 0) *
          lowFreqPhaseExpLocal t ξ 0 := fun ξ ↦
    iteratedDeriv_eq_sum_odeIterCoeff isOpen_Ioo hg (fun x hx ↦ by
      have hd1 : HasDerivAt (fun y ↦ t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi y)
          (-(t * ‖ξ‖ ^ 4) * deriv lowFreqPhi x) x := by
        simpa using (((contDiffOn_lowFreqPhi.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
          (by simp)).hasDerivAt.const_mul (t * ‖ξ‖ ^ 4)).const_sub (t * ‖ξ‖)
      have hexp := ((hd1.ofReal_comp).const_mul Complex.I).cexp
      change HasDerivAt (lowFreqPhaseExpLocal t ξ)
        (Complex.exp (Complex.I * ↑(t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi x)) *
          (Complex.I * ↑(-(t * ‖ξ‖ ^ 4) * deriv lowFreqPhi x))) x at hexp
      convert hexp using 1; dsimp only [lowFreqPhaseExpLocal, g]; push_cast; ring) j (by norm_num)
  simp_rw [hid]
  refine (continuous_finsetSum _ fun p _ ↦ ?_).mul ?_
  · exact ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_norm.pow 4))).pow p).mul continuous_const
  · simp only [lowFreqPhaseExpLocal, lowFreqPhi_zero, mul_zero, sub_zero]
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_norm)))

private lemma measurable_lowFreqTerm₀ {n : ℕ} (k : ℕ) (t : ℝ) :
    Measurable (lowFreqTerm₀ k t : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have h0 : ∀ ξ : EuclideanSpace ℝ (Fin n),
      iteratedDeriv k (lowFreqAux₀ t ξ) 0 =
        Complex.reCLM (iteratedDeriv k (lowFreqPhaseExpLocal t ξ) 0) := fun ξ ↦ by
    have hre : lowFreqAux₀ t ξ = fun x ↦ Complex.reCLM (lowFreqPhaseExpLocal t ξ x) := by
      ext x; rw [Complex.reCLM_apply, lowFreqPhaseExpLocal, mul_comm, Complex.exp_mul_I,
        Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.I_re, Complex.sin_ofReal_im, Complex.I_im]; simp [lowFreqAux₀_def]
    rw [hre, iteratedDeriv_clm_local Complex.reCLM isOpen_Ioo
      (contDiffOn_lowFreqPhaseExpLocal t ξ) k (by norm_num)]
  rw [show (lowFreqTerm₀ k t : EuclideanSpace ℝ (Fin n) → ℝ) = fun ξ ↦
      Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
        ((Nat.factorial k : ℝ)⁻¹ * Complex.reCLM (iteratedDeriv k (lowFreqPhaseExpLocal t ξ) 0)) *
        ‖ξ‖ ^ (3 * k) from funext fun ξ ↦ by rw [lowFreqTerm₀_def, h0]]
  exact (((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 4))).mul
    (continuous_const.mul (Complex.reCLM.continuous.comp
      (continuous_iteratedDeriv_lowFreqPhaseExpLocal_zero k t)))).mul
    (continuous_norm.pow (3 * k))).measurable

private lemma measurable_lowFreqTerm₁ {n : ℕ} (k : ℕ) (t : ℝ) :
    Measurable (lowFreqTerm₁ k t : EuclideanSpace ℝ (Fin n) → ℝ) := by
  let w : ℝ → ℝ := fun y ↦ (Real.sqrt (4 - y ^ 2))⁻¹
  have hw_pos : ∀ y ∈ Set.Ioo (-2 : ℝ) 2, 0 < 4 - y ^ 2 := fun _ ha ↦ by nlinarith [ha.1, ha.2]
  have hw : ContDiffOn ℝ ⊤ w (Set.Ioo (-2) 2) :=
    ((contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt fun y ha ↦
      (hw_pos y ha).ne').inv fun y ha ↦ (Real.sqrt_pos.mpr (hw_pos y ha)).ne'
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    if ξ = 0 then 0 else
      Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * ((Nat.factorial k : ℝ)⁻¹ * ((2 / ‖ξ‖) *
        ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * iteratedDeriv m w 0 *
          Complex.imCLM (iteratedDeriv (k - m) (lowFreqPhaseExpLocal t ξ) 0))) * ‖ξ‖ ^ (3 * k)
  have hG_eq : (lowFreqTerm₁ k t : EuclideanSpace ℝ (Fin n) → ℝ) = G := by
    ext ξ; dsimp only [G]
    split_ifs with hξ
    · subst hξ; exact lowFreqTerm₁_zero_freq k t
    · rw [lowFreqTerm₁_def]; congr 3
      have him : ∀ x, (lowFreqPhaseExpLocal t ξ x).im =
          Real.sin (t * ‖ξ‖ - t * ‖ξ‖ ^ 4 * lowFreqPhi x) := fun x ↦ by
        rw [lowFreqPhaseExpLocal, mul_comm, Complex.exp_mul_I, Complex.add_im,
          Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im,
          Complex.sin_ofReal_im, Complex.I_re]; simp
      have haux : lowFreqAux₁ t ξ = fun x ↦ (2 / ‖ξ‖) *
          (w x * Complex.imCLM (lowFreqPhaseExpLocal t ξ x)) := funext fun x ↦ by
        rw [lowFreqAux₁_def, Complex.imCLM_apply, him]; dsimp only [w]; ring
      have hh : ContDiffOn ℝ ⊤ (fun y ↦ Complex.imCLM (lowFreqPhaseExpLocal t ξ y))
          (Set.Ioo (-2) 2) :=
        Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_lowFreqPhaseExpLocal t ξ)
      rw [haux, iteratedDeriv_const_mul_field, show (fun x ↦ w x *
          Complex.imCLM (lowFreqPhaseExpLocal t ξ x)) =
          w * (fun x ↦ Complex.imCLM (lowFreqPhaseExpLocal t ξ x)) from rfl,
        iteratedDeriv_mul ((hw.contDiffAt (isOpen_Ioo.mem_nhds (by norm_num))).of_le (by simp))
          ((hh.contDiffAt (isOpen_Ioo.mem_nhds (by norm_num))).of_le (by simp))]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [iteratedDeriv_clm_local Complex.imCLM isOpen_Ioo
        (contDiffOn_lowFreqPhaseExpLocal t ξ) (k - m) (by norm_num)]
  rw [hG_eq]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine (((Real.continuous_exp.comp (continuous_const.mul
    (continuous_norm.pow 4))).measurable.mul (measurable_const.mul
      ((measurable_const.div continuous_norm.measurable).mul
        (Finset.measurable_sum _ fun m _ ↦ ?_)))).mul (continuous_norm.pow (3 * k)).measurable)
  exact measurable_const.mul (Complex.imCLM.continuous.comp
    (continuous_iteratedDeriv_lowFreqPhaseExpLocal_zero (k - m) t)).measurable

private lemma continuous_bochnerFourier_ofReal {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL1Weighted n γ u) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ bochnerFourier (fun x ↦ (u x : ℂ)) ξ) := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (u x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (hu.integrable hγ)
  have hfn : (fun ξ ↦ bochnerFourier (fun x ↦ (u x : ℂ)) ξ) =
      fun ξ ↦ (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (𝓕 (fun x ↦ (u x : ℂ)) ((2 * Real.pi)⁻¹ • ξ)) := funext fun ξ ↦ by
    rw [bochnerFourier_eq_smul_fourier, finrank_euclideanSpace_fin, Complex.real_smul]
  rw [hfn]
  exact continuous_const.mul (hint.continuous_fourier.comp
    ((continuous_const (y := (2 * Real.pi)⁻¹)).smul continuous_id))

private lemma continuous_momentPoly {n k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL1Weighted n (k : ℝ) u) : Continuous (momentPoly n k u) := by
  have hraw : Continuous (momentPolyRaw n k u) := by
    rw [funext (momentPolyRaw_def n k u)]
    exact continuous_finsetSum _ fun α _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun j _ ↦ (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j))).pow (α j))
  rw [show momentPoly n k u = fun ξ ↦ (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
      momentPolyRaw n k u ξ from funext fun ξ ↦ by
      rw [momentPoly_eq_smul_momentPolyRaw hu ξ, Complex.real_smul]]
  exact continuous_const.mul hraw

private lemma memLp_closedBall_of_ae_le {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin n) → F} {g : EuclideanSpace ℝ (Fin n) → ℝ} {K M : ℝ}
    (hf_meas : AEStronglyMeasurable f
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hg_int : IntegrableOn (fun ξ ↦ g ξ ^ 2)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) volume)
    (hg_l2 : Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g ξ ^ 2) ≤ M)
    (hpt : ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)),
      0 ≤ g ξ ∧ ‖f ξ‖ ≤ K * g ξ) :
    MemLp f 2 (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
      IntegrableOn (fun ξ ↦ ‖f ξ‖ ^ 2)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f ξ‖ ^ 2) ≤
        K * M := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  have hsq_int : IntegrableOn (fun ξ ↦ ‖f ξ‖ ^ 2) B volume := by
    refine (hg_int.const_mul (K ^ 2)).mono' (hf_meas.norm.pow 2) ?_
    filter_upwards [hpt] with ξ ⟨_, hle⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow K (g ξ) 2)
  have hmem : MemLp f 2 (volume.restrict B) :=
    (memLp_two_iff_integrable_sq_norm hf_meas).2 hsq_int
  have hint_le : ∫ ξ in B, ‖f ξ‖ ^ 2 ≤ (K * M) ^ 2 := by
    have h1 : ∫ ξ in B, ‖f ξ‖ ^ 2 ≤ K ^ 2 * ∫ ξ in B, g ξ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_ae hsq_int (hg_int.const_mul (K ^ 2)) ?_
      filter_upwards [hpt] with ξ ⟨_, hle⟩
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow K (g ξ) 2)
    have h2 : ∫ ξ in B, g ξ ^ 2 ≤ M ^ 2 := by
      have hnn : 0 ≤ ∫ ξ in B, g ξ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      exact (Real.sq_sqrt hnn) ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) hg_l2 2
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg K)).trans_eq (mul_pow K M 2).symm)
  exact ⟨hmem, hsq_int, (Real.sqrt_le_sqrt hint_le).trans_eq (Real.sqrt_sq (mul_nonneg hK hM))⟩

private lemma sqrt_integral_norm_sq_eq_norm_toLp {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : MemLp f 2 (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f ξ‖ ^ 2) =
      ‖hf.toLp f‖ := by
  rw [← MemLp.norm_toLp_sq hf, Real.sqrt_sq (norm_nonneg _)]

private lemma memLp_closedBall_add {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → F} {b₁ b₂ : ℝ}
    (h1 : MemLp f₁ 2 (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f₁ ξ‖ ^ 2) ≤ b₁)
    (h2 : MemLp f₂ 2 (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f₂ ξ‖ ^ 2) ≤ b₂) :
    MemLp (fun ξ ↦ f₁ ξ + f₂ ξ) 2
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
      IntegrableOn (fun ξ ↦ ‖f₁ ξ + f₂ ξ‖ ^ 2)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖f₁ ξ + f₂ ξ‖ ^ 2) ≤ b₁ + b₂ := by
  have hm : MemLp (fun ξ ↦ f₁ ξ + f₂ ξ) 2 (volume.restrict (Metric.closedBall 0 1)) := h1.1.add h2.1
  refine ⟨hm, (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm, ?_⟩
  rw [sqrt_integral_norm_sq_eq_norm_toLp hm]
  have htoLp : hm.toLp (fun ξ ↦ f₁ ξ + f₂ ξ) = h1.1.toLp f₁ + h2.1.toLp f₂ := by
    ext1
    filter_upwards [hm.coeFn_toLp, Lp.coeFn_add (h1.1.toLp f₁) (h2.1.toLp f₂),
      h1.1.coeFn_toLp, h2.1.coeFn_toLp] with ξ ha hb hc hd
    rw [ha, hb, Pi.add_apply, hc, hd]
  rw [htoLp]
  refine (norm_add_le _ _).trans ?_
  rw [← sqrt_integral_norm_sq_eq_norm_toLp h1.1, ← sqrt_integral_norm_sq_eq_norm_toLp h2.1]
  exact add_le_add h1.2 h2.2

private lemma memLp_closedBall_finsetSum {n : ℕ} {ι F : Type*} [NormedAddCommGroup F]
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin n) → F} {b : ι → ℝ}
    (hf : ∀ i ∈ s,
      MemLp (f i) 2 (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f i ξ‖ ^ 2) ≤ b i) :
    MemLp (fun ξ ↦ ∑ i ∈ s, f i ξ) 2
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
      IntegrableOn (fun ξ ↦ ‖∑ i ∈ s, f i ξ‖ ^ 2)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖∑ i ∈ s, f i ξ‖ ^ 2) ≤ ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero, Real.sqrt_zero, le_refl, and_true]
      exact ⟨MemLp.zero', integrableOn_zero⟩
  | @insert a s ha ih =>
      obtain ⟨hm_s, _, hl_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.sum_insert ha] using
        memLp_closedBall_add (hf a (Finset.mem_insert_self a s)) ⟨hm_s, hl_s⟩

private lemma memLp_closedBall_add₃ {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f₁ f₂ f₃ : EuclideanSpace ℝ (Fin n) → F} {b₁ b₂ b₃ : ℝ}
    (h1 : MemLp f₁ 2 (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f₁ ξ‖ ^ 2) ≤ b₁)
    (h2 : MemLp f₂ 2 (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f₂ ξ‖ ^ 2) ≤ b₂)
    (h3 : MemLp f₃ 2 (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f₃ ξ‖ ^ 2) ≤ b₃) :
    MemLp (fun ξ ↦ f₁ ξ + f₂ ξ + f₃ ξ) 2
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
      IntegrableOn (fun ξ ↦ ‖f₁ ξ + f₂ ξ + f₃ ξ‖ ^ 2)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖f₁ ξ + f₂ ξ + f₃ ξ‖ ^ 2) ≤ b₁ + b₂ + b₃ := by
  obtain ⟨hm12, _, hl12⟩ := memLp_closedBall_add h1 h2
  exact memLp_closedBall_add ⟨hm12, hl12⟩ h3

private lemma tendsto_rpow_mul_one_add_rpow_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun t : ℝ ↦ t ^ a * (1 + t) ^ (-b)) atTop (𝓝 0) := by
  let K : ℝ := max 1 ((2 : ℝ) ^ (-b))
  have hlim : Tendsto (fun t : ℝ ↦ K * t ^ (a - b)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_rpow_neg_atTop (by linarith : 0 < b - a) |>.congr fun t ↦ by congr 1; ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht _) (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have h1 : (1 + t) ^ (-b) ≤ K * t ^ (-b) := by
      rcases le_or_gt 0 (-b) with hnb | hnb
      · calc
          (1 + t) ^ (-b) ≤ (2 * t) ^ (-b) := Real.rpow_le_rpow (by linarith) (by linarith) hnb
          _ = (2 : ℝ) ^ (-b) * t ^ (-b) := Real.mul_rpow zero_le_two ht0.le
          _ ≤ K * t ^ (-b) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht0.le _)
      · have hle1 : (1 + t) ^ (-b) ≤ t ^ (-b) :=
          Real.rpow_le_rpow_of_nonpos ht0 (by linarith) hnb.le
        calc
          (1 + t) ^ (-b) ≤ 1 * t ^ (-b) := by rw [one_mul]; exact hle1
          _ ≤ K * t ^ (-b) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _)
    calc
      t ^ a * (1 + t) ^ (-b) ≤ t ^ a * (K * t ^ (-b)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht0.le _)
      _ = K * (t ^ a * t ^ (-b)) := by ring
      _ = K * t ^ (a - b) := by rw [← Real.rpow_add ht0, sub_eq_add_neg]

private lemma mul_rpow_neg_quarter_four_local {t : ℝ} (ht : 0 < t) :
    t * (t ^ (-(1 / 4 : ℝ))) ^ 4 = 1 := by
  have : (t ^ (-(1 / 4 : ℝ))) ^ 4 = t ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul ht.le]; norm_num
  rw [this, Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']

private lemma tendsto_rescaled_taylor_remainder_l2 {n : ℕ} (hn : 1 ≤ n) {γ α : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 < (n : ℝ) + 2 * α) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL1Weighted n γ u) :
    Tendsto
      (fun t : ℝ ↦ t ^ ((n : ℝ) / 8 + α / 4) *
        Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          (‖ξ‖ ^ (α - γ) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) *
            ‖bochnerFourier (fun x ↦ (u x : ℂ)) ξ -
              ∑ q ∈ Finset.range (⌊γ⌋₊ + 1), momentPoly n q u ξ‖) ^ 2))
      atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let R_u : E → ℝ := fun ξ ↦
    ‖bochnerFourier (fun x ↦ (u x : ℂ)) ξ - ∑ q ∈ Finset.range (⌊γ⌋₊ + 1), momentPoly n q u ξ‖
  have hR_cont : Continuous R_u :=
    ((continuous_bochnerFourier_ofReal hγ hu).sub (continuous_finsetSum _ fun q hq ↦
      continuous_momentPoly (hu.mono ((Nat.cast_le.mpr
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))).trans (Nat.floor_le hγ))))).norm
  have hR_bd : ∀ ξ : E, R_u ξ ≤ 2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) * ‖ξ‖ ^ γ *
      l1WeightedNorm n γ u := fun ξ ↦ norm_bochnerFourier_sub_sum_momentPoly_le hγ hu ξ
  have hR_lim : Tendsto (fun ξ : E ↦ R_u ξ / ‖ξ‖ ^ γ) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
    have hlim :=
      MeasureTheory.tendsto_norm_bochnerFourier_sub_bochnerFourierTaylorPoly_div_norm_rpow
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable) hγ
        hu.integrable_rpow_mul_norm_ofReal
    exact hlim.congr fun ξ ↦ by dsimp only [R_u]; rw [sum_momentPoly_eq_bochnerFourierTaylorPoly]
  let C₀ : ℝ := 2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n γ u
  let bound : E → ℝ := fun η ↦ C₀ ^ 2 * (‖η‖ ^ (2 * α) * Real.exp (-(1 / 2) * ‖η‖ ^ 4))
  have hbound_int : Integrable bound volume :=
    (integrable_rpow_mul_exp_neg_fourth hn (by linarith) (by norm_num)).const_mul (C₀ ^ 2)
  let Φ : ℝ → E → ℝ := fun t η ↦
    (Metric.closedBall (0 : E) (t ^ (1 / 4 : ℝ))).indicator
      (fun η ↦ ‖η‖ ^ (2 * α) * Real.exp (-(1 / 2) * ‖η‖ ^ 4) *
        (R_u (t ^ (-(1 / 4 : ℝ)) • η) / ‖t ^ (-(1 / 4 : ℝ)) • η‖ ^ γ) ^ 2) η
  have hΦ_meas : ∀ᶠ t in atTop, AEStronglyMeasurable (Φ t) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    refine AEStronglyMeasurable.indicator ?_ measurableSet_closedBall
    have hsc : Continuous (fun η : E ↦ t ^ (-(1 / 4 : ℝ)) • η) :=
      (continuous_const (y := t ^ (-(1 / 4 : ℝ)))).smul continuous_id
    have hquot : Measurable (fun η : E ↦
        R_u (t ^ (-(1 / 4 : ℝ)) • η) / ‖t ^ (-(1 / 4 : ℝ)) • η‖ ^ γ) :=
      (hR_cont.comp hsc).measurable.div ((continuous_norm.comp hsc).measurable.pow_const γ)
    exact (((continuous_norm.measurable.pow_const (2 * α)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (continuous_norm.pow 4).measurable))).mul (hquot.pow_const (2 : ℕ))).aestronglyMeasurable
  have hΦ_bd : ∀ᶠ t in atTop, ∀ᵐ η ∂volume, ‖Φ t η‖ ≤ bound η := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    filter_upwards [ae_ne_zero_space hn] with η hη
    dsimp only [Φ, bound]
    by_cases hmem : η ∈ Metric.closedBall (0 : E) (t ^ (1 / 4 : ℝ))
    · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (by positivity)]
      have hsc_pos : 0 < ‖t ^ (-(1 / 4 : ℝ)) • η‖ ^ γ := Real.rpow_pos_of_pos
        (norm_pos_iff.mpr (smul_ne_zero (Real.rpow_pos_of_pos ht _).ne' hη)) γ
      have hdiv : R_u (t ^ (-(1 / 4 : ℝ)) • η) / ‖t ^ (-(1 / 4 : ℝ)) • η‖ ^ γ ≤ C₀ := by
        rw [div_le_iff₀ hsc_pos]; exact (hR_bd _).trans_eq (by dsimp only [C₀]; ring)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv 2)
        (by positivity)).trans_eq (by ring)
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg (sq_nonneg C₀)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg η) _) (Real.exp_pos _).le)
  have hΦ_lim : ∀ᵐ η ∂volume, Tendsto (fun t : ℝ ↦ Φ t η) atTop (𝓝 0) := by
    filter_upwards [ae_ne_zero_space hn] with η hη
    have hsmul_nhds : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ)) • η) atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa only [zero_smul] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).smul_const η, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact smul_ne_zero (Real.rpow_pos_of_pos ht _).ne' hη
    have hq_lim : Tendsto (fun t : ℝ ↦
        ‖η‖ ^ (2 * α) * Real.exp (-(1 / 2) * ‖η‖ ^ 4) *
          (R_u (t ^ (-(1 / 4 : ℝ)) • η) / ‖t ^ (-(1 / 4 : ℝ)) • η‖ ^ γ) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((hR_lim.comp hsmul_nhds).pow 2)
    refine hq_lim.congr' ?_
    filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
      (eventually_ge_atTop ‖η‖)] with t htη
    dsimp only [Φ]; rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr htη)]
  have hdct : Tendsto (fun t : ℝ ↦ ∫ η : E, Φ t η) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence bound hΦ_meas hΦ_bd hbound_int hΦ_lim
  have hsqrt_lim : Tendsto (fun t : ℝ ↦ Real.sqrt (∫ η : E, Φ t η)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hdct
  refine hsqrt_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  let R : ℝ := t ^ (-(1 / 4 : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos ht _
  let gₜ : E → ℝ := fun ξ ↦ (‖ξ‖ ^ (α - γ) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) * R_u ξ) ^ 2
  have hset : R • Metric.closedBall (0 : E) (t ^ (1 / 4 : ℝ)) = Metric.closedBall (0 : E) 1 := by
    ext ξ; constructor
    · rintro ⟨η, hη, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR_pos.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hη) hR_pos.le).trans_eq
        (by dsimp only [R]; rw [← Real.rpow_add ht]; norm_num)
    · intro hξ
      refine ⟨t ^ (1 / 4 : ℝ) • ξ, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg ht.le _) (mem_closedBall_zero_iff.mp hξ)
      · dsimp only [R]
        rw [smul_smul, ← Real.rpow_add ht, show -(1 / 4 : ℝ) + 1 / 4 = 0 by norm_num,
          Real.rpow_zero, one_smul]
  have hcomp := Measure.setIntegral_comp_smul_of_pos volume gₜ
    (Metric.closedBall (0 : E) (t ^ (1 / 4 : ℝ))) hR_pos
  rw [finrank_euclideanSpace_fin, smul_eq_mul, hset] at hcomp
  have hinv : ∫ ξ in Metric.closedBall (0 : E) 1, gₜ ξ =
      R ^ n * ∫ η in Metric.closedBall (0 : E) (t ^ (1 / 4 : ℝ)), gₜ (R • η) := by
    have h1 := congrArg (R ^ n * ·) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hR_pos.ne'), one_mul] at h1
    exact h1.symm
  have hind_eq : R ^ n * ∫ η in Metric.closedBall (0 : E) (t ^ (1 / 4 : ℝ)), gₜ (R • η) =
      t ^ (-((n : ℝ) / 4 + α / 2)) * ∫ η : E, Φ t η := by
    rw [← integral_indicator measurableSet_closedBall]
    have hae : (Metric.closedBall (0 : E) (t ^ (1 / 4 : ℝ))).indicator
        (fun η ↦ gₜ (R • η)) =ᵐ[volume] fun η ↦ R ^ (2 * α) * Φ t η := by
      filter_upwards [ae_ne_zero_space hn] with η hη
      dsimp only [Φ, gₜ]
      by_cases hmem : η ∈ Metric.closedBall (0 : E) (t ^ (1 / 4 : ℝ))
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
        have hRη_pos : 0 < ‖R • η‖ := by
          rw [norm_smul, Real.norm_of_nonneg hR_pos.le]; exact mul_pos hR_pos hη_pos
        have hexp_eq : Real.exp (-(1 / 4) * t * ‖R • η‖ ^ 4) ^ 2 =
            Real.exp (-(1 / 2) * ‖η‖ ^ 4) := by
          rw [norm_smul, Real.norm_of_nonneg hR_pos.le, mul_pow,
            show -(1 / 4) * t * (R ^ 4 * ‖η‖ ^ 4) = -(1 / 4) * (t * R ^ 4) * ‖η‖ ^ 4 by ring,
            mul_rpow_neg_quarter_four_local ht, mul_one, sq, ← Real.exp_add]
          congr 1; ring
        have hrpow_eq : (‖R • η‖ ^ (α - γ)) ^ 2 * R_u (R • η) ^ 2 =
            R ^ (2 * α) * ‖η‖ ^ (2 * α) * (R_u (R • η) / ‖R • η‖ ^ γ) ^ 2 := by
          have h1 : ‖R • η‖ ^ (α - γ) = R ^ α * ‖η‖ ^ α / ‖R • η‖ ^ γ := by
            rw [Real.rpow_sub hRη_pos]; congr 1
            rw [norm_smul, Real.norm_of_nonneg hR_pos.le, Real.mul_rpow hR_pos.le hη_pos.le]
          rw [h1, div_pow, mul_pow, ← Real.rpow_natCast (R ^ α) 2, ← Real.rpow_mul hR_pos.le,
            ← Real.rpow_natCast (‖η‖ ^ α) 2, ← Real.rpow_mul hη_pos.le]
          push_cast; rw [mul_comm α 2]; ring
        calc
          (‖R • η‖ ^ (α - γ) * Real.exp (-(1 / 4) * t * ‖R • η‖ ^ 4) * R_u (R • η)) ^ 2
            = ((‖R • η‖ ^ (α - γ)) ^ 2 * R_u (R • η) ^ 2) *
                Real.exp (-(1 / 4) * t * ‖R • η‖ ^ 4) ^ 2 := by ring
          _ = R ^ (2 * α) * (‖η‖ ^ (2 * α) * Real.exp (-(1 / 2) * ‖η‖ ^ 4) *
                (R_u (R • η) / ‖R • η‖ ^ γ) ^ 2) := by rw [hrpow_eq, hexp_eq]; ring
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]
    rw [integral_congr_ae hae, integral_const_mul, ← mul_assoc]
    congr 1; dsimp only [R]
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht]
    congr 1; ring
  have hpos_pow : t ^ (-((n : ℝ) / 4 + α / 2)) = (t ^ (-((n : ℝ) / 8 + α / 4))) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le]; congr 1; ring
  change Real.sqrt (∫ η : E, Φ t η) =
    t ^ ((n : ℝ) / 8 + α / 4) * Real.sqrt (∫ ξ in Metric.closedBall (0 : E) 1, gₜ ξ)
  rw [hinv, hind_eq, hpos_pow, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.rpow_nonneg ht.le _), ← mul_assoc, ← Real.rpow_add ht]
  simp

end Helpers

/-! ### 1. Low-Frequency Kernel Taylor Remainder Bounds in $L^2(\overline{B}(0, 1))$ -/

section KernelRemainderBounds

/-- Low-frequency $L^2(\overline{B}(0, 1))$ Taylor remainder estimate for the displacement kernel
$E_0(t, \xi)$: for every $n \ge 1$ and $k \in \mathbb{N}$, there exists $C > 0$ such that
$\|E_0(t, \cdot) - \sum_{p=0}^k \mathcal{L}_0^p(t, \cdot)\|_{L^2(\overline{B}(0, 1))} \le
C (1 + t)^{-n/8 - 3(k+1)/4}$ for all $t \ge 0$. -/
theorem l2_closedBall_waveKernel₀_sub_sum_lowFreqTerm₀_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ C > 0, ∀ t ≥ (0 : ℝ),
      IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          |waveKernel₀ t ξ - ∑ p ∈ Finset.range (k + 1), lowFreqTerm₀ p t ξ| ^ 2)
        (Metric.closedBall 0 1) volume ∧
      Real.sqrt
        (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          |waveKernel₀ t ξ - ∑ p ∈ Finset.range (k + 1), lowFreqTerm₀ p t ξ| ^ 2) ≤
        C * (1 + t) ^ (-(n : ℝ) / 8 - 3 * ((k : ℝ) + 1) / 4) := by
  obtain ⟨C₁, hC₁, hpt⟩ := abs_waveKernel₀_sub_sum_lowFreqTerm₀_le (n := n) k
  obtain ⟨C₂, hC₂, hl2⟩ := l2_closedBall_rpow_mul_exp_neg_le_of_nonneg hn
    (m := (3 * (k + 1) : ℝ)) (c := 1 / 4) (by positivity) (by norm_num)
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun t ht ↦ ?_⟩
  obtain ⟨hg_int, hg_l2⟩ := hl2 t ht
  have hf_meas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        waveKernel₀ t ξ - ∑ p ∈ Finset.range (k + 1), lowFreqTerm₀ p t ξ)
      (volume.restrict (Metric.closedBall 0 1)) :=
    (((continuous_waveKernel₀.comp (continuous_const.prodMk continuous_id)).measurable).sub
      (Finset.measurable_sum _ fun p _ ↦ measurable_lowFreqTerm₀ p t)).aestronglyMeasurable
  obtain ⟨_, hsq_int, hl2_bd⟩ := memLp_closedBall_of_ae_le hf_meas hC₁.le
    (mul_nonneg hC₂.le (Real.rpow_nonneg (by linarith) _)) hg_int hg_l2
    (by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
      refine ⟨mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (Real.exp_pos _).le, ?_⟩
      rw [Real.norm_eq_abs]
      refine (hpt ht (mem_closedBall_zero_iff.mp hξ)).trans_eq ?_
      have hpow : ‖ξ‖ ^ (3 * (k + 1)) = ‖ξ‖ ^ (3 * (k + 1) : ℝ) := by
        rw [← Real.rpow_natCast]; push_cast; rfl
      rw [hpow]; ring)
  simp only [Real.norm_eq_abs] at hsq_int hl2_bd
  exact ⟨hsq_int, hl2_bd.trans_eq (by ring)⟩

/-- Low-frequency $L^2(\overline{B}(0, 1))$ Taylor remainder estimate for the velocity kernel
$E_1(t, \xi)$: for every $n \ge 1$ and $k \in \mathbb{N}$, there exists $C > 0$ such that
$\|E_1(t, \cdot) - \sum_{p=0}^k \mathcal{L}_1^p(t, \cdot)\|_{L^2(\overline{B}(0, 1))} \le
C (1 + t)^{-n/8 + 1/4 - 3(k+1)/4}$ for all $t \ge 0$. -/
theorem l2_closedBall_waveKernel₁_sub_sum_lowFreqTerm₁_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ C > 0, ∀ t ≥ (0 : ℝ),
      IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          |waveKernel₁ t ξ - ∑ p ∈ Finset.range (k + 1), lowFreqTerm₁ p t ξ| ^ 2)
        (Metric.closedBall 0 1) volume ∧
      Real.sqrt
        (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          |waveKernel₁ t ξ - ∑ p ∈ Finset.range (k + 1), lowFreqTerm₁ p t ξ| ^ 2) ≤
        C * (1 + t) ^ (-(n : ℝ) / 8 + 1 / 4 - 3 * ((k : ℝ) + 1) / 4) := by
  obtain ⟨C₁, hC₁, hpt⟩ := abs_waveKernel₁_sub_sum_lowFreqTerm₁_le (n := n) k
  obtain ⟨C₂, hC₂, hl2⟩ := l2_closedBall_rpow_mul_exp_neg_le_of_nonneg hn
    (m := (3 * (k : ℝ) + 2)) (c := 1 / 4) (by positivity) (by norm_num)
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun t ht ↦ ?_⟩
  obtain ⟨hg_int, hg_l2⟩ := hl2 t ht
  have hf_meas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        waveKernel₁ t ξ - ∑ p ∈ Finset.range (k + 1), lowFreqTerm₁ p t ξ)
      (volume.restrict (Metric.closedBall 0 1)) :=
    (((continuous_waveKernel₁.comp (continuous_const.prodMk continuous_id)).measurable).sub
      (Finset.measurable_sum _ fun p _ ↦ measurable_lowFreqTerm₁ p t)).aestronglyMeasurable
  obtain ⟨_, hsq_int, hl2_bd⟩ := memLp_closedBall_of_ae_le hf_meas hC₁.le
    (mul_nonneg hC₂.le (Real.rpow_nonneg (by linarith) _)) hg_int hg_l2
    (by
      filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_ne_zero_closedBall hn]
        with ξ hξ hξ0
      refine ⟨mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (Real.exp_pos _).le, ?_⟩
      rw [Real.norm_eq_abs]
      refine (hpt ht hξ0 (mem_closedBall_zero_iff.mp hξ)).trans_eq ?_
      have hpow : ‖ξ‖ ^ (3 * k + 2) = ‖ξ‖ ^ (3 * (k : ℝ) + 2) := by
        rw [← Real.rpow_natCast]; push_cast; rfl
      rw [hpow]; ring)
  simp only [Real.norm_eq_abs] at hsq_int hl2_bd
  refine ⟨hsq_int, hl2_bd.trans_eq ?_⟩
  rw [← mul_assoc]; congr 2; ring

end KernelRemainderBounds

/-! ### 2. Unified Higher-Order Low-Frequency Asymptotic Engine and Main Theorems -/

section UnifiedAsymptotics

private lemma l2_closedBall_kernel_sub_profile_master {n : ℕ} (hn : 1 ≤ n)
    {s γ : ℝ} (hs1 : s ≤ 1) (hγ : 0 ≤ γ) (hα : 0 < (n : ℝ) + 2 * (γ - s))
    {E_ker : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {L_term : ℕ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {A_prof : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → EuclideanSpace ℝ (Fin n) → ℂ}
    (hE_meas : ∀ t, Measurable (E_ker t))
    (hL_meas : ∀ p t, Measurable (L_term p t))
    (hL_bd : ∀ p : ℕ, ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t →
      ∀ {ξ : EuclideanSpace ℝ (Fin n)}, ξ ≠ 0 →
        |L_term p t ξ| ≤ C * ‖ξ‖ ^ (-s) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) * ‖ξ‖ ^ (3 * p))
    (hrem_l2 : ∀ k : ℕ, ∃ C > 0, ∀ t ≥ (0 : ℝ),
      IntegrableOn (fun ξ ↦ |E_ker t ξ - ∑ p ∈ Finset.range (k + 1), L_term p t ξ| ^ 2)
        (Metric.closedBall 0 1) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        |E_ker t ξ - ∑ p ∈ Finset.range (k + 1), L_term p t ξ| ^ 2) ≤
        C * (1 + t) ^ (-(n : ℝ) / 8 + s / 4 - 3 * ((k : ℝ) + 1) / 4))
    (hprod : ∀ N u t ξ,
      (∑ p ∈ Finset.range (N / 3 + 1), (L_term p t ξ : ℂ)) *
          (∑ q ∈ Finset.range (N + 1), momentPoly n q u ξ) =
        A_prof N u t ξ + ∑ p ∈ Finset.Icc 1 (N / 3),
          (L_term p t ξ : ℂ) * ∑ q ∈ Finset.Icc (N - 3 * p + 1) N, momentPoly n q u ξ) :
    (∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ), MemL1Weighted n γ u → ∀ t ≥ (0 : ℝ),
      IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖(E_ker t ξ : ℂ) * bochnerFourier (fun x ↦ (u x : ℂ)) ξ - A_prof ⌊γ⌋₊ u t ξ‖ ^ 2)
        (Metric.closedBall 0 1) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(E_ker t ξ : ℂ) * bochnerFourier (fun x ↦ (u x : ℂ)) ξ - A_prof ⌊γ⌋₊ u t ξ‖ ^ 2) ≤
        C * l1WeightedNorm n γ u * (1 + t) ^ (-(n : ℝ) / 8 + s / 4 - γ / 4)) ∧
    (∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, MemL1Weighted n γ u →
      Tendsto
        (fun t : ℝ ↦ t ^ ((n : ℝ) / 8 - s / 4 + γ / 4) *
          Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖(E_ker t ξ : ℂ) * bochnerFourier (fun x ↦ (u x : ℂ)) ξ - A_prof ⌊γ⌋₊ u t ξ‖ ^ 2))
        atTop (𝓝 0)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let N : ℕ := ⌊γ⌋₊
  choose CL hCL_pos hCL using hL_bd
  let CL_sum : ℝ := ∑ p ∈ Finset.range (N / 3 + 1), CL p
  have hCL_sum_pos : 0 < CL_sum :=
    Finset.sum_pos (fun p _ ↦ hCL_pos p) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hL_sum_bd : ∀ {t : ℝ}, 0 ≤ t → ∀ {ξ : E}, ξ ≠ 0 → ‖ξ‖ ≤ 1 →
      ‖∑ p ∈ Finset.range (N / 3 + 1), (L_term p t ξ : ℂ)‖ ≤
        CL_sum * ‖ξ‖ ^ (-s) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) := fun {t} ht {ξ} hξ0 hξ1 ↦ by
    refine (norm_sum_le _ _).trans ?_
    dsimp only [CL_sum]; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hpos := hCL_pos p
    exact (hCL p ht hξ0).trans (mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg hpos.le (Real.rpow_nonneg (norm_nonneg ξ) _)) (Real.exp_pos _).le)
      (pow_le_one₀ (norm_nonneg ξ) hξ1))
  obtain ⟨C_g, hCg_pos, hg_l2⟩ := l2_closedBall_rpow_mul_exp_neg_le hn
    (α := γ - s) (c := 1 / 4) hα (by norm_num)
  obtain ⟨C_rem, hCrem_pos, hrem⟩ := hrem_l2 (N / 3)
  obtain ⟨C_cr_g, hCcrg_pos, hcrg_l2⟩ := l2_closedBall_rpow_mul_exp_neg_le_of_nonneg hn
    (m := (N : ℝ) + 1 - s) (c := 1 / 4) (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by norm_num)
  let Kp : ℕ → ℝ := fun p ↦ CL p *
    ∑ q ∈ Finset.Icc (N - 3 * p + 1) N, (2 * Real.pi) ^ (-(n : ℝ) / 2) / (Nat.factorial q : ℝ)
  let C_cr : ℝ := max 1 ((∑ p ∈ Finset.Icc 1 (N / 3), Kp p) * C_cr_g)
  have hdecomp : ∀ u t ξ,
      (E_ker t ξ : ℂ) * bochnerFourier (fun x ↦ (u x : ℂ)) ξ - A_prof N u t ξ =
        (∑ p ∈ Finset.range (N / 3 + 1), (L_term p t ξ : ℂ)) *
          (bochnerFourier (fun x ↦ (u x : ℂ)) ξ - ∑ q ∈ Finset.range (N + 1), momentPoly n q u ξ) +
        ((E_ker t ξ - ∑ p ∈ Finset.range (N / 3 + 1), L_term p t ξ : ℝ) : ℂ) *
          bochnerFourier (fun x ↦ (u x : ℂ)) ξ +
        ∑ p ∈ Finset.Icc 1 (N / 3),
          (L_term p t ξ : ℂ) * ∑ q ∈ Finset.Icc (N - 3 * p + 1) N, momentPoly n q u ξ := by
    intro u t ξ
    have hp := hprod N u t ξ
    have hc : ((E_ker t ξ - ∑ p ∈ Finset.range (N / 3 + 1), L_term p t ξ : ℝ) : ℂ) =
        (E_ker t ξ : ℂ) - ∑ p ∈ Finset.range (N / 3 + 1), (L_term p t ξ : ℂ) := by push_cast; rfl
    rw [hc]; linear_combination hp
  have hcross : ∀ (u : E → ℝ), MemL1Weighted n γ u → ∀ t ≥ (0 : ℝ),
      MemLp (fun ξ ↦ ∑ p ∈ Finset.Icc 1 (N / 3),
        (L_term p t ξ : ℂ) * ∑ q ∈ Finset.Icc (N - 3 * p + 1) N, momentPoly n q u ξ)
        2 (volume.restrict (Metric.closedBall 0 1)) ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : E) 1,
        ‖∑ p ∈ Finset.Icc 1 (N / 3),
          (L_term p t ξ : ℂ) * ∑ q ∈ Finset.Icc (N - 3 * p + 1) N, momentPoly n q u ξ‖ ^ 2) ≤
        C_cr * l1WeightedNorm n γ u * (1 + t) ^ (-(n : ℝ) / 8 - ((N : ℝ) + 1 - s) / 4) := by
    intro u hu t ht
    obtain ⟨hcrg_int, hcrg_bd⟩ := hcrg_l2 t ht
    have hp_mem : ∀ p ∈ Finset.Icc 1 (N / 3),
        MemLp (fun ξ : E ↦
          (L_term p t ξ : ℂ) * ∑ q ∈ Finset.Icc (N - 3 * p + 1) N, momentPoly n q u ξ)
          2 (volume.restrict (Metric.closedBall 0 1)) ∧
        Real.sqrt (∫ ξ in Metric.closedBall (0 : E) 1,
          ‖(L_term p t ξ : ℂ) * ∑ q ∈ Finset.Icc (N - 3 * p + 1) N, momentPoly n q u ξ‖ ^ 2) ≤
          Kp p * l1WeightedNorm n γ u * C_cr_g *
            (1 + t) ^ (-(n : ℝ) / 8 - ((N : ℝ) + 1 - s) / 4) := by
      intro p hp
      have hp_meas : AEStronglyMeasurable (fun ξ : E ↦
          (L_term p t ξ : ℂ) * ∑ q ∈ Finset.Icc (N - 3 * p + 1) N, momentPoly n q u ξ)
          (volume.restrict (Metric.closedBall 0 1)) :=
        ((Complex.continuous_ofReal.measurable.comp (hL_meas p t)).mul
          (Finset.measurable_sum _ fun q hq ↦ (continuous_momentPoly
            (hu.mono ((Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans
              (Nat.floor_le hγ)))).measurable)).aestronglyMeasurable
      have hKp_nn : 0 ≤ Kp p * l1WeightedNorm n γ u :=
        mul_nonneg (mul_nonneg (hCL_pos p).le (Finset.sum_nonneg fun _ _ ↦ by positivity))
          (l1WeightedNorm_nonneg n γ u)
      obtain ⟨hm, _, hbd⟩ := memLp_closedBall_of_ae_le hp_meas hKp_nn
        (mul_nonneg hCcrg_pos.le (Real.rpow_nonneg (by linarith) _)) hcrg_int hcrg_bd
        (by
          filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_ne_zero_closedBall hn]
            with ξ hξ hξ0
          have hξ1 : ‖ξ‖ ≤ 1 := mem_closedBall_zero_iff.mp hξ
          have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
          refine ⟨mul_nonneg (Real.rpow_nonneg hξ_pos.le _) (Real.exp_pos _).le, ?_⟩
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hsum_q : ‖∑ q ∈ Finset.Icc (N - 3 * p + 1) N, momentPoly n q u ξ‖ *
                (‖ξ‖ ^ (-s) * ‖ξ‖ ^ (3 * p)) ≤
              (∑ q ∈ Finset.Icc (N - 3 * p + 1) N,
                (2 * Real.pi) ^ (-(n : ℝ) / 2) / (Nat.factorial q : ℝ)) *
                l1WeightedNorm n γ u * ‖ξ‖ ^ ((N : ℝ) + 1 - s) := by
            refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hq_le : (q : ℝ) ≤ γ :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le hγ)
            have hdeg_nat : N + 1 ≤ q + 3 * p := by
              have := (Finset.mem_Icc.mp hp).2; have := (Finset.mem_Icc.mp hq).1; omega
            have hdeg : (N : ℝ) + 1 - s ≤ ((q + 3 * p : ℕ) : ℝ) - s := by
              have hc : ((N + 1 : ℕ) : ℝ) ≤ ((q + 3 * p : ℕ) : ℝ) := by exact_mod_cast hdeg_nat
              rw [Nat.cast_add, Nat.cast_one] at hc; linarith
            have hrpow_combine : ‖ξ‖ ^ q * (‖ξ‖ ^ (-s) * ‖ξ‖ ^ (3 * p)) =
                ‖ξ‖ ^ (((q + 3 * p : ℕ) : ℝ) - s) := by
              rw [mul_left_comm (‖ξ‖ ^ q), ← pow_add, ← Real.rpow_natCast ‖ξ‖ (q + 3 * p),
                ← Real.rpow_add hξ_pos, add_comm (-s), sub_eq_add_neg]
            have hpow_le : ‖ξ‖ ^ (((q + 3 * p : ℕ) : ℝ) - s) ≤ ‖ξ‖ ^ ((N : ℝ) + 1 - s) :=
              Real.rpow_le_rpow_of_exponent_ge hξ_pos hξ1 hdeg
            have hm_q := (norm_momentPoly_le (hu.mono hq_le) ξ).trans
              (mul_le_mul_of_nonneg_left (l1WeightedNorm_mono hq_le hu) (by positivity))
            calc
              ‖momentPoly n q u ξ‖ * (‖ξ‖ ^ (-s) * ‖ξ‖ ^ (3 * p))
                ≤ ((2 * Real.pi) ^ (-(n : ℝ) / 2) / (Nat.factorial q : ℝ) * ‖ξ‖ ^ q *
                    l1WeightedNorm n γ u) * (‖ξ‖ ^ (-s) * ‖ξ‖ ^ (3 * p)) :=
                  mul_le_mul_of_nonneg_right hm_q (by positivity)
              _ = ((2 * Real.pi) ^ (-(n : ℝ) / 2) / (Nat.factorial q : ℝ)) *
                    l1WeightedNorm n γ u * (‖ξ‖ ^ q * (‖ξ‖ ^ (-s) * ‖ξ‖ ^ (3 * p))) := by ring
              _ ≤ ((2 * Real.pi) ^ (-(n : ℝ) / 2) / (Nat.factorial q : ℝ)) *
                    l1WeightedNorm n γ u * ‖ξ‖ ^ ((N : ℝ) + 1 - s) := by
                  rw [hrpow_combine]
                  exact mul_le_mul_of_nonneg_left hpow_le
                    (mul_nonneg (by positivity) (l1WeightedNorm_nonneg n γ u))
          have hpos_p := hCL_pos p
          calc
            |L_term p t ξ| * ‖∑ q ∈ Finset.Icc (N - 3 * p + 1) N, momentPoly n q u ξ‖
              ≤ (CL p * ‖ξ‖ ^ (-s) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) * ‖ξ‖ ^ (3 * p)) *
                  ‖∑ q ∈ Finset.Icc (N - 3 * p + 1) N, momentPoly n q u ξ‖ :=
                mul_le_mul_of_nonneg_right (hCL p ht hξ0) (norm_nonneg _)
            _ = CL p * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) *
                  (‖∑ q ∈ Finset.Icc (N - 3 * p + 1) N, momentPoly n q u ξ‖ *
                    (‖ξ‖ ^ (-s) * ‖ξ‖ ^ (3 * p))) := by ring
            _ ≤ CL p * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) *
                  ((∑ q ∈ Finset.Icc (N - 3 * p + 1) N,
                    (2 * Real.pi) ^ (-(n : ℝ) / 2) / (Nat.factorial q : ℝ)) *
                    l1WeightedNorm n γ u * ‖ξ‖ ^ ((N : ℝ) + 1 - s)) :=
                mul_le_mul_of_nonneg_left hsum_q (mul_nonneg hpos_p.le (Real.exp_pos _).le)
            _ = Kp p * l1WeightedNorm n γ u *
                  (‖ξ‖ ^ ((N : ℝ) + 1 - s) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4)) := by
                dsimp only [Kp]; ring)
      exact ⟨hm, hbd.trans_eq (by ring)⟩
    obtain ⟨hm_sum, _, hl2_sum⟩ := memLp_closedBall_finsetSum (Finset.Icc 1 (N / 3)) hp_mem
    refine ⟨hm_sum, hl2_sum.trans ?_⟩
    have hrew : ∑ p ∈ Finset.Icc 1 (N / 3),
        Kp p * l1WeightedNorm n γ u * C_cr_g *
          (1 + t) ^ (-(n : ℝ) / 8 - ((N : ℝ) + 1 - s) / 4) =
        ((∑ p ∈ Finset.Icc 1 (N / 3), Kp p) * C_cr_g) * l1WeightedNorm n γ u *
          (1 + t) ^ (-(n : ℝ) / 8 - ((N : ℝ) + 1 - s) / 4) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right 1 ((∑ p ∈ Finset.Icc 1 (N / 3), Kp p) * C_cr_g))
      (l1WeightedNorm_nonneg n γ u)) (Real.rpow_nonneg (by linarith) _)
  have h2_helper : ∀ (u : E → ℝ), MemL1Weighted n γ u → ∀ t ≥ (0 : ℝ),
      MemLp (fun ξ : E ↦
        ((E_ker t ξ - ∑ p ∈ Finset.range (N / 3 + 1), L_term p t ξ : ℝ) : ℂ) *
          bochnerFourier (fun x ↦ (u x : ℂ)) ξ)
        2 (volume.restrict (Metric.closedBall 0 1)) ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : E) 1,
        ‖((E_ker t ξ - ∑ p ∈ Finset.range (N / 3 + 1), L_term p t ξ : ℝ) : ℂ) *
          bochnerFourier (fun x ↦ (u x : ℂ)) ξ‖ ^ 2) ≤
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) * C_rem) * l1WeightedNorm n γ u *
          (1 + t) ^ (-(n : ℝ) / 8 + s / 4 - 3 * (((N / 3 : ℕ) : ℝ) + 1) / 4) := by
    intro u hu t ht
    obtain ⟨hrem_int, hrem_bd⟩ := hrem t ht
    have h2_meas : AEStronglyMeasurable (fun ξ : E ↦
        ((E_ker t ξ - ∑ p ∈ Finset.range (N / 3 + 1), L_term p t ξ : ℝ) : ℂ) *
          bochnerFourier (fun x ↦ (u x : ℂ)) ξ) (volume.restrict (Metric.closedBall 0 1)) :=
      ((Complex.continuous_ofReal.measurable.comp ((hE_meas t).sub
        (Finset.measurable_sum _ fun p _ ↦ hL_meas p t))).mul
        (continuous_bochnerFourier_ofReal hγ hu).measurable).aestronglyMeasurable
    obtain ⟨hm2, _, h2_bd⟩ := memLp_closedBall_of_ae_le h2_meas
      (K := (2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n γ u)
      (mul_nonneg (by positivity) (l1WeightedNorm_nonneg n γ u))
      (mul_nonneg hCrem_pos.le (Real.rpow_nonneg (by linarith) _)) hrem_int hrem_bd
      (by
        filter_upwards with ξ
        refine ⟨abs_nonneg _, ?_⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact (mul_le_mul_of_nonneg_right
          (norm_bochnerFourier_ofReal_le_l1WeightedNorm hγ hu ξ)
          (abs_nonneg _)).trans_eq (by ring))
    exact ⟨hm2, h2_bd.trans_eq (by ring)⟩
  constructor
  · -- Part 1: O((1 + t)^(-n/8 + s/4 - γ/4)) bound
    let K₁ : ℝ := CL_sum * 2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) * C_g
    let K₂ : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * C_rem
    refine ⟨K₁ + K₂ + C_cr, by positivity, fun u hu t ht ↦ ?_⟩
    obtain ⟨hg_int, hg_bd⟩ := hg_l2 t ht
    have h1_meas : AEStronglyMeasurable (fun ξ : E ↦
        (∑ p ∈ Finset.range (N / 3 + 1), (L_term p t ξ : ℂ)) *
          (bochnerFourier (fun x ↦ (u x : ℂ)) ξ - ∑ q ∈ Finset.range (N + 1), momentPoly n q u ξ))
        (volume.restrict (Metric.closedBall 0 1)) :=
      ((Finset.measurable_sum _ fun p _ ↦
        Complex.continuous_ofReal.measurable.comp (hL_meas p t)).mul
        ((continuous_bochnerFourier_ofReal hγ hu).sub (continuous_finsetSum _ fun q hq ↦
          continuous_momentPoly (hu.mono ((Nat.cast_le.mpr
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))).trans
            (Nat.floor_le hγ))))).measurable).aestronglyMeasurable
    obtain ⟨hm1, _, h1_bd⟩ := memLp_closedBall_of_ae_le h1_meas
      (K := CL_sum * 2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n γ u)
      (mul_nonneg (by positivity) (l1WeightedNorm_nonneg n γ u))
      (mul_nonneg hCg_pos.le (Real.rpow_nonneg (by linarith) _)) hg_int hg_bd
      (by
        filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_ne_zero_closedBall hn]
          with ξ hξ hξ0
        have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        refine ⟨mul_nonneg (Real.rpow_nonneg hξ_pos.le _) (Real.exp_pos _).le, ?_⟩
        rw [norm_mul]
        have hrpow : ‖ξ‖ ^ (-s) * ‖ξ‖ ^ γ = ‖ξ‖ ^ (γ - s) := by
          rw [← Real.rpow_add hξ_pos, add_comm, sub_eq_add_neg]
        exact (mul_le_mul (hL_sum_bd ht hξ0 (mem_closedBall_zero_iff.mp hξ))
          (norm_bochnerFourier_sub_sum_momentPoly_le hγ hu ξ) (norm_nonneg _)
          (by positivity)).trans_eq (by
            rw [show CL_sum * ‖ξ‖ ^ (-s) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) *
                  (2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) * ‖ξ‖ ^ γ * l1WeightedNorm n γ u) =
                (CL_sum * 2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n γ u) *
                  ((‖ξ‖ ^ (-s) * ‖ξ‖ ^ γ) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4)) by ring, hrpow]))
    obtain ⟨hm2, h2_bd⟩ := h2_helper u hu t ht
    obtain ⟨hm3, h3_bd⟩ := hcross u hu t ht
    obtain ⟨_, hsum_int, hsum_bd⟩ := memLp_closedBall_add₃ ⟨hm1, h1_bd⟩ ⟨hm2, h2_bd⟩ ⟨hm3, h3_bd⟩
    simp_rw [show ⌊γ⌋₊ = N from rfl, hdecomp u t]
    refine ⟨hsum_int, hsum_bd.trans ?_⟩
    have hexp1 : -(n : ℝ) / 8 - (γ - s) / 4 = -(n : ℝ) / 8 + s / 4 - γ / 4 := by ring
    have hexp2 : (1 + t) ^ (-(n : ℝ) / 8 + s / 4 - 3 * (((N / 3 : ℕ) : ℝ) + 1) / 4) ≤
        (1 + t) ^ (-(n : ℝ) / 8 + s / 4 - γ / 4) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hdiv : N < 3 * (N / 3 + 1) := by omega
      have hlt1 : γ < ((N : ℝ) + 1) := by exact_mod_cast Nat.lt_floor_add_one γ
      have hle2 : ((N : ℝ) + 1) ≤ 3 * (((N / 3 : ℕ) : ℝ) + 1) := by exact_mod_cast hdiv
      linarith
    have hexp3 : (1 + t) ^ (-(n : ℝ) / 8 - ((N : ℝ) + 1 - s) / 4) ≤
        (1 + t) ^ (-(n : ℝ) / 8 + s / 4 - γ / 4) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hlt1 : γ < ((N : ℝ) + 1) := by exact_mod_cast Nat.lt_floor_add_one γ
      linarith
    rw [hexp1]
    have h1' : (CL_sum * 2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n γ u) *
        (C_g * (1 + t) ^ (-(n : ℝ) / 8 + s / 4 - γ / 4)) =
        K₁ * l1WeightedNorm n γ u * (1 + t) ^ (-(n : ℝ) / 8 + s / 4 - γ / 4) := by
      dsimp only [K₁]; ring
    have h2' : K₂ * l1WeightedNorm n γ u *
        (1 + t) ^ (-(n : ℝ) / 8 + s / 4 - 3 * (((N / 3 : ℕ) : ℝ) + 1) / 4) ≤
        K₂ * l1WeightedNorm n γ u * (1 + t) ^ (-(n : ℝ) / 8 + s / 4 - γ / 4) :=
      mul_le_mul_of_nonneg_left hexp2 (mul_nonneg (by positivity) (l1WeightedNorm_nonneg n γ u))
    have h3' : C_cr * l1WeightedNorm n γ u * (1 + t) ^ (-(n : ℝ) / 8 - ((N : ℝ) + 1 - s) / 4) ≤
        C_cr * l1WeightedNorm n γ u * (1 + t) ^ (-(n : ℝ) / 8 + s / 4 - γ / 4) :=
      mul_le_mul_of_nonneg_left hexp3 (mul_nonneg (by positivity) (l1WeightedNorm_nonneg n γ u))
    linarith
  · -- Part 2: little-o limit
    intro u hu
    have hdct := tendsto_rescaled_taylor_remainder_l2 hn hγ hα hu
    rw [show (n : ℝ) / 8 + (γ - s) / 4 = (n : ℝ) / 8 - s / 4 + γ / 4 by ring] at hdct
    have hlim1 : Tendsto (fun t : ℝ ↦ CL_sum * (t ^ ((n : ℝ) / 8 - s / 4 + γ / 4) *
        Real.sqrt (∫ ξ in Metric.closedBall (0 : E) 1,
          (‖ξ‖ ^ ((γ - s) - γ) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) *
            ‖bochnerFourier (fun x ↦ (u x : ℂ)) ξ -
              ∑ q ∈ Finset.range (N + 1), momentPoly n q u ξ‖) ^ 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hdct
    have hlt2 : (n : ℝ) / 8 - s / 4 + γ / 4 <
        (n : ℝ) / 8 - s / 4 + 3 * (((N / 3 : ℕ) : ℝ) + 1) / 4 := by
      have hdiv : N < 3 * (N / 3 + 1) := by omega
      have hlt1 : γ < ((N : ℝ) + 1) := by exact_mod_cast Nat.lt_floor_add_one γ
      have hle2 : ((N : ℝ) + 1) ≤ 3 * (((N / 3 : ℕ) : ℝ) + 1) := by exact_mod_cast hdiv
      linarith
    have hlim2 : Tendsto (fun t : ℝ ↦ ((2 * Real.pi) ^ (-(n : ℝ) / 2) * C_rem *
        l1WeightedNorm n γ u) * (t ^ ((n : ℝ) / 8 - s / 4 + γ / 4) *
          (1 + t) ^ (-((n : ℝ) / 8 - s / 4 + 3 * (((N / 3 : ℕ) : ℝ) + 1) / 4)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_mul_one_add_rpow_zero hlt2)
    have hlt3 : (n : ℝ) / 8 - s / 4 + γ / 4 < (n : ℝ) / 8 + ((N : ℝ) + 1 - s) / 4 := by
      have hlt1 : γ < ((N : ℝ) + 1) := by exact_mod_cast Nat.lt_floor_add_one γ
      linarith
    have hlim3 : Tendsto (fun t : ℝ ↦ (C_cr * l1WeightedNorm n γ u) *
        (t ^ ((n : ℝ) / 8 - s / 4 + γ / 4) *
          (1 + t) ^ (-((n : ℝ) / 8 + ((N : ℝ) + 1 - s) / 4)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_mul_one_add_rpow_zero hlt3)
    have hupper_lim := (hlim1.add hlim2).add hlim3
    rw [add_zero, add_zero] at hupper_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht _) (Real.sqrt_nonneg _)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      let g₁ : E → ℝ := fun ξ ↦ ‖ξ‖ ^ ((γ - s) - γ) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) *
        ‖bochnerFourier (fun x ↦ (u x : ℂ)) ξ - ∑ q ∈ Finset.range (N + 1), momentPoly n q u ξ‖
      obtain ⟨hg₀_int, _⟩ := hg_l2 t ht
      have hg₁_meas : Measurable (fun ξ : E ↦ g₁ ξ ^ 2) :=
        (((continuous_norm.measurable.pow_const ((γ - s) - γ)).mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul
            (continuous_norm.pow 4).measurable))).mul
          (((continuous_bochnerFourier_ofReal hγ hu).sub (continuous_finsetSum _ fun q hq ↦
            continuous_momentPoly (hu.mono ((Nat.cast_le.mpr
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))).trans
              (Nat.floor_le hγ))))).norm.measurable)).pow_const (2 : ℕ)
      have hg₁_int : IntegrableOn (fun ξ ↦ g₁ ξ ^ 2) (Metric.closedBall 0 1) volume := by
        refine (hg₀_int.const_mul ((2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          l1WeightedNorm n γ u) ^ 2)).mono' hg₁_meas.aestronglyMeasurable ?_
        filter_upwards [ae_ne_zero_closedBall hn] with ξ hξ0
        have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : g₁ ξ ≤ (2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n γ u) *
            (‖ξ‖ ^ (γ - s) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4)) := by
          dsimp only [g₁]
          have hrpow : ‖ξ‖ ^ ((γ - s) - γ) * ‖ξ‖ ^ γ = ‖ξ‖ ^ (γ - s) := by
            rw [← Real.rpow_add hξ_pos, sub_add_cancel]
          exact (mul_le_mul_of_nonneg_left (norm_bochnerFourier_sub_sum_momentPoly_le hγ hu ξ)
            (by positivity)).trans_eq (by
              rw [show ‖ξ‖ ^ ((γ - s) - γ) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) *
                    (2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) * ‖ξ‖ ^ γ * l1WeightedNorm n γ u) =
                  (2 * (2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n γ u) *
                    ((‖ξ‖ ^ ((γ - s) - γ) * ‖ξ‖ ^ γ) *
                      Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4)) by ring, hrpow])
        exact (pow_le_pow_left₀ (by dsimp only [g₁]; positivity) h1 2).trans_eq (mul_pow _ _ 2)
      have h1_meas : AEStronglyMeasurable (fun ξ : E ↦
          (∑ p ∈ Finset.range (N / 3 + 1), (L_term p t ξ : ℂ)) *
            (bochnerFourier (fun x ↦ (u x : ℂ)) ξ - ∑ q ∈ Finset.range (N + 1), momentPoly n q u ξ))
          (volume.restrict (Metric.closedBall 0 1)) :=
        ((Finset.measurable_sum _ fun p _ ↦
          Complex.continuous_ofReal.measurable.comp (hL_meas p t)).mul
          ((continuous_bochnerFourier_ofReal hγ hu).sub (continuous_finsetSum _ fun q hq ↦
            continuous_momentPoly (hu.mono ((Nat.cast_le.mpr
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))).trans
              (Nat.floor_le hγ))))).measurable).aestronglyMeasurable
      obtain ⟨hm1, _, h1_bd⟩ := memLp_closedBall_of_ae_le h1_meas hCL_sum_pos.le
        (Real.sqrt_nonneg _) hg₁_int le_rfl
        (by
          filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_ne_zero_closedBall hn]
            with ξ hξ hξ0
          refine ⟨by dsimp only [g₁]; positivity, ?_⟩
          dsimp only [g₁]; rw [norm_mul, show (γ - s) - γ = -s by ring]
          exact (mul_le_mul_of_nonneg_right (hL_sum_bd ht hξ0 (mem_closedBall_zero_iff.mp hξ))
            (norm_nonneg _)).trans_eq (by ring))
      obtain ⟨hm2, h2_bd⟩ := h2_helper u hu t ht
      obtain ⟨hm3, h3_bd⟩ := hcross u hu t ht
      obtain ⟨_, _, hsum_bd⟩ := memLp_closedBall_add₃ ⟨hm1, h1_bd⟩ ⟨hm2, h2_bd⟩ ⟨hm3, h3_bd⟩
      simp_rw [show ⌊γ⌋₊ = N from rfl, hdecomp u t]
      refine (mul_le_mul_of_nonneg_left hsum_bd
        (Real.rpow_nonneg ht ((n : ℝ) / 8 - s / 4 + γ / 4))).trans_eq ?_
      rw [show -(n : ℝ) / 8 + s / 4 - 3 * (((N / 3 : ℕ) : ℝ) + 1) / 4 =
          -((n : ℝ) / 8 - s / 4 + 3 * (((N / 3 : ℕ) : ℝ) + 1) / 4) by ring,
        show -(n : ℝ) / 8 - ((N : ℝ) + 1 - s) / 4 =
          -((n : ℝ) / 8 + ((N : ℝ) + 1 - s) / 4) by ring]
      ring

private abbrev MasterSpec (n : ℕ) (s γ : ℝ)
    (E_ker : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (A_prof : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  (∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ), MemL1Weighted n γ u → ∀ t ≥ (0 : ℝ),
    IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ‖(E_ker t ξ : ℂ) * bochnerFourier (fun x ↦ (u x : ℂ)) ξ - A_prof ⌊γ⌋₊ u t ξ‖ ^ 2)
      (Metric.closedBall 0 1) volume ∧
    Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖(E_ker t ξ : ℂ) * bochnerFourier (fun x ↦ (u x : ℂ)) ξ - A_prof ⌊γ⌋₊ u t ξ‖ ^ 2) ≤
      C * l1WeightedNorm n γ u * (1 + t) ^ (-(n : ℝ) / 8 + s / 4 - γ / 4)) ∧
  (∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, MemL1Weighted n γ u →
    Tendsto
      (fun t : ℝ ↦ t ^ ((n : ℝ) / 8 - s / 4 + γ / 4) *
        Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖(E_ker t ξ : ℂ) * bochnerFourier (fun x ↦ (u x : ℂ)) ξ - A_prof ⌊γ⌋₊ u t ξ‖ ^ 2))
      atTop (𝓝 0))

private lemma master_zero {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 ≤ γ) :
    MasterSpec n 0 γ waveKernel₀ lowFreqProfileA₀ :=
  l2_closedBall_kernel_sub_profile_master hn (s := 0) zero_le_one hγ
    (by linarith [(Nat.cast_pos (α := ℝ)).2 hn])
    (fun t ↦ (continuous_waveKernel₀.comp (continuous_const.prodMk continuous_id)).measurable)
    (fun p t ↦ measurable_lowFreqTerm₀ p t)
    (fun p ↦ by
      obtain ⟨C, hC, hbd⟩ := abs_lowFreqTerm₀_le_exp_quarter (n := n) p
      exact ⟨C, hC, fun {t} ht {ξ} _ ↦ (hbd ht ξ).trans_eq (by simp)⟩)
    (fun k ↦ by
      obtain ⟨C, hC, hbd⟩ := l2_closedBall_waveKernel₀_sub_sum_lowFreqTerm₀_le hn k
      exact ⟨C, hC, fun t ht ↦ by
        rw [show -(n : ℝ) / 8 + 0 / 4 - 3 * ((k : ℝ) + 1) / 4 =
          -(n : ℝ) / 8 - 3 * ((k : ℝ) + 1) / 4 by ring]
        exact hbd t ht⟩)
    sum_lowFreqTerm₀_mul_sum_momentPoly_eq

private lemma master_one {n : ℕ} (hn : 1 ≤ n) {γ : ℝ}
    (hγ : (n = 1 ∧ 1 / 2 < γ) ∨ (n = 2 ∧ 0 < γ) ∨ (3 ≤ n ∧ 0 ≤ γ)) :
    MasterSpec n 1 γ waveKernel₁ lowFreqProfileA₁ := by
  have hcond : 0 ≤ γ ∧ 0 < (n : ℝ) + 2 * (γ - 1) := by
    rcases hγ with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨h3, h0⟩
    · exact ⟨by linarith, by norm_num; linarith⟩
    · exact ⟨h2.le, by norm_num; linarith⟩
    · have h3_cast : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
      exact ⟨h0, by linarith⟩
  exact l2_closedBall_kernel_sub_profile_master hn (s := 1) le_rfl hcond.1 hcond.2
    (fun t ↦ (continuous_waveKernel₁.comp (continuous_const.prodMk continuous_id)).measurable)
    (fun p t ↦ measurable_lowFreqTerm₁ p t)
    (fun p ↦ by
      obtain ⟨C, hC, hbd⟩ := abs_lowFreqTerm₁_le_exp_quarter (n := n) p
      exact ⟨C, hC, fun {t} ht {ξ} hξ ↦ (hbd ht hξ).trans_eq
        (by rw [Real.rpow_neg_one, div_eq_mul_inv])⟩)
    (l2_closedBall_waveKernel₁_sub_sum_lowFreqTerm₁_le hn)
    sum_lowFreqTerm₁_mul_sum_momentPoly_eq

/-- Higher-order low-frequency $L^2(\overline{B}(0, 1))$ asymptotic bound for the initial
displacement propagator: for $n \ge 1$ and $\gamma \ge 0$, there exists $C > 0$ such that for all
$u_0 \in L^{1,\gamma}(\mathbb{R}^n)$ and $t \ge 0$,
$\|E_0(t, \cdot)\widehat{u_0} - A_0^{\lfloor\gamma\rfloor}(t, \cdot)\|_{L^2(\overline{B}(0, 1))}
\le C \|u_0\|_{1,\gamma} (1 + t)^{-n/8 - \gamma/4}$. -/
theorem l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀_le {n : ℕ} (hn : 1 ≤ n)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C > 0, ∀ (u₀ : EuclideanSpace ℝ (Fin n) → ℝ), MemL1Weighted n γ u₀ → ∀ t ≥ (0 : ℝ),
      IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖(waveKernel₀ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ -
            lowFreqProfileA₀ ⌊γ⌋₊ u₀ t ξ‖ ^ 2)
        (Metric.closedBall 0 1) volume ∧
      Real.sqrt
        (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖(waveKernel₀ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ -
            lowFreqProfileA₀ ⌊γ⌋₊ u₀ t ξ‖ ^ 2) ≤
        C * l1WeightedNorm n γ u₀ * (1 + t) ^ (-(n : ℝ) / 8 - γ / 4) := by
  obtain ⟨C, hC, hbd⟩ := (master_zero hn hγ).1
  exact ⟨C, hC, fun u₀ hu₀ t ht ↦ by
    simpa only [zero_div, add_zero] using hbd u₀ hu₀ t ht⟩

/-- Little-$o$ low-frequency asymptotic refinement for the initial displacement propagator: for
$n \ge 1$, $\gamma \ge 0$, and $u_0 \in L^{1,\gamma}(\mathbb{R}^n)$,
$\lim_{t \to \infty} t^{n/8 + \gamma/4}
\|E_0(t, \cdot)\widehat{u_0} - A_0^{\lfloor\gamma\rfloor}(t, \cdot)\|_{L^2(\overline{B}(0, 1))}
= 0$. -/
theorem tendsto_l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀ {n : ℕ}
    (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 ≤ γ) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀ : MemL1Weighted n γ u₀) :
    Tendsto
      (fun t : ℝ ↦ t ^ ((n : ℝ) / 8 + γ / 4) *
        Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖(waveKernel₀ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ -
            lowFreqProfileA₀ ⌊γ⌋₊ u₀ t ξ‖ ^ 2))
      atTop (𝓝 0) := by
  simpa only [zero_div, sub_zero] using (master_zero hn hγ).2 hu₀

/-- Higher-order low-frequency $L^2(\overline{B}(0, 1))$ asymptotic bound for the initial
velocity propagator: when $\gamma > 1/2$ ($n = 1$), $\gamma > 0$ ($n = 2$), or $\gamma \ge 0$
($n \ge 3$), there exists $C > 0$ such that for all $u_1 \in L^{1,\gamma}(\mathbb{R}^n)$ and
$t \ge 0$,
$\|E_1(t, \cdot)\widehat{u_1} - A_1^{\lfloor\gamma\rfloor}(t, \cdot)\|_{L^2(\overline{B}(0, 1))}
\le C \|u_1\|_{1,\gamma} (1 + t)^{-n/8 + 1/4 - \gamma/4}$. -/
theorem l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁_le {n : ℕ} (hn : 1 ≤ n)
    {γ : ℝ} (hγ : (n = 1 ∧ 1 / 2 < γ) ∨ (n = 2 ∧ 0 < γ) ∨ (3 ≤ n ∧ 0 ≤ γ)) :
    ∃ C > 0, ∀ (u₁ : EuclideanSpace ℝ (Fin n) → ℝ), MemL1Weighted n γ u₁ → ∀ t ≥ (0 : ℝ),
      IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖(waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₁ x : ℂ)) ξ -
            lowFreqProfileA₁ ⌊γ⌋₊ u₁ t ξ‖ ^ 2)
        (Metric.closedBall 0 1) volume ∧
      Real.sqrt
        (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖(waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₁ x : ℂ)) ξ -
            lowFreqProfileA₁ ⌊γ⌋₊ u₁ t ξ‖ ^ 2) ≤
        C * l1WeightedNorm n γ u₁ * (1 + t) ^ (-(n : ℝ) / 8 + 1 / 4 - γ / 4) :=
  (master_one hn hγ).1

/-- Little-$o$ low-frequency asymptotic refinement for the initial velocity propagator: when
$\gamma > 1/2$ ($n = 1$), $\gamma > 0$ ($n = 2$), or $\gamma \ge 0$ ($n \ge 3$), and
$u_1 \in L^{1,\gamma}(\mathbb{R}^n)$,
$\lim_{t \to \infty} t^{n/8 - 1/4 + \gamma/4}
\|E_1(t, \cdot)\widehat{u_1} - A_1^{\lfloor\gamma\rfloor}(t, \cdot)\|_{L^2(\overline{B}(0, 1))}
= 0$. -/
theorem tendsto_l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁ {n : ℕ}
    (hn : 1 ≤ n) {γ : ℝ}
    (hγ : (n = 1 ∧ 1 / 2 < γ) ∨ (n = 2 ∧ 0 < γ) ∨ (3 ≤ n ∧ 0 ≤ γ))
    {u₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₁ : MemL1Weighted n γ u₁) :
    Tendsto
      (fun t : ℝ ↦ t ^ ((n : ℝ) / 8 - 1 / 4 + γ / 4) *
        Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖(waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₁ x : ℂ)) ξ -
            lowFreqProfileA₁ ⌊γ⌋₊ u₁ t ξ‖ ^ 2))
      atTop (𝓝 0) :=
  (master_one hn hγ).2 hu₁

end UnifiedAsymptotics

/-! ### 3. Reusable Low-Frequency Component Bounds on $\overline{B}(0, 1)$ -/

section ComponentBounds

/-- Low-frequency $L^2(\overline{B}(0, 1))$ decay estimate for the quartic-damping initial
displacement contribution $(\|\xi\|^4 / 2) E_1(t, \xi) \widehat{u_0}(\xi)$: for $n \ge 1$, there
exists $C > 0$ such that for all $u_0 \in L^1(\mathbb{R}^n)$ and $t \ge 0$, its
$L^2(\overline{B}(0, 1))$ norm is at most $C \|u_0\|_{1,0} (1 + t)^{-n/8 - 3/4}$. -/
theorem l2_closedBall_quartic_waveKernel₁_bochnerFourier_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ (u₀ : EuclideanSpace ℝ (Fin n) → ℝ), MemL1Weighted n 0 u₀ → ∀ t ≥ (0 : ℝ),
      IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ‖((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * (waveKernel₁ t ξ : ℂ) *
            bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ‖ ^ 2)
        (Metric.closedBall 0 1) volume ∧
      Real.sqrt
        (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * (waveKernel₁ t ξ : ℂ) *
            bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ‖ ^ 2) ≤
        C * l1WeightedNorm n 0 u₀ * (1 + t) ^ (-(n : ℝ) / 8 - 3 / 4) := by
  obtain ⟨C_g, hCg_pos, hg_l2⟩ := l2_closedBall_rpow_mul_exp_neg_le_of_nonneg hn
    (m := (3 : ℝ)) (c := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨(2 * Real.pi) ^ (-(n : ℝ) / 2) * C_g, by positivity, fun u₀ hu₀ t ht ↦ ?_⟩
  obtain ⟨hg_int, hg_bd⟩ := hg_l2 t ht
  have hf_meas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * (waveKernel₁ t ξ : ℂ) *
        bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ)
      (volume.restrict (Metric.closedBall 0 1)) :=
    (((Complex.continuous_ofReal.comp ((continuous_norm.pow 4).div_const 2)).mul
      (Complex.continuous_ofReal.comp (continuous_waveKernel₁.comp
        (continuous_const.prodMk continuous_id)))).mul
      (continuous_bochnerFourier_ofReal le_rfl hu₀)).aestronglyMeasurable
  obtain ⟨_, hsq_int, hl2_bd⟩ := memLp_closedBall_of_ae_le hf_meas
    (K := (2 * Real.pi) ^ (-(n : ℝ) / 2) * l1WeightedNorm n 0 u₀)
    (mul_nonneg (by positivity) (l1WeightedNorm_nonneg n 0 u₀))
    (mul_nonneg hCg_pos.le (Real.rpow_nonneg (by linarith) _)) hg_int hg_bd
    (by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
      have hξ1 : ‖ξ‖ ≤ 1 := mem_closedBall_zero_iff.mp hξ
      refine ⟨mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (Real.exp_pos _).le, ?_⟩
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ ‖ξ‖ ^ 4 / 2), Real.norm_eq_abs]
      have hker : (‖ξ‖ ^ 4 / 2) * |waveKernel₁ t ξ| ≤
          ‖ξ‖ ^ (3 : ℝ) * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) := by
        by_cases hξ0 : ξ = 0
        · subst hξ0; simp
        · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
          have h6 : ‖ξ‖ ^ 6 ≤ 1 := pow_le_one₀ hpos.le hξ1
          have hlt : ‖ξ‖ ^ 8 < 4 * ‖ξ‖ ^ 2 := by
            nlinarith [sq_pos_of_pos hpos, show ‖ξ‖ ^ 8 = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 6 by ring]
          have hsub : ‖ξ‖ ^ 2 ≤ 4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8 := by
            nlinarith [sq_pos_of_pos hpos, show ‖ξ‖ ^ 8 = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 6 by ring]
          have hω : ‖ξ‖ / 2 ≤ Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2 :=
            div_le_div_of_nonneg_right
              ((Real.sqrt_sq hpos.le).symm.trans_le (Real.sqrt_le_sqrt hsub)) zero_le_two
          rw [waveKernel₁_of_lt t hlt, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
            abs_of_pos (lt_of_lt_of_le (half_pos hpos) hω)]
          have hdiv : |Real.sin (t * (Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2))| /
              (Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2) ≤ 2 / ‖ξ‖ := by
            refine (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans ?_
            exact (div_le_div_of_nonneg_left zero_le_one (half_pos hpos) hω).trans_eq
              (by field_simp [hpos.ne'])
          have hpow3 : (‖ξ‖ ^ 4 / 2) * (2 / ‖ξ‖) = ‖ξ‖ ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp [hpos.ne']
          calc
            (‖ξ‖ ^ 4 / 2) * (Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
                (|Real.sin (t * (Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2))| /
                  (Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2)))
              ≤ (‖ξ‖ ^ 4 / 2) * (Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (2 / ‖ξ‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le) (by positivity)
            _ = ((‖ξ‖ ^ 4 / 2) * (2 / ‖ξ‖)) * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) := by ring
            _ = ‖ξ‖ ^ (3 : ℝ) * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) := by rw [hpow3]
      exact (mul_le_mul hker (norm_bochnerFourier_ofReal_le_l1WeightedNorm le_rfl hu₀ ξ)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
  exact ⟨hsq_int, hl2_bd.trans_eq (by ring)⟩

private lemma l2_closedBall_profileB_le_aux {n k : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hsk : 0 ≤ (k : ℝ) - s)
    {L_term : ℕ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {B_prof : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ → EuclideanSpace ℝ (Fin n) → ℂ}
    (hL_meas : ∀ p t, Measurable (L_term p t))
    (hL_bd : ∀ p : ℕ, ∃ C > 0, ∀ {t : ℝ}, 0 ≤ t →
      ∀ {ξ : EuclideanSpace ℝ (Fin n)}, ξ ≠ 0 →
        |L_term p t ξ| ≤ C * ‖ξ‖ ^ (-s) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) * ‖ξ‖ ^ (3 * p))
    (hB_def : ∀ u t ξ, B_prof k u t ξ =
      ∑ p ∈ Finset.range (k / 3 + 1), (L_term p t ξ : ℂ) * momentPoly n (k - 3 * p) u ξ) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ), MemL1Weighted n (k : ℝ) u → ∀ t ≥ (0 : ℝ),
      IntegrableOn (fun ξ ↦ ‖B_prof k u t ξ‖ ^ 2) (Metric.closedBall 0 1) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖B_prof k u t ξ‖ ^ 2) ≤
        C * l1WeightedNorm n (k : ℝ) u * (1 + t) ^ (-(n : ℝ) / 8 + s / 4 - (k : ℝ) / 4) := by
  obtain ⟨C_l2, hC_l2, hl2⟩ := l2_closedBall_rpow_mul_exp_neg_le_of_nonneg hn
    (m := (k : ℝ) - s) (c := 1 / 4) hsk (by norm_num)
  choose CL hCL_pos hCL using hL_bd
  let Kp : ℕ → ℝ := fun p ↦
    CL p * ((2 * Real.pi) ^ (-(n : ℝ) / 2) / (Nat.factorial (k - 3 * p) : ℝ))
  let C_tot : ℝ := (∑ p ∈ Finset.range (k / 3 + 1), Kp p) * C_l2
  have hC_pos : 0 < C_tot := mul_pos (Finset.sum_pos (fun p _ ↦ mul_pos (hCL_pos p) (by positivity))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩) hC_l2
  refine ⟨C_tot, hC_pos, fun u hu t ht ↦ ?_⟩
  obtain ⟨hg_int, hg_bd⟩ := hl2 t ht
  have hp_mem : ∀ p ∈ Finset.range (k / 3 + 1),
      MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (L_term p t ξ : ℂ) * momentPoly n (k - 3 * p) u ξ)
        2 (volume.restrict (Metric.closedBall 0 1)) ∧
      Real.sqrt (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(L_term p t ξ : ℂ) * momentPoly n (k - 3 * p) u ξ‖ ^ 2) ≤
        Kp p * l1WeightedNorm n (k : ℝ) u * C_l2 *
          (1 + t) ^ (-(n : ℝ) / 8 - ((k : ℝ) - s) / 4) := by
    intro p hp
    have hsub_le : ((k - 3 * p : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k (3 * p)
    have hmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (L_term p t ξ : ℂ) * momentPoly n (k - 3 * p) u ξ)
        (volume.restrict (Metric.closedBall 0 1)) :=
      ((Complex.continuous_ofReal.measurable.comp (hL_meas p t)).mul
        (continuous_momentPoly (hu.mono hsub_le)).measurable).aestronglyMeasurable
    obtain ⟨hm, _, hbd⟩ := memLp_closedBall_of_ae_le hmeas
      (K := Kp p * l1WeightedNorm n (k : ℝ) u)
      (mul_nonneg (mul_nonneg (hCL_pos p).le (by positivity)) (l1WeightedNorm_nonneg n (k : ℝ) u))
      (mul_nonneg hC_l2.le (Real.rpow_nonneg (by linarith) _)) hg_int hg_bd
      (by
        filter_upwards [ae_ne_zero_closedBall hn] with ξ hξ0
        have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        refine ⟨mul_nonneg (Real.rpow_nonneg hξ_pos.le _) (Real.exp_pos _).le, ?_⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hadd : 3 * p + (k - 3 * p) = k := by
          have := Finset.mem_range.mp hp; omega
        have hm_p := (norm_momentPoly_le (hu.mono hsub_le) ξ).trans
          (mul_le_mul_of_nonneg_left (l1WeightedNorm_mono hsub_le hu) (by positivity))
        have hrpow : ‖ξ‖ ^ (-s) * (‖ξ‖ ^ (3 * p) * ‖ξ‖ ^ (k - 3 * p)) = ‖ξ‖ ^ ((k : ℝ) - s) := by
          rw [← pow_add, hadd, ← Real.rpow_natCast ‖ξ‖ k, ← Real.rpow_add hξ_pos,
            add_comm, sub_eq_add_neg]
        have hpos_p := hCL_pos p
        exact (mul_le_mul (hCL p ht hξ0) hm_p (norm_nonneg _) (by positivity)).trans_eq
          (by
            rw [show CL p * ‖ξ‖ ^ (-s) * Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4) * ‖ξ‖ ^ (3 * p) *
                  ((2 * Real.pi) ^ (-(n : ℝ) / 2) / (Nat.factorial (k - 3 * p) : ℝ) *
                    ‖ξ‖ ^ (k - 3 * p) * l1WeightedNorm n (k : ℝ) u) =
                Kp p * l1WeightedNorm n (k : ℝ) u *
                  ((‖ξ‖ ^ (-s) * (‖ξ‖ ^ (3 * p) * ‖ξ‖ ^ (k - 3 * p))) *
                    Real.exp (-(1 / 4) * t * ‖ξ‖ ^ 4)) by
              dsimp only [Kp]; ring, hrpow]))
    exact ⟨hm, hbd.trans_eq (by ring)⟩
  obtain ⟨_, hsum_int, hsum_bd⟩ := memLp_closedBall_finsetSum (Finset.range (k / 3 + 1)) hp_mem
  rw [funext (hB_def u t)]
  refine ⟨hsum_int, hsum_bd.trans_eq ?_⟩
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    show -(n : ℝ) / 8 - ((k : ℝ) - s) / 4 = -(n : ℝ) / 8 + s / 4 - (k : ℝ) / 4 by ring]
  dsimp only [C_tot]; ring

/-- Low-frequency $L^2(\overline{B}(0, 1))$ decay estimate for the homogeneous profile component
$B_0^k(t, \xi)$: for $n \ge 1$ and $k \in \mathbb{N}$, there exists $C > 0$ such that for all
$u \in L^{1,k}(\mathbb{R}^n)$ and $t \ge 0$,
$\|B_0^k(t, \cdot)\|_{L^2(\overline{B}(0, 1))} \le C \|u\|_{1,k} (1 + t)^{-n/8 - k/4}$. -/
theorem l2_closedBall_lowFreqProfileB₀_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ), MemL1Weighted n (k : ℝ) u → ∀ t ≥ (0 : ℝ),
      IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖lowFreqProfileB₀ k u t ξ‖ ^ 2)
        (Metric.closedBall 0 1) volume ∧
      Real.sqrt
        (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖lowFreqProfileB₀ k u t ξ‖ ^ 2) ≤
        C * l1WeightedNorm n (k : ℝ) u * (1 + t) ^ (-(n : ℝ) / 8 - (k : ℝ) / 4) := by
  obtain ⟨C, hC, hbd⟩ := l2_closedBall_profileB_le_aux (k := k) hn (s := 0)
    (by simp [Nat.cast_nonneg]) (fun p t ↦ measurable_lowFreqTerm₀ p t)
    (fun p ↦ by
      obtain ⟨C, hC, h⟩ := abs_lowFreqTerm₀_le_exp_quarter (n := n) p
      exact ⟨C, hC, fun {t} ht {ξ} _ ↦ (h ht ξ).trans_eq (by simp)⟩)
    (lowFreqProfileB₀_def k)
  exact ⟨C, hC, fun u hu t ht ↦ by simpa only [zero_div, add_zero] using hbd u hu t ht⟩

/-- Low-frequency $L^2(\overline{B}(0, 1))$ decay estimate for the homogeneous profile component
$B_1^k(t, \xi)$ ($k \ge 1$): for $n \ge 1$ and $k \ge 1$, there exists $C > 0$ such that for all
$u \in L^{1,k}(\mathbb{R}^n)$ and $t \ge 0$,
$\|B_1^k(t, \cdot)\|_{L^2(\overline{B}(0, 1))} \le
C \|u\|_{1,k} (1 + t)^{-n/8 + 1/4 - k/4}$. -/
theorem l2_closedBall_lowFreqProfileB₁_le {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ), MemL1Weighted n (k : ℝ) u → ∀ t ≥ (0 : ℝ),
      IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖lowFreqProfileB₁ k u t ξ‖ ^ 2)
        (Metric.closedBall 0 1) volume ∧
      Real.sqrt
        (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖lowFreqProfileB₁ k u t ξ‖ ^ 2) ≤
        C * l1WeightedNorm n (k : ℝ) u * (1 + t) ^ (-(n : ℝ) / 8 + 1 / 4 - (k : ℝ) / 4) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact l2_closedBall_profileB_le_aux (k := k) hn (s := 1) (by linarith)
    (fun p t ↦ measurable_lowFreqTerm₁ p t)
    (fun p ↦ by
      obtain ⟨C, hC, h⟩ := abs_lowFreqTerm₁_le_exp_quarter (n := n) p
      exact ⟨C, hC, fun {t} ht {ξ} hξ ↦ (h ht hξ).trans_eq
        (by rw [Real.rpow_neg_one, div_eq_mul_inv])⟩)
    (lowFreqProfileB₁_def k)

end ComponentBounds

end Papers.arxiv_1907_09299
