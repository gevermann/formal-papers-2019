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
public import Papers.arxiv_1907_09299.MildSolution

import Papers.arxiv_1907_09299.AppendixOscillatory
import Papers.arxiv_1907_09299.LowFreqAsymptotics
import Papers.arxiv_1907_09299.MildSolutionUniqueness
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Optimal Low-Frequency Estimates at Zeroth and First Order

Uniform first-order low-frequency $L^2(\overline{B}(0, 1))$ upper bounds, dimension-dependent
sharp two-sided low-frequency solution norm estimates ($n = 1$, $n = 2$, $n \ge 3$), and sharp
two-sided first-order asymptotic profile estimates on $\overline{B}(0, 1)$ for genuine mild
solutions of $u_{tt} - \Delta u + \Delta^2 u_t = 0$ on $\mathbb{R}^n$, formalizing Sections 4
and 5 of `main.tex` (`arXiv:1907.09299v1`) under standard Lean
axioms: `lowFreqProfileA₁_zero_eq`, Theorem 4.3 (lines 710–745), Theorem 4.4 (lines 747–773),
and Section 5 (lines 1327–1539; `Moments.lean`).
-/

public section
noncomputable section
open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Pointwise Real
namespace Papers.arxiv_1907_09299

/-- Explicit Fourier-normalized formula for the leading low-frequency profile $A_1^0(t, \xi)$. -/
theorem lowFreqProfileA₁_zero_eq {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : lowFreqProfileA₁ 0 u t ξ =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x : EuclideanSpace ℝ (Fin n), u x : ℝ) : ℂ) *
        ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) := by
  rw [lowFreqProfileA₁_zero_deg, lowFreqProfileB₁_zero_eq]; push_cast; ring

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev CBall (n : ℕ) : Set (Euc n) := Metric.closedBall 0 1
private abbrev L2Euc (n : ℕ) := Lp ℝ 2 (volume : Measure (Euc n))
private lemma gamma_one_cond {n : ℕ} (hn : 1 ≤ n) :
    (n = 1 ∧ 1 / 2 < (1 : ℝ)) ∨ (n = 2 ∧ 0 < (1 : ℝ)) ∨ (3 ≤ n ∧ 0 ≤ (1 : ℝ)) := by
  rcases eq_or_ne n 1 with rfl | _; · exact Or.inl ⟨rfl, by norm_num⟩
  rcases eq_or_ne n 2 with rfl | _; · exact Or.inr (Or.inl ⟨rfl, by norm_num⟩)
  exact Or.inr (Or.inr ⟨by omega, by norm_num⟩)
private lemma integrableOn_closedBall_of_le {n : ℕ} (f : Euc n → ℝ) (M : ℝ) (hm : Measurable f)
    (hb : ∀ ξ ∈ CBall n, |f ξ| ≤ M) : IntegrableOn f (CBall n) volume :=
  (integrableOn_const (C := M) measure_closedBall_lt_top.ne).mono' hm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_closedBall).mono fun ξ hξ ↦ Real.norm_eq_abs _ ▸ hb ξ hξ)
private lemma memLp_cb {n : ℕ} {f : Euc n → ℂ} (hm : Measurable f)
    (hi : IntegrableOn (fun ξ ↦ ‖f ξ‖ ^ 2) (CBall n) volume) :
    MemLp f 2 (volume.restrict (CBall n)) :=
  (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hi
private lemma continuous_bochnerFourier_local {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {u : Euc n → ℝ}
    (hu : MemL1Weighted n γ u) :
    Continuous (fun ξ : Euc n ↦ bochnerFourier (fun x ↦ (u x : ℂ)) ξ) := by
  have hint := Complex.ofRealCLM.integrable_comp (hu.integrable hγ)
  rw [show (fun ξ ↦ bochnerFourier (fun x ↦ (u x : ℂ)) ξ) = fun ξ ↦
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (𝓕 (fun x ↦ (u x : ℂ)) ((2 * Real.pi)⁻¹ • ξ))
    from funext fun ξ ↦ by
      rw [bochnerFourier_eq_smul_fourier, finrank_euclideanSpace_fin, Complex.real_smul]]
  exact continuous_const.mul (hint.continuous_fourier.comp
    ((continuous_const (y := (2 * Real.pi)⁻¹)).smul continuous_id))
private lemma continuous_momentPoly_local {n : ℕ} (k : ℕ) {u : Euc n → ℝ}
    (hu : MemL1Weighted n (k : ℝ) u) : Continuous (momentPoly n k u) := by
  rw [show momentPoly n k u = fun ξ ↦
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * momentPolyRaw n k u ξ from funext fun ξ ↦ by
        rw [momentPoly_eq_smul_momentPolyRaw hu ξ, Complex.real_smul],
    funext (momentPolyRaw_def n k u)]
  exact continuous_const.mul (continuous_finsetSum _ fun α _ ↦ continuous_const.mul
    (continuous_finsetProd _ fun j _ ↦ (continuous_const.mul (Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j))).pow (α j)))
private lemma measurable_lowFreqProfileB₀_of_le_two {n : ℕ} (k : ℕ) (hk : k ≤ 2) {u : Euc n → ℝ}
    (hu : MemL1Weighted n (k : ℝ) u) (t : ℝ) : Measurable (lowFreqProfileB₀ k u t) := by
  rw [show lowFreqProfileB₀ k u t = fun ξ ↦
      ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) : ℝ) : ℂ) * momentPoly n k u ξ
    from funext fun ξ ↦ by
      rw [lowFreqProfileB₀_def, show k / 3 = 0 by omega, Finset.sum_range_one, Nat.mul_zero,
        Nat.sub_zero, lowFreqTerm₀_zero]]
  exact ((by fun_prop : Continuous fun ξ : Euc n ↦
    ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) : ℝ) : ℂ)).mul
    (continuous_momentPoly_local k hu)).measurable
private lemma measurable_lowFreqProfileB₁_of_le_two {n : ℕ} (k : ℕ) (hk : k ≤ 2) {u : Euc n → ℝ}
    (hu : MemL1Weighted n (k : ℝ) u) (t : ℝ) : Measurable (lowFreqProfileB₁ k u t) := by
  rw [show lowFreqProfileB₁ k u t = fun ξ ↦
      ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) *
        momentPoly n k u ξ from funext fun ξ ↦ by
    rw [lowFreqProfileB₁_def, show k / 3 = 0 by omega, Finset.sum_range_one, Nat.mul_zero,
      Nat.sub_zero, lowFreqTerm₁_zero]]
  exact (Complex.continuous_ofReal.measurable.comp
    (((by fun_prop : Continuous fun ξ : Euc n ↦
      Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4)).measurable).mul
      (((by fun_prop : Continuous fun ξ : Euc n ↦ Real.sin (t * ‖ξ‖)).measurable).div
        continuous_norm.measurable))).mul (continuous_momentPoly_local k hu).measurable
private lemma sqrt_integral_norm_sq_eq_norm_toLp {n : ℕ} {f : Euc n → ℂ}
    (hf : MemLp f 2 (volume.restrict (CBall n))) :
    Real.sqrt (∫ ξ in CBall n, ‖f ξ‖ ^ 2) = ‖hf.toLp f‖ := by
  rw [← MemLp.norm_toLp_sq hf, Real.sqrt_sq (norm_nonneg _)]
private lemma memLp_closedBall_add {n : ℕ} {f₁ f₂ : Euc n → ℂ} {b₁ b₂ : ℝ}
    (h1 : MemLp f₁ 2 (volume.restrict (CBall n)) ∧ Real.sqrt (∫ ξ in CBall n, ‖f₁ ξ‖ ^ 2) ≤ b₁)
    (h2 : MemLp f₂ 2 (volume.restrict (CBall n)) ∧ Real.sqrt (∫ ξ in CBall n, ‖f₂ ξ‖ ^ 2) ≤ b₂) :
    MemLp (fun ξ ↦ f₁ ξ + f₂ ξ) 2 (volume.restrict (CBall n)) ∧
      IntegrableOn (fun ξ ↦ ‖f₁ ξ + f₂ ξ‖ ^ 2) (CBall n) volume ∧
      Real.sqrt (∫ ξ in CBall n, ‖f₁ ξ + f₂ ξ‖ ^ 2) ≤ b₁ + b₂ := by
  have hm : MemLp (fun ξ ↦ f₁ ξ + f₂ ξ) 2 (volume.restrict (CBall n)) := h1.1.add h2.1
  have htoLp : hm.toLp (fun ξ ↦ f₁ ξ + f₂ ξ) = h1.1.toLp f₁ + h2.1.toLp f₂ := by
    ext1; filter_upwards [hm.coeFn_toLp, Lp.coeFn_add (h1.1.toLp f₁) (h2.1.toLp f₂),
      h1.1.coeFn_toLp, h2.1.coeFn_toLp] with ξ ha hb hc hd; rw [ha, hb, Pi.add_apply, hc, hd]
  refine ⟨hm, (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm, ?_⟩
  rw [sqrt_integral_norm_sq_eq_norm_toLp hm, htoLp]
  exact (norm_add_le _ _).trans (by
    rw [← sqrt_integral_norm_sq_eq_norm_toLp h1.1, ← sqrt_integral_norm_sq_eq_norm_toLp h2.1]
    exact add_le_add h1.2 h2.2)
private lemma l2ClosedBall_sandwich_of_ae_add {n : ℕ} (f m r : Euc n → ℂ)
    (hm : MemLp m 2 (volume.restrict (CBall n))) (hr : MemLp r 2 (volume.restrict (CBall n)))
    (hae : f =ᵐ[volume.restrict (CBall n)] fun ξ ↦ m ξ + r ξ) :
    IntegrableOn (fun ξ ↦ ‖f ξ‖ ^ 2) (CBall n) volume ∧
      Real.sqrt (∫ ξ in CBall n, ‖m ξ‖ ^ 2) - Real.sqrt (∫ ξ in CBall n, ‖r ξ‖ ^ 2) ≤
        Real.sqrt (∫ ξ in CBall n, ‖f ξ‖ ^ 2) ∧
      Real.sqrt (∫ ξ in CBall n, ‖f ξ‖ ^ 2) ≤
        Real.sqrt (∫ ξ in CBall n, ‖m ξ‖ ^ 2) + Real.sqrt (∫ ξ in CBall n, ‖r ξ‖ ^ 2) := by
  have hf : MemLp f 2 (volume.restrict (CBall n)) := (hm.add hr).ae_eq hae.symm
  have htoLp : hf.toLp f = hm.toLp m + hr.toLp r := by
    ext1; filter_upwards [hf.coeFn_toLp, hae, Lp.coeFn_add (hm.toLp m) (hr.toLp r),
      hm.coeFn_toLp, hr.coeFn_toLp] with ξ h1 h2 h3 h4 h5; rw [h1, h2, h3, Pi.add_apply, h4, h5]
  rw [sqrt_integral_norm_sq_eq_norm_toLp hm, sqrt_integral_norm_sq_eq_norm_toLp hr,
    sqrt_integral_norm_sq_eq_norm_toLp hf]
  refine ⟨(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf, ?_,
    htoLp ▸ norm_add_le _ _⟩
  have htri := norm_add_le (hf.toLp f) (-hr.toLp r)
  rw [show hf.toLp f + -hr.toLp r = hm.toLp m by rw [htoLp, add_neg_cancel_right],
    norm_neg] at htri; linarith
private lemma bochnerPlancherelReal_ae_closedBall {n : ℕ} {γ₀ γ₁ : ℝ} (hγ₀ : 0 ≤ γ₀)
    (hγ₁ : 0 ≤ γ₁) {u₀ u₁ : L2Euc n} {u : ℝ → L2Euc n} (hu₀_sob : MemSobolevPaper n 1 u₀)
    (hu₀ : MemL1Weighted n γ₀ (⇑u₀)) (hu₁ : MemL1Weighted n γ₁ (⇑u₁))
    (hu : IsDampedWaveSolution n u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ξ ∂(volume.restrict (CBall n)), (bochnerPlancherelReal n (u t)) ξ =
      (waveKernel₀ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ +
        ((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * (waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ +
        (waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₁ x : ℂ)) ξ := by
  refine ae_restrict_of_ae ?_
  filter_upwards [bochnerPlancherelReal_ae_of_isDampedWaveSolution hu₀_sob hu ht,
    coeFn_bochnerPlancherelReal_of_memL1Weighted hγ₀ hu₀,
    coeFn_bochnerPlancherelReal_of_memL1Weighted hγ₁ hu₁] with ξ hsol h0 h1
  rw [hsol, waveFourierSol_def, h0, h1]; ring
private lemma l2_closedBall_lowFreqProfileA₁_zero_eq {n : ℕ} (u₁ : Euc n → ℝ) {t : ℝ}
    (ht : 0 ≤ t) : MemLp (lowFreqProfileA₁ 0 u₁ t) 2 (volume.restrict (CBall n)) ∧
      Real.sqrt (∫ ξ in CBall n, ‖lowFreqProfileA₁ 0 u₁ t ξ‖ ^ 2) =
        (2 * Real.pi) ^ (-(n : ℝ) / 2) * |∫ x, u₁ x| * Real.sqrt (∫ ξ in CBall n,
          Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)) := by
  set c : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * |∫ x, u₁ x|
  have hmeas : Measurable (lowFreqProfileA₁ 0 u₁ t) := by
    rw [funext (lowFreqProfileA₁_zero_eq u₁ t)]
    exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (((by fun_prop : Continuous fun ξ : Euc n ↦
        Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4)).measurable).mul
        (((by fun_prop : Continuous fun ξ : Euc n ↦ Real.sin (t * ‖ξ‖)).measurable).div
          continuous_norm.measurable)))
  have hpt : ∀ ξ : Euc n, ‖lowFreqProfileA₁ 0 u₁ t ξ‖ ^ 2 =
      c ^ 2 * (Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)) := fun ξ ↦ by
    have hexp : Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) ^ 2 = Real.exp (-t * ‖ξ‖ ^ 4) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [lowFreqProfileA₁_zero_eq, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2)),
      show (2 * Real.pi) ^ (-(n : ℝ) / 2) * |∫ x, u₁ x| = c from rfl,
      mul_pow c, sq_abs, mul_pow (Real.exp _), hexp, div_pow]
  refine ⟨memLp_cb hmeas (by simp_rw [hpt]; exact
    (integrableOn_closedBall_exp_mul_sin_sq_div_norm_sq n ht 1).const_mul _), ?_⟩
  simp_rw [hpt]; rw [integral_const_mul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq (mul_nonneg (by positivity) (abs_nonneg _))]
private def firstOrderRem {n : ℕ} (u₀ u₁ : Euc n → ℝ) (t : ℝ) (ξ : Euc n) : ℂ :=
  (((waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₁ x : ℂ)) ξ - lowFreqProfileA₁ 1 u₁ t ξ) +
    ((waveKernel₀ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ - lowFreqProfileA₀ 0 u₀ t ξ)) +
    ((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * (waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ
private lemma measurable_firstOrder_pieces {n : ℕ} {u₀ u₁ : Euc n → ℝ}
    (hu₀ : MemL1Weighted n 0 u₀) (hu₁ : MemL1Weighted n 1 u₁) (t : ℝ) :
    Measurable (lowFreqProfileB₀ 0 u₀ t) ∧ Measurable (lowFreqProfileB₁ 1 u₁ t) ∧
    Measurable (fun ξ ↦ (waveKernel₀ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ -
      lowFreqProfileA₀ 0 u₀ t ξ) ∧
    Measurable (fun ξ ↦ (waveKernel₁ t ξ : ℂ) * bochnerFourier (fun x ↦ (u₁ x : ℂ)) ξ -
      lowFreqProfileA₁ 1 u₁ t ξ) ∧
    Measurable (fun ξ : Euc n ↦ ((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * (waveKernel₁ t ξ : ℂ) *
      bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ) := by
  have hm_B₀ := measurable_lowFreqProfileB₀_of_le_two 0 (by decide) (by simpa using hu₀) t
  have hm_B₁ := measurable_lowFreqProfileB₁_of_le_two 1 (by decide) (by simpa using hu₁) t
  have hm_A₁0 : Measurable (lowFreqProfileA₁ 0 u₁ t) := by
    rw [funext (lowFreqProfileA₁_zero_deg u₁ t)]
    exact measurable_lowFreqProfileB₁_of_le_two 0 (by decide)
      (by simpa using hu₁.mono zero_le_one) t
  have hc0 : Measurable (fun ξ : Euc n ↦ (waveKernel₀ t ξ : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_waveKernel₀ (n := n) |>.comp
      (continuous_const.prodMk continuous_id))).measurable
  have hc1 : Measurable (fun ξ : Euc n ↦ (waveKernel₁ t ξ : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_waveKernel₁ (n := n) |>.comp
      (continuous_const.prodMk continuous_id))).measurable
  refine ⟨hm_B₀, hm_B₁, ?_, ?_, ?_⟩
  · simp only [lowFreqProfileA₀_zero_deg]
    exact (hc0.mul (continuous_bochnerFourier_local le_rfl hu₀).measurable).sub hm_B₀
  · simp only [lowFreqProfileA₁_succ]
    exact (hc1.mul (continuous_bochnerFourier_local zero_le_one hu₁).measurable).sub
      (hm_A₁0.add hm_B₁)
  · exact (((Complex.continuous_ofReal.comp ((continuous_norm.pow 4).div_const 2)).measurable).mul
      hc1).mul (continuous_bochnerFourier_local le_rfl hu₀).measurable
private lemma firstOrder_decomp {n : ℕ} (hn : 1 ≤ n) {u₀ u₁ : L2Euc n} {u : ℝ → L2Euc n}
    (hu₀_sob : MemSobolevPaper n 1 u₀) (hu₀ : MemL1Weighted n 0 (⇑u₀))
    (hu₁ : MemL1Weighted n 1 (⇑u₁)) (hu : IsDampedWaveSolution n u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ξ ↦ lowFreqProfileB₁ 1 (⇑u₁) t ξ + lowFreqProfileB₀ 0 (⇑u₀) t ξ) 2
      (volume.restrict (CBall n)) ∧
    MemLp (firstOrderRem (⇑u₀) (⇑u₁) t) 2 (volume.restrict (CBall n)) ∧
    Real.sqrt (∫ ξ in CBall n, ‖firstOrderRem (⇑u₀) (⇑u₁) t ξ‖ ^ 2) ≤
      Real.sqrt (∫ ξ in CBall n, ‖(waveKernel₁ t ξ : ℂ) *
          bochnerFourier (fun x ↦ (u₁ x : ℂ)) ξ - lowFreqProfileA₁ 1 (⇑u₁) t ξ‖ ^ 2) +
        Real.sqrt (∫ ξ in CBall n, ‖(waveKernel₀ t ξ : ℂ) *
          bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ - lowFreqProfileA₀ 0 (⇑u₀) t ξ‖ ^ 2) +
        Real.sqrt (∫ ξ in CBall n, ‖((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * (waveKernel₁ t ξ : ℂ) *
          bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ‖ ^ 2) ∧
    ((fun ξ ↦ (bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ) =ᵐ[
      volume.restrict (CBall n)] fun ξ ↦
      (lowFreqProfileB₁ 1 (⇑u₁) t ξ + lowFreqProfileB₀ 0 (⇑u₀) t ξ) +
        firstOrderRem (⇑u₀) (⇑u₁) t ξ) := by
  obtain ⟨_, _, hE₀⟩ :=
    l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀_le hn (γ := 0) le_rfl
  obtain ⟨_, _, hB₀⟩ := l2_closedBall_lowFreqProfileB₀_le hn 0
  obtain ⟨_, _, hQ⟩ := l2_closedBall_quartic_waveKernel₁_bochnerFourier_le hn
  obtain ⟨_, _, hE₁⟩ :=
    l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁_le hn (gamma_one_cond hn)
  obtain ⟨_, _, hB₁⟩ := l2_closedBall_lowFreqProfileB₁_le hn (k := 1) le_rfl
  obtain ⟨hmB₀, hmB₁, hmE₀, hmE₁, hmQ⟩ := measurable_firstOrder_pieces hu₀ hu₁ t
  have hiE₀ := (hE₀ (⇑u₀) hu₀ t ht).1; simp only [Nat.floor_zero] at hiE₀
  have hiE₁ := (hE₁ (⇑u₁) hu₁ t ht).1; simp only [Nat.floor_one] at hiE₁
  have hlead := memLp_closedBall_add
    ⟨memLp_cb hmB₁ (hB₁ (⇑u₁) (by simpa using hu₁) t ht).1, le_rfl⟩
    ⟨memLp_cb hmB₀ (hB₀ (⇑u₀) (by simpa using hu₀) t ht).1, le_rfl⟩
  have hr12 := memLp_closedBall_add ⟨memLp_cb hmE₁ hiE₁, le_rfl⟩ ⟨memLp_cb hmE₀ hiE₀, le_rfl⟩
  have hr123 := memLp_closedBall_add ⟨hr12.1, hr12.2.2⟩
    ⟨memLp_cb hmQ (hQ (⇑u₀) hu₀ t ht).1, le_rfl⟩
  refine ⟨hlead.1, hr123.1, hr123.2.2, ?_⟩
  filter_upwards [bochnerPlancherelReal_ae_closedBall le_rfl zero_le_one hu₀_sob hu₀ hu₁ hu ht]
    with ξ hξ; dsimp only [firstOrderRem]; rw [hξ, lowFreqProfileA₀_zero_deg,
      lowFreqProfileA₁_succ]; ring

/-- Uniform first-order low-frequency $L^2(\overline{B}(0, 1))$ upper bound: for $n \ge 1$,
there exists $C > 0$ independent of $t$ and the initial data such that for every genuine mild
solution $u$ and $t \ge 0$, $\|\widehat{u(t)} - A_1^0(t)\|_{L^2(\overline{B}(0, 1))}
\le C (\|u_0\|_{1,0} + \|u_1\|_{1,1}) (1 + t)^{-n/8}$. -/
theorem l2_closedBall_mildSol_sub_lowFreqProfileA₁_zero_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemSobolevPaper n 1 u₀ → MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) →
      IsDampedWaveSolution n u₀ u₁ u → ∀ t ≥ (0 : ℝ), IntegrableOn
        (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ‖ ^ 2)
        (Metric.closedBall 0 1) volume ∧ Real.sqrt (∫ ξ in Metric.closedBall 0 1,
          ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ‖ ^ 2) ≤
        C * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) * (1 + t) ^ (-(n : ℝ) / 8) := by
  obtain ⟨C₁, _, hE₀⟩ :=
    l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀_le hn (γ := 0) le_rfl
  obtain ⟨C₂, _, hB₀⟩ := l2_closedBall_lowFreqProfileB₀_le hn 0
  obtain ⟨C₃, hC₃, hQ⟩ := l2_closedBall_quartic_waveKernel₁_bochnerFourier_le hn
  obtain ⟨C₄, _, hE₁⟩ :=
    l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁_le hn (gamma_one_cond hn)
  obtain ⟨C₅, _, hB₁⟩ := l2_closedBall_lowFreqProfileB₁_le hn (k := 1) le_rfl
  set C : ℝ := max (C₁ + C₂ + C₃) (C₄ + C₅)
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < C₁ + C₂ + C₃) (le_max_left _ _),
    fun u₀ u₁ u hu₀_sob hu₀ hu₁ hu t ht ↦ ?_⟩
  obtain ⟨hm_lead, hm_rem, hrem_tri, hae⟩ := firstOrder_decomp hn hu₀_sob hu₀ hu₁ hu ht
  obtain ⟨hmB₀, hmB₁, _, _, _⟩ := measurable_firstOrder_pieces hu₀ hu₁ t
  have hp1 := (hE₀ (⇑u₀) hu₀ t ht).2; simp only [Nat.floor_zero, zero_div, sub_zero] at hp1
  have hp2 := hB₀ (⇑u₀) (by simpa using hu₀) t ht
  simp only [Nat.cast_zero, zero_div, sub_zero] at hp2
  have hp3 := (hQ (⇑u₀) hu₀ t ht).2; have hp4 := (hE₁ (⇑u₁) hu₁ t ht).2
  simp only [Nat.floor_one, show -(n : ℝ) / 8 + 1 / 4 - 1 / 4 = -(n : ℝ) / 8 by ring] at hp4
  have hp5 := hB₁ (⇑u₁) (by simpa using hu₁) t ht
  simp only [Nat.cast_one, show -(n : ℝ) / 8 + 1 / 4 - 1 / 4 = -(n : ℝ) / 8 by ring] at hp5
  have h12 := memLp_closedBall_add ⟨memLp_cb hmB₁ hp5.1, hp5.2⟩ ⟨memLp_cb hmB₀ hp2.1, hp2.2⟩
  obtain ⟨hint, _, hup⟩ := l2ClosedBall_sandwich_of_ae_add _ _ _ hm_lead hm_rem hae
  refine ⟨hint, (hup.trans (add_le_add h12.2.2 (hrem_tri.trans (add_le_add (add_le_add hp4 hp1)
    hp3)))).trans ?_⟩
  have hrpow3 : (1 + t) ^ (-(n : ℝ) / 8 - 3 / 4) ≤ (1 + t) ^ (-(n : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h0_nn := l1WeightedNorm_nonneg n 0 (⇑u₀); have h1_nn := l1WeightedNorm_nonneg n 1 (⇑u₁)
  have ht_nn : 0 ≤ (1 + t) ^ (-(n : ℝ) / 8) := Real.rpow_nonneg (by linarith) _
  have hq_le := mul_le_mul_of_nonneg_left hrpow3 (mul_nonneg hC₃.le h0_nn)
  have hmax0 := mul_le_mul_of_nonneg_right (le_max_left (C₁ + C₂ + C₃) (C₄ + C₅)) h0_nn
  have hmax1 := mul_le_mul_of_nonneg_right (le_max_right (C₁ + C₂ + C₃) (C₄ + C₅)) h1_nn
  nlinarith

private abbrev FirstData (n : ℕ) (u₀ u₁ : L2Euc n) (u : ℝ → L2Euc n) : Prop :=
  MemSobolevPaper n 1 u₀ ∧ MemL1Weighted n 0 (⇑u₀) ∧ MemL1Weighted n 1 (⇑u₁) ∧
    IsDampedWaveSolution n u₀ u₁ u
private lemma l2_closedBall_mildSol_sandwich_master {n : ℕ} (hn : 1 ≤ n)
    {rate : ℝ → ℝ} {t₀ A₁ A₂ : ℝ} (ht₀ : 1 ≤ t₀) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hosc_up : ∀ t ≥ t₀, Real.sqrt (∫ ξ in CBall n,
        Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)) ≤ A₂ * rate t)
    (hrate_ge : ∀ t ≥ t₀, t ^ (-(n : ℝ) / 8 + 1 / 4) ≤ rate t)
    (hosc_low : ∀ᶠ t : ℝ in atTop, A₁ * rate t ≤ Real.sqrt (∫ ξ in CBall n,
        Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2))) :
    (∃ C > 0, ∀ u₀ u₁ u, FirstData n u₀ u₁ u → ∀ t ≥ t₀,
        IntegrableOn (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) (CBall n) volume ∧
        Real.sqrt (∫ ξ in CBall n, ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) ≤
          C * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) * rate t) ∧
    (∃ C₁ > 0, ∃ C₂ > 0, ∀ u₀ u₁ u, FirstData n u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
        C₁ * |∫ x, u₁ x| * rate t ≤
          Real.sqrt (∫ ξ in CBall n, ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) ∧
        Real.sqrt (∫ ξ in CBall n, ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) ≤
          C₂ * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) * rate t) := by
  have hdecay_le : ∀ t ≥ t₀, (1 + t) ^ (-(n : ℝ) / 8) ≤ rate t := fun t ht ↦ by
    have ht1 : 1 ≤ t := ht₀.trans ht
    exact ((Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ht1) (by linarith)
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans
      (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))).trans (hrate_ge t ht)
  have hratio : Tendsto (fun t : ℝ ↦ (1 + t) ^ (-(n : ℝ) / 8) / rate t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4))
      (by filter_upwards [eventually_ge_atTop t₀] with t ht
          have ht_pos : 0 < t := zero_lt_one.trans_le (ht₀.trans ht)
          exact div_nonneg (Real.rpow_nonneg (by linarith) _)
            ((Real.rpow_nonneg ht_pos.le _).trans (hrate_ge t ht))) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le (ht₀.trans ht)
    exact ((div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_pos_of_pos ht_pos _) (hrate_ge t ht)).trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos ht_pos (by linarith)
          (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
        (Real.rpow_nonneg ht_pos.le _))).trans_eq (by rw [← Real.rpow_sub ht_pos]; congr 1; ring)
  obtain ⟨C_err, hCerr_pos, herr⟩ := l2_closedBall_mildSol_sub_lowFreqProfileA₁_zero_le hn
  set c_pi : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2); have hc_pi : 0 < c_pi := by positivity
  set C₁ : ℝ := c_pi * A₁ / 2; set C₂ : ℝ := c_pi * A₂ + C_err
  have hC₁_pos : 0 < C₁ := by positivity
  have hstep : ∀ u₀ u₁ u, FirstData n u₀ u₁ u → ∀ t ≥ t₀,
      IntegrableOn (fun ξ ↦ ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) (CBall n) volume ∧
      Real.sqrt (∫ ξ in CBall n, ‖lowFreqProfileA₁ 0 (⇑u₁) t ξ‖ ^ 2) - Real.sqrt (∫ ξ in CBall n,
          ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ‖ ^ 2) ≤
        Real.sqrt (∫ ξ in CBall n, ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) ∧
      Real.sqrt (∫ ξ in CBall n, ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) ≤
        C₂ * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) * rate t := by
    rintro u₀ u₁ u ⟨hu₀_sob, hu₀, hu₁, hu⟩ t ht
    have ht0 : 0 ≤ t := (zero_le_one.trans ht₀).trans ht
    obtain ⟨hmA, hA_eq⟩ := l2_closedBall_lowFreqProfileA₁_zero_eq (⇑u₁) ht0
    obtain ⟨hu_int, hrev, hu_up⟩ := l2ClosedBall_sandwich_of_ae_add
      (fun ξ ↦ (bochnerPlancherelReal n (u t)) ξ) (lowFreqProfileA₁ 0 (⇑u₁) t)
      (fun ξ ↦ (bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ) hmA
      (((Lp.memLp (bochnerPlancherelReal n (u t))).restrict (CBall n)).sub hmA)
      (.of_forall fun ξ ↦ by dsimp only; ring)
    have hP_le : |∫ x, u₁ x| ≤ l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁) := by
      linarith [(abs_integral_le_l1WeightedNorm le_rfl (hu₁.mono zero_le_one)).trans
        (l1WeightedNorm_mono zero_le_one hu₁), l1WeightedNorm_nonneg n 0 (⇑u₀)]
    have hD_nn := add_nonneg (l1WeightedNorm_nonneg n 0 (⇑u₀)) (l1WeightedNorm_nonneg n 1 (⇑u₁))
    have hA_bd : Real.sqrt (∫ ξ in CBall n, ‖lowFreqProfileA₁ 0 (⇑u₁) t ξ‖ ^ 2) ≤
        c_pi * A₂ * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) * rate t := by
      rw [hA_eq]; exact (mul_le_mul (mul_le_mul_of_nonneg_left hP_le hc_pi.le) (hosc_up t ht)
        (Real.sqrt_nonneg _) (mul_nonneg hc_pi.le hD_nn)).trans_eq (by ring)
    have herr_bd' := (herr u₀ u₁ u hu₀_sob hu₀ hu₁ hu t ht0).2.trans
      (mul_le_mul_of_nonneg_left (hdecay_le t ht) (mul_nonneg hCerr_pos.le hD_nn))
    exact ⟨hu_int, hrev, hu_up.trans ((add_le_add hA_bd herr_bd').trans_eq (by dsimp [C₂]; ring))⟩
  refine ⟨⟨C₂, by positivity, fun u₀ u₁ u hd t ht ↦ ⟨(hstep u₀ u₁ u hd t ht).1,
      (hstep u₀ u₁ u hd t ht).2.2⟩⟩, ⟨C₁, hC₁_pos, C₂, by positivity, fun u₀ u₁ u hd ↦ ?_⟩⟩
  by_cases hP0 : |∫ x, u₁ x| = 0
  · filter_upwards [eventually_ge_atTop t₀] with t ht; rw [hP0, mul_zero, zero_mul]
    exact ⟨Real.sqrt_nonneg _, (hstep u₀ u₁ u hd t ht).2.2⟩
  · have hP_pos : 0 < |∫ x, u₁ x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hP0)
    set D : ℝ := l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)
    have hD_pos : 0 < D + 1 := by
      linarith [l1WeightedNorm_nonneg n 0 (⇑u₀), l1WeightedNorm_nonneg n 1 (⇑u₁)]
    filter_upwards [eventually_ge_atTop t₀, hosc_low, hratio.eventually (Iio_mem_nhds
      (div_pos (mul_pos hC₁_pos hP_pos) (mul_pos hCerr_pos hD_pos)))] with t ht hlow hrat
    obtain ⟨hu₀_sob, hu₀, hu₁, hu⟩ := hd
    obtain ⟨_, hrev, hup⟩ := hstep u₀ u₁ u ⟨hu₀_sob, hu₀, hu₁, hu⟩ t ht; refine ⟨?_, hup⟩
    have ht0 : 0 ≤ t := (zero_le_one.trans ht₀).trans ht
    have hrate_pos := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) (hdecay_le t ht)
    have herr_small : Real.sqrt (∫ ξ in CBall n,
        ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ‖ ^ 2) ≤
        C₁ * |∫ x, u₁ x| * rate t := (herr u₀ u₁ u hu₀_sob hu₀ hu₁ hu t ht0).2.trans
        ((mul_le_mul (by nlinarith [hCerr_pos]) ((div_le_iff₀ hrate_pos).1 (le_of_lt hrat))
          (Real.rpow_nonneg (by linarith) _) (mul_pos hCerr_pos hD_pos).le).trans_eq
          (by field_simp [hCerr_pos.ne', hD_pos.ne']))
    have hA_lb : 2 * (C₁ * |∫ x, u₁ x| * rate t) ≤
        Real.sqrt (∫ ξ in CBall n, ‖lowFreqProfileA₁ 0 (⇑u₁) t ξ‖ ^ 2) := by
      rw [(l2_closedBall_lowFreqProfileA₁_zero_eq (⇑u₁) ht0).2]
      exact (by dsimp only [C₁]; ring :
        2 * (C₁ * |∫ x, u₁ x| * rate t) = c_pi * |∫ x, u₁ x| * (A₁ * rate t)).trans_le
        (mul_le_mul_of_nonneg_left hlow (mul_nonneg hc_pi.le hP_pos.le))
    linarith

/-- Sharp $1$-dimensional two-sided asymptotic bounds on
$\|\widehat{u(t)}\|_{L^2(\overline{B}(0, 1))}$ at rate $\sqrt{t}$. -/
theorem exists_bounds_l2_closedBall_mildSol_fin_one :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))),
        MemSobolevPaper 1 1 u₀ → MemL1Weighted 1 0 (⇑u₀) → MemL1Weighted 1 1 (⇑u₁) →
        IsDampedWaveSolution 1 u₀ u₁ u → ∀ᶠ t : ℝ in atTop, C₁ * |∫ x, u₁ x| * Real.sqrt t ≤
            Real.sqrt (∫ ξ in Metric.closedBall 0 1, ‖(bochnerPlancherelReal 1 (u t)) ξ‖ ^ 2) ∧
          Real.sqrt (∫ ξ in Metric.closedBall 0 1, ‖(bochnerPlancherelReal 1 (u t)) ξ‖ ^ 2) ≤
            C₂ * (l1WeightedNorm 1 0 (⇑u₀) + l1WeightedNorm 1 1 (⇑u₁)) * Real.sqrt t := by
  obtain ⟨B₁, hB₁, B₂, hB₂, _, hev, hupp⟩ :=
    exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_fin_one
  obtain ⟨C₁, hC₁, C₂, hC₂, hbd⟩ := (l2_closedBall_mildSol_sandwich_master le_rfl le_rfl
    (Real.sqrt_pos.2 hB₁) (Real.sqrt_pos.2 hB₂)
    (fun t ht ↦ (Real.sqrt_le_sqrt (hupp t ht)).trans_eq (Real.sqrt_mul hB₂.le t))
    (fun t ht ↦ by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num))
    (hev.mono fun t ht ↦ (Real.sqrt_mul hB₁.le t).symm.trans_le (Real.sqrt_le_sqrt ht.1))).2
  exact ⟨C₁, hC₁, C₂, hC₂, fun u₀ u₁ u h1 h2 h3 h4 ↦ hbd u₀ u₁ u ⟨h1, h2, h3, h4⟩⟩

/-- Sharp $2$-dimensional two-sided asymptotic bounds on
$\|\widehat{u(t)}\|_{L^2(\overline{B}(0, 1))}$ at rate $\sqrt{\log t}$. -/
theorem exists_bounds_l2_closedBall_mildSol_fin_two :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
        MemSobolevPaper 2 1 u₀ → MemL1Weighted 2 0 (⇑u₀) → MemL1Weighted 2 1 (⇑u₁) →
        IsDampedWaveSolution 2 u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
          C₁ * |∫ x, u₁ x| * Real.sqrt (Real.log t) ≤
            Real.sqrt (∫ ξ in Metric.closedBall 0 1, ‖(bochnerPlancherelReal 2 (u t)) ξ‖ ^ 2) ∧
          Real.sqrt (∫ ξ in Metric.closedBall 0 1, ‖(bochnerPlancherelReal 2 (u t)) ξ‖ ^ 2) ≤
            C₂ * (l1WeightedNorm 2 0 (⇑u₀) + l1WeightedNorm 2 1 (⇑u₁)) *
              Real.sqrt (Real.log t) := by
  obtain ⟨B₁, hB₁, B₂, hB₂, _, hev, hupp⟩ :=
    exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_fin_two
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  obtain ⟨C₁, hC₁, C₂, hC₂, hbd⟩ :=
    (l2_closedBall_mildSol_sandwich_master (by decide) he1 (Real.sqrt_pos.2 hB₁)
      (Real.sqrt_pos.2 hB₂)
      (fun t ht ↦ (Real.sqrt_le_sqrt (hupp t ht)).trans_eq (Real.sqrt_mul hB₂.le _))
      (fun t ht ↦ by
        rw [show -(2 : ℕ) / (8 : ℝ) + 1 / 4 = 0 by norm_num, Real.rpow_zero]
        exact Real.sqrt_one ▸ Real.sqrt_le_sqrt
          ((Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) ht)))
      (hev.mono fun t ht ↦ (Real.sqrt_mul hB₁.le _).symm.trans_le (Real.sqrt_le_sqrt ht.1))).2
  exact ⟨C₁, hC₁, C₂, hC₂, fun u₀ u₁ u h1 h2 h3 h4 ↦ hbd u₀ u₁ u ⟨h1, h2, h3, h4⟩⟩

private lemma three_le_both {n : ℕ} (hn : 3 ≤ n) :
    (∃ C > 0, ∀ u₀ u₁ u, FirstData n u₀ u₁ u → ∀ t ≥ (1 : ℝ),
        IntegrableOn (fun ξ : Euc n ↦ ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) (CBall n) volume ∧
        Real.sqrt (∫ ξ in CBall n, ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) ≤
          C * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) *
            t ^ (-(n : ℝ) / 8 + 1 / 4)) ∧
    (∃ C₁ > 0, ∃ C₂ > 0, ∀ u₀ u₁ u, FirstData n u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
        C₁ * |∫ x, u₁ x| * t ^ (-(n : ℝ) / 8 + 1 / 4) ≤
          Real.sqrt (∫ ξ in CBall n, ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) ∧
        Real.sqrt (∫ ξ in CBall n, ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) ≤
          C₂ * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) *
            t ^ (-(n : ℝ) / 8 + 1 / 4)) := by
  obtain ⟨B₁, hB₁, B₂, hB₂, _, hev, hupp⟩ :=
    exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_of_three_le n hn
  have hsp : ∀ {t : ℝ}, 0 ≤ t →
      Real.sqrt (t ^ (-(n : ℝ) / 4 + 1 / 2)) = t ^ (-(n : ℝ) / 8 + 1 / 4) := fun {t} ht ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht]; congr 1; ring
  exact l2_closedBall_mildSol_sandwich_master (by omega) le_rfl (Real.sqrt_pos.2 hB₁)
    (Real.sqrt_pos.2 hB₂)
    (fun t ht ↦ (Real.sqrt_le_sqrt (hupp t (zero_lt_one.trans_le ht))).trans_eq
      ((Real.sqrt_mul hB₂.le _).trans (by rw [hsp (zero_le_one.trans ht)])))
    (fun _ _ ↦ le_rfl) ((eventually_ge_atTop (0 : ℝ)).and hev |>.mono fun t ⟨ht0, ht⟩ ↦
      ((Real.sqrt_mul hB₁.le _).trans (by rw [hsp ht0])).symm.trans_le (Real.sqrt_le_sqrt ht.1))

/-- Uniform higher-dimensional ($n \ge 3$) low-frequency $L^2(\overline{B}(0, 1))$ upper bound
for all $t \ge 1$. -/
theorem l2_closedBall_mildSol_le_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ C > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemSobolevPaper n 1 u₀ → MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) →
      IsDampedWaveSolution n u₀ u₁ u → ∀ t ≥ (1 : ℝ),
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2)
        (Metric.closedBall 0 1) volume ∧
      Real.sqrt (∫ ξ in Metric.closedBall 0 1, ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) ≤
        C * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) *
          t ^ (-(n : ℝ) / 8 + 1 / 4) := by
  obtain ⟨C, hC, hbd⟩ := (three_le_both hn).1
  exact ⟨C, hC, fun u₀ u₁ u h1 h2 h3 h4 ↦ hbd u₀ u₁ u ⟨h1, h2, h3, h4⟩⟩

/-- Sharp higher-dimensional ($n \ge 3$) two-sided asymptotic bounds on
$\|\widehat{u(t)}\|_{L^2(\overline{B}(0, 1))}$ at rate $t^{-n/8 + 1/4}$. -/
theorem exists_bounds_l2_closedBall_mildSol_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n 1 u₀ → MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) →
        IsDampedWaveSolution n u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
          C₁ * |∫ x, u₁ x| * t ^ (-(n : ℝ) / 8 + 1 / 4) ≤
            Real.sqrt (∫ ξ in Metric.closedBall 0 1, ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) ∧
          Real.sqrt (∫ ξ in Metric.closedBall 0 1, ‖(bochnerPlancherelReal n (u t)) ξ‖ ^ 2) ≤
            C₂ * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) *
              t ^ (-(n : ℝ) / 8 + 1 / 4) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbd⟩ := (three_le_both hn).2
  exact ⟨C₁, hC₁, C₂, hC₂, fun u₀ u₁ u h1 h2 h3 h4 ↦ hbd u₀ u₁ u ⟨h1, h2, h3, h4⟩⟩

private lemma pos_closedBall_exp_neg_fourth {n : ℕ} :
    0 < ∫ η in CBall n, Real.exp (-‖η‖ ^ 4) := by
  have hint := integrableOn_closedBall_of_le (fun η : Euc n ↦ Real.exp (-‖η‖ ^ 4)) 1 (by fun_prop)
    fun η _ ↦ by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hball_pos : 0 < volume.real (CBall n) := ENNReal.toReal_pos
    (measure_closedBall_pos volume (0 : Euc n) one_pos).ne' measure_closedBall_lt_top.ne
  calc (0 : ℝ) < Real.exp (-1) * volume.real (CBall n) := by positivity
    _ = ∫ _ in CBall n, Real.exp (-1) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ η in CBall n, Real.exp (-‖η‖ ^ 4) :=
        setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne) hint
          measurableSet_closedBall fun η hη ↦ Real.exp_le_exp.2 <| neg_le_neg <|
            pow_le_one₀ (norm_nonneg η) (mem_closedBall_zero_iff.1 hη)
private lemma rescale_closedBall_exp_trig_sq_ge {n : ℕ} {t : ℝ} (ht1 : 1 ≤ t) (trig : ℝ → ℝ)
    (htrig : Measurable trig) (htrig_nn : ∀ x, 0 ≤ trig x) (htrig_le : ∀ x, trig x ≤ 1) :
    t ^ (-(n : ℝ) / 4) * (∫ η in CBall n, Real.exp (-‖η‖ ^ 4) * trig (t ^ (3 / 4 : ℝ) * ‖η‖)) ≤
      ∫ ξ in CBall n, Real.exp (-t * ‖ξ‖ ^ 4) * trig (t * ‖ξ‖) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  let R : ℝ := t ^ (-(1 / 4 : ℝ)); have hR_pos : 0 < R := Real.rpow_pos_of_pos ht_pos _
  have hR4 : t * R ^ 4 = 1 := by
    rw [show R ^ 4 = t ^ (-1 : ℝ) by
      rw [← Real.rpow_natCast R 4, ← Real.rpow_mul ht_pos.le]; norm_num,
      Real.rpow_neg_one, mul_inv_cancel₀ ht_pos.ne']
  have hR_sub : R • CBall n ⊆ CBall n := by
    rintro _ ⟨η, hη, rfl⟩; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR_pos.le]
    exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num))
      (mem_closedBall_zero_iff.1 hη) (norm_nonneg η) zero_le_one).trans_eq (one_mul 1)
  let fₜ : Euc n → ℝ := fun ξ ↦ Real.exp (-t * ‖ξ‖ ^ 4) * trig (t * ‖ξ‖)
  have hfₜ_int := integrableOn_closedBall_of_le fₜ 1
    (((by fun_prop : Continuous fun ξ : Euc n ↦ Real.exp (-t * ‖ξ‖ ^ 4)).measurable).mul
      (htrig.comp (measurable_const.mul continuous_norm.measurable))) fun ξ _ ↦ by
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (htrig_nn _))]
    exact (mul_le_of_le_one_left (htrig_nn _) (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))).trans (htrig_le _)
  have hcomp := Measure.setIntegral_comp_smul_of_pos volume fₜ (CBall n) hR_pos
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
  have hsc : ∫ ξ in R • CBall n, fₜ ξ = R ^ n * ∫ η in CBall n, fₜ (R • η) := by
    have h1 := congrArg (R ^ n * ·) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hR_pos.ne'), one_mul] at h1; exact h1.symm
  have hRn : R ^ n = t ^ (-(n : ℝ) / 4) := by
    rw [← Real.rpow_natCast R n, ← Real.rpow_mul ht_pos.le]; congr 1; ring
  have htR : t * R = t ^ (3 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one t]; rw [← Real.rpow_add ht_pos]; norm_num
  have hfₜ_scale : ∀ η : Euc n,
      fₜ (R • η) = Real.exp (-‖η‖ ^ 4) * trig (t ^ (3 / 4 : ℝ) * ‖η‖) := fun η ↦ by
    dsimp only [fₜ]; rw [norm_smul, Real.norm_of_nonneg hR_pos.le, mul_pow,
      show -t * (R ^ 4 * ‖η‖ ^ 4) = -(t * R ^ 4) * ‖η‖ ^ 4 by ring,
      hR4, neg_one_mul, ← mul_assoc t R ‖η‖, htR]
  calc t ^ (-(n : ℝ) / 4) * (∫ η in CBall n, Real.exp (-‖η‖ ^ 4) * trig (t ^ (3 / 4 : ℝ) * ‖η‖))
      = R ^ n * ∫ η in CBall n, fₜ (R • η) := by rw [hRn]; simp_rw [hfₜ_scale]
    _ = ∫ ξ in R • CBall n, fₜ ξ := hsc.symm
    _ ≤ ∫ ξ in CBall n, fₜ ξ := setIntegral_mono_set hfₜ_int
        (.of_forall fun ξ ↦ mul_nonneg (Real.exp_pos _).le (htrig_nn _)) hR_sub.eventuallySubset
private lemma integral_closedBall_linear_sin_sq_eq {n : ℕ} (hn : 1 ≤ n) (P : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) : IntegrableOn (fun ξ : Euc n ↦
        (Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)) *
          (∑ j : Fin n, P j * ξ j) ^ 2) (CBall n) volume ∧
      ∫ ξ in CBall n, (Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)) *
          (∑ j : Fin n, P j * ξ j) ^ 2 = (n : ℝ)⁻¹ * (∑ j : Fin n, P j ^ 2) *
          ∫ ξ in CBall n, Real.exp (-t * ‖ξ‖ ^ 4) * Real.sin (t * ‖ξ‖) ^ 2 := by
  let g : ℝ → ℝ := fun r ↦ Real.exp (-t * r ^ 4) * (Real.sin (t * r) ^ 2 / r ^ 2)
  have hg_meas : Measurable (fun ξ : Euc n ↦ g ‖ξ‖) :=
    ((by fun_prop : Continuous fun ξ : Euc n ↦ Real.exp (-t * ‖ξ‖ ^ 4)).measurable).mul
      (((by fun_prop : Continuous fun ξ : Euc n ↦ Real.sin (t * ‖ξ‖) ^ 2).measurable).div
        (continuous_norm.pow 2).measurable)
  have hnorm_g : ∀ ξ : Euc n,
      ‖ξ‖ ^ 2 * g ‖ξ‖ = Real.exp (-t * ‖ξ‖ ^ 4) * Real.sin (t * ‖ξ‖) ^ 2 := fun ξ ↦ by
    by_cases h0 : ‖ξ‖ = 0 <;> [simp [h0, g]; (dsimp only [g]; field_simp [pow_ne_zero 2 h0])]
  have hg_int : IntegrableOn (fun ξ : Euc n ↦ ‖ξ‖ ^ 2 * |g ‖ξ‖|) (CBall n) volume := by
    rw [show (fun ξ : Euc n ↦ ‖ξ‖ ^ 2 * |g ‖ξ‖|) =
      fun ξ ↦ Real.exp (-t * ‖ξ‖ ^ 4) * Real.sin (t * ‖ξ‖) ^ 2 from funext fun ξ ↦ by
        rw [abs_of_nonneg
          (mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) (sq_nonneg _))), hnorm_g]]
    exact integrableOn_closedBall_of_le _ 1 (by fun_prop) fun ξ _ ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) (by positivity)))).trans
        (Real.sin_sq_le_one _)
  have hjk_int : ∀ j k : Fin n,
      IntegrableOn (fun ξ : Euc n ↦ P j * P k * (ξ j * ξ k * g ‖ξ‖)) (CBall n) volume :=
    fun j k ↦ by
      refine (hg_int.const_mul |P j * P k|).mono'
        (measurable_const.mul (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).measurable.mul
          (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).measurable).mul
            hg_meas)).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, ← abs_mul (P j) (P k)]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (abs_nonneg _)
      exact (mul_le_mul (Real.norm_eq_abs (ξ j) ▸ PiLp.norm_apply_le ξ j)
        (Real.norm_eq_abs (ξ k) ▸ PiLp.norm_apply_le ξ k) (abs_nonneg _)
        (norm_nonneg _)).trans_eq (sq ‖ξ‖).symm
  have hexpand : (fun ξ : Euc n ↦ (Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)) *
      (∑ j : Fin n, P j * ξ j) ^ 2) =
      fun ξ ↦ ∑ j : Fin n, ∑ k : Fin n, P j * P k * (ξ j * ξ k * g ‖ξ‖) := funext fun ξ ↦ by
    dsimp only [g]; rw [pow_two (∑ j : Fin n, P j * ξ j), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexpand]
  refine ⟨integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hjk_int j k, ?_⟩
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hjk_int j k]
  have hrow : ∀ j : Fin n, (∫ ξ in CBall n, ∑ k : Fin n, P j * P k * (ξ j * ξ k * g ‖ξ‖)) =
      P j ^ 2 * ((n : ℝ)⁻¹ * ∫ ξ in CBall n, ‖ξ‖ ^ 2 * g ‖ξ‖) := fun j ↦ by
    rw [integral_finsetSum _ fun k _ ↦ hjk_int j k]
    have hterm : ∀ k : Fin n, ∫ ξ in CBall n, P j * P k * (ξ j * ξ k * g ‖ξ‖) =
        if k = j then P j ^ 2 * ((n : ℝ)⁻¹ * ∫ ξ in CBall n, ‖ξ‖ ^ 2 * g ‖ξ‖) else 0 := fun k ↦ by
      rw [integral_const_mul]
      by_cases hkj : k = j
      · subst hkj; rw [ite_eq_left rfl, show P k * P k = P k ^ 2 by ring,
          show (fun ξ : Euc n ↦ ξ k * ξ k * g ‖ξ‖) = fun ξ ↦ ξ k ^ 2 * g ‖ξ‖
            from funext fun ξ ↦ by ring, integral_closedBall_sq_coord_radial_eq hn k g hg_int]
      · rw [ite_eq_right hkj, integral_closedBall_coord_mul_coord_radial_eq_zero (Ne.symm hkj) g,
          mul_zero]
    simp_rw [hterm]; simp
  simp_rw [hrow, ← Finset.sum_mul, hnorm_g]; ring
private lemma eventually_l2_closedBall_B₁_one_add_B₀_zero_ge {n : ℕ} (hn : 1 ≤ n) :
    ∃ K > 0, ∀ᶠ t : ℝ in atTop, ∀ (u₀ u₁ : Euc n → ℝ), MemL1Weighted n 1 u₁ →
        K * Real.sqrt ((∫ x, u₀ x) ^ 2 + ∑ j : Fin n, (∫ x, x j * u₁ x) ^ 2) *
          t ^ (-(n : ℝ) / 8) ≤ Real.sqrt (∫ ξ in CBall n,
            ‖lowFreqProfileB₁ 1 u₁ t ξ + lowFreqProfileB₀ 0 u₀ t ξ‖ ^ 2) := by
  have hI₀_pos : 0 < ∫ η in CBall n, Real.exp (-‖η‖ ^ 4) := pos_closedBall_exp_neg_fourth
  set I₀ : ℝ := ∫ η in CBall n, Real.exp (-‖η‖ ^ 4)
  set c_pi : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2); have hc_pi : 0 < c_pi := by positivity
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  set K : ℝ := c_pi * Real.sqrt (I₀ / (4 * (n : ℝ)))
  have hK_pos : 0 < K := mul_pos hc_pi (Real.sqrt_pos.2 (by positivity))
  refine ⟨K, hK_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually
      (eventually_integral_closedBall_radial_mul_sin_sq_ge hn (fun r ↦ Real.exp (-r ^ 4))
        pos_closedBall_exp_neg_fourth),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually
      (eventually_integral_closedBall_radial_mul_cos_sq_ge hn (fun r ↦ Real.exp (-r ^ 4))
        pos_closedBall_exp_neg_fourth)] with t ht1 hsin_lb hcos_lb u₀ u₁ hu₁
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hpt : ∀ ξ : Euc n, ‖lowFreqProfileB₁ 1 u₁ t ξ + lowFreqProfileB₀ 0 u₀ t ξ‖ ^ 2 =
      c_pi ^ 2 * ((Real.exp (-t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) ^ 2 / ‖ξ‖ ^ 2)) *
        (∑ j : Fin n, (∫ x, x j * u₁ x) * ξ j) ^ 2 +
        (∫ x, u₀ x) ^ 2 * (Real.exp (-t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) ^ 2)) := fun ξ ↦ by
    have hB1 : lowFreqProfileB₁ 1 u₁ t ξ = -Complex.I *
        ((c_pi * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ‖ξ‖) / ‖ξ‖) *
          ∑ j : Fin n, (∫ x, x j * u₁ x) * ξ j : ℝ) : ℂ) := by
      rw [lowFreqProfileB₁_def, show (1 : ℕ) / 3 = 0 by decide, Finset.sum_range_one,
        Nat.mul_zero, Nat.sub_zero, lowFreqTerm₁_zero, momentPoly_one_deg hu₁ ξ,
        Complex.real_smul]; push_cast; ring
    have hB0 : lowFreqProfileB₀ 0 u₀ t ξ = ((c_pi * (∫ x, u₀ x) *
        Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) : ℝ) : ℂ) := by
      rw [lowFreqProfileB₀_zero_eq]; dsimp only [c_pi]; push_cast; ring
    have hexp : Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) ^ 2 = Real.exp (-t * ‖ξ‖ ^ 4) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hB1, hB0, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [← hexp, ← div_pow]; ring
  have hint_cos := integrableOn_closedBall_of_le
    (fun ξ : Euc n ↦ Real.exp (-t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) ^ 2) 1 (by fun_prop)
    fun ξ _ ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))).trans
        (Real.cos_sq_le_one _)
  obtain ⟨hint_B1, hB1_eq⟩ := integral_closedBall_linear_sin_sq_eq hn (fun j ↦ ∫ x, x j * u₁ x)
    ht_pos.le
  have hsin_scale := (by ring : (I₀ / 4) * t ^ (-(n : ℝ) / 4) =
      t ^ (-(n : ℝ) / 4) * ((1 / 4 : ℝ) * I₀)).trans_le
    ((mul_le_mul_of_nonneg_left hsin_lb (Real.rpow_nonneg ht_pos.le _)).trans
      (rescale_closedBall_exp_trig_sq_ge (n := n) ht1 (fun x ↦ Real.sin x ^ 2) (by fun_prop)
        (fun _ ↦ sq_nonneg _) Real.sin_sq_le_one))
  have hcos_scale := (by ring : (I₀ / 4) * t ^ (-(n : ℝ) / 4) =
      t ^ (-(n : ℝ) / 4) * ((1 / 4 : ℝ) * I₀)).trans_le
    ((mul_le_mul_of_nonneg_left hcos_lb (Real.rpow_nonneg ht_pos.le _)).trans
      (rescale_closedBall_exp_trig_sq_ge (n := n) ht1 (fun x ↦ Real.cos x ^ 2) (by fun_prop)
        (fun _ ↦ sq_nonneg _) Real.cos_sq_le_one))
  have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hsq_lb : (K * Real.sqrt ((∫ x, u₀ x) ^ 2 + ∑ j : Fin n, (∫ x, x j * u₁ x) ^ 2) *
      t ^ (-(n : ℝ) / 8)) ^ 2 ≤
      ∫ ξ in CBall n, ‖lowFreqProfileB₁ 1 u₁ t ξ + lowFreqProfileB₀ 0 u₀ t ξ‖ ^ 2 := by
    simp_rw [hpt]; rw [integral_const_mul, integral_add hint_B1 (hint_cos.const_mul _),
      integral_const_mul, hB1_eq]
    have hsum_nn : 0 ≤ ∑ j : Fin n, (∫ x, x j * u₁ x) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpart1 :=
      mul_le_mul_of_nonneg_left hsin_scale (mul_nonneg (inv_nonneg.2 hn_pos.le) hsum_nn)
    have hpart2 : (n : ℝ)⁻¹ * (I₀ / 4) * t ^ (-(n : ℝ) / 4) * (∫ x, u₀ x) ^ 2 ≤
        (∫ x, u₀ x) ^ 2 * ∫ ξ in CBall n, Real.exp (-t * ‖ξ‖ ^ 4) * Real.cos (t * ‖ξ‖) ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hinv_le (by positivity))
        (Real.rpow_nonneg ht_pos.le _)) (sq_nonneg _)).trans
        ((by ring : 1 * (I₀ / 4) * t ^ (-(n : ℝ) / 4) * (∫ x, u₀ x) ^ 2 =
          (∫ x, u₀ x) ^ 2 * ((I₀ / 4) * t ^ (-(n : ℝ) / 4))).trans_le
          (mul_le_mul_of_nonneg_left hcos_scale (sq_nonneg _)))
    have htp : (t ^ (-(n : ℝ) / 8)) ^ 2 = t ^ (-(n : ℝ) / 4) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, htp, show K ^ 2 = c_pi ^ 2 * (I₀ / (4 * (n : ℝ))) by
      dsimp only [K]; rw [mul_pow, Real.sq_sqrt (by positivity)],
      Real.sq_sqrt (add_nonneg (sq_nonneg _) hsum_nn)]
    exact (by field_simp [hn_pos.ne'] : c_pi ^ 2 * (I₀ / (4 * (n : ℝ))) *
      ((∫ x, u₀ x) ^ 2 + ∑ j : Fin n, (∫ x, x j * u₁ x) ^ 2) * t ^ (-(n : ℝ) / 4) =
      c_pi ^ 2 * ((n : ℝ)⁻¹ * (I₀ / 4) * t ^ (-(n : ℝ) / 4) *
        ((∫ x, u₀ x) ^ 2 + ∑ j : Fin n, (∫ x, x j * u₁ x) ^ 2))).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c_pi))
  exact (Real.sqrt_sq (mul_nonneg (mul_nonneg hK_pos.le (Real.sqrt_nonneg _))
    (Real.rpow_nonneg ht_pos.le _))).symm.trans_le (Real.sqrt_le_sqrt hsq_lb)

/-- Sharp two-sided $t^{-n/8}$ low-frequency bounds after subtracting `lowFreqProfileA₁ 0`
in all dimensions $n \ge 1$. -/
theorem exists_bounds_l2_closedBall_mildSol_sub_lowFreqProfileA₁_zero {n : ℕ} (hn : 1 ≤ n) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n 1 u₀ → MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) →
        IsDampedWaveSolution n u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
          C₁ * Real.sqrt ((∫ x, u₀ x) ^ 2 + ∑ j : Fin n, (∫ x, x j * u₁ x) ^ 2) *
              t ^ (-(n : ℝ) / 8) ≤ Real.sqrt (∫ ξ in Metric.closedBall 0 1,
              ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ‖ ^ 2) ∧
          Real.sqrt (∫ ξ in Metric.closedBall 0 1,
              ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ‖ ^ 2) ≤
            C₂ * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) * t ^ (-(n : ℝ) / 8) := by
  obtain ⟨K, hK_pos, hB_ev⟩ := eventually_l2_closedBall_B₁_one_add_B₀_zero_ge hn
  obtain ⟨C₂, hC₂_pos, hupp⟩ := l2_closedBall_mildSol_sub_lowFreqProfileA₁_zero_le hn
  obtain ⟨C_q, hCq_pos, hQ⟩ := l2_closedBall_quartic_waveKernel₁_bochnerFourier_le hn
  set C₁ : ℝ := K / 2; have hC₁_pos : 0 < C₁ := half_pos hK_pos
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun u₀ u₁ u hu₀_sob hu₀ hu₁ hu ↦ ?_⟩
  have hlim_E₁ := tendsto_l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁ hn
    (gamma_one_cond hn) hu₁
  simp only [Nat.floor_one, show (n : ℝ) / 8 - 1 / 4 + 1 / 4 = (n : ℝ) / 8 by ring] at hlim_E₁
  have hlim_E₀ := tendsto_l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀ hn
    le_rfl hu₀; simp only [Nat.floor_zero, zero_div, add_zero] at hlim_E₀
  have hlim_Q : Tendsto (fun t : ℝ ↦ t ^ ((n : ℝ) / 8) * Real.sqrt (∫ ξ in CBall n,
      ‖((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * (waveKernel₁ t ξ : ℂ) *
        bochnerFourier (fun x ↦ (u₀ x : ℂ)) ξ‖ ^ 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)
        ).const_mul (C_q * l1WeightedNorm n 0 (⇑u₀)))
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        mul_nonneg (Real.rpow_nonneg ht _) (Real.sqrt_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have h1t := Real.rpow_le_rpow_of_nonpos ht_pos (by linarith : t ≤ 1 + t)
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)] : -(n : ℝ) / 8 - 3 / 4 ≤ 0)
    exact (mul_le_mul_of_nonneg_left ((hQ (⇑u₀) hu₀ t ht_pos.le).2.trans
      (mul_le_mul_of_nonneg_left h1t (mul_nonneg hCq_pos.le (l1WeightedNorm_nonneg n 0 _))))
      (Real.rpow_nonneg ht_pos.le _)).trans_eq (by
        rw [mul_left_comm (t ^ ((n : ℝ) / 8)), ← Real.rpow_add ht_pos]; congr 2; ring)
  have hlim_sum := (hlim_E₁.add hlim_E₀).add hlim_Q; rw [add_zero, add_zero] at hlim_sum
  set M : ℝ := Real.sqrt ((∫ x, u₀ x) ^ 2 + ∑ j : Fin n, (∫ x, x j * u₁ x) ^ 2)
  have hupp_ev : ∀ᶠ t : ℝ in atTop, Real.sqrt (∫ ξ in CBall n,
      ‖(bochnerPlancherelReal n (u t)) ξ - lowFreqProfileA₁ 0 (⇑u₁) t ξ‖ ^ 2) ≤
      C₂ * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) * t ^ (-(n : ℝ) / 8) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    exact (hupp u₀ u₁ u hu₀_sob hu₀ hu₁ hu t ht_pos.le).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht_pos (by linarith)
        (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
        (mul_nonneg hC₂_pos.le (add_nonneg (l1WeightedNorm_nonneg n 0 _)
          (l1WeightedNorm_nonneg n 1 _))))
  by_cases hM0 : M = 0
  · filter_upwards [hupp_ev] with t ht; rw [hM0, mul_zero, zero_mul]
    exact ⟨Real.sqrt_nonneg _, ht⟩
  · have hM_pos : 0 < M := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hM0)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hB_ev, hupp_ev,
      hlim_sum.eventually (Iio_mem_nhds (mul_pos hC₁_pos hM_pos))] with t ht1 hB_lb hup hrem_lt
    refine ⟨?_, hup⟩; have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    obtain ⟨hm_lead, hm_rem, hrem_tri, hae⟩ := firstOrder_decomp hn hu₀_sob hu₀ hu₁ hu ht_pos.le
    obtain ⟨_, hrev, _⟩ := l2ClosedBall_sandwich_of_ae_add _ _ _ hm_lead hm_rem hae
    have hmul := mul_le_mul_of_nonneg_left hrem_tri (Real.rpow_nonneg ht_pos.le ((n : ℝ) / 8))
    rw [mul_add, mul_add] at hmul
    have hprod : t ^ (-(n : ℝ) / 8) * t ^ ((n : ℝ) / 8) = 1 := by
      rw [← Real.rpow_add ht_pos, show -(n : ℝ) / 8 + (n : ℝ) / 8 = 0 by ring, Real.rpow_zero]
    have hrem_le : Real.sqrt (∫ ξ in CBall n, ‖firstOrderRem (⇑u₀) (⇑u₁) t ξ‖ ^ 2) ≤
        C₁ * M * t ^ (-(n : ℝ) / 8) :=
      (by rw [← mul_assoc, hprod, one_mul] : Real.sqrt _ =
        t ^ (-(n : ℝ) / 8) * (t ^ ((n : ℝ) / 8) * Real.sqrt _)).trans_le
        ((mul_le_mul_of_nonneg_left (hmul.trans (le_of_lt hrem_lt))
          (Real.rpow_nonneg ht_pos.le _)).trans_eq (by ring))
    have hlead_ge := hB_lb (⇑u₀) (⇑u₁) hu₁
    have h2C₁ : K * M * t ^ (-(n : ℝ) / 8) = 2 * (C₁ * M * t ^ (-(n : ℝ) / 8)) := by
      dsimp only [C₁]; ring
    linarith

/-- Sharp two-sided $t^{-n/8}$ low-frequency bounds after subtracting the explicit leading
diffusive wave profile in all dimensions $n \ge 1$. -/
theorem exists_bounds_l2_closedBall_mildSol_sub_leading {n : ℕ} (hn : 1 ≤ n) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemSobolevPaper n 1 u₀ → MemL1Weighted n 0 (⇑u₀) → MemL1Weighted n 1 (⇑u₁) →
        IsDampedWaveSolution n u₀ u₁ u → ∀ᶠ t : ℝ in atTop,
          C₁ * Real.sqrt ((∫ x, u₀ x) ^ 2 + ∑ j : Fin n, (∫ x, x j * u₁ x) ^ 2) *
              t ^ (-(n : ℝ) / 8) ≤
            Real.sqrt (∫ ξ in Metric.closedBall 0 1, ‖(bochnerPlancherelReal n (u t)) ξ -
                (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
                  ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
                    (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ)‖ ^ 2) ∧
          Real.sqrt (∫ ξ in Metric.closedBall 0 1, ‖(bochnerPlancherelReal n (u t)) ξ -
                (((2 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, u₁ x : ℝ) : ℂ) *
                  ((Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
                    (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ)‖ ^ 2) ≤
            C₂ * (l1WeightedNorm n 0 (⇑u₀) + l1WeightedNorm n 1 (⇑u₁)) * t ^ (-(n : ℝ) / 8) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbd⟩ :=
    exists_bounds_l2_closedBall_mildSol_sub_lowFreqProfileA₁_zero hn
  exact ⟨C₁, hC₁, C₂, hC₂, fun u₀ u₁ u h1 h2 h3 h4 ↦
    (hbd u₀ u₁ u h1 h2 h3 h4).mono fun t ht ↦ by simpa only [lowFreqProfileA₁_zero_eq] using ht⟩

end Papers.arxiv_1907_09299
