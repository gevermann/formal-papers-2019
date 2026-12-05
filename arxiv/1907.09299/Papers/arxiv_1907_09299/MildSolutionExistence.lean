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

public import Papers.arxiv_1907_09299.MildSolution

import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent

/-!
# Existence of Genuine Mild Solutions for the Structurally Damped Wave Equation

Proves that `Papers.arxiv_1907_09299.mildWaveSol u₀ u₁` is a genuine mild solution in
$C([0,\infty); H^1(\mathbb{R}^n)) \cap C^1([0,\infty); L^2(\mathbb{R}^n))$ satisfying the
integrated weak PDE against all Schwartz test functions whenever $u_0 \in H^1(\mathbb{R}^n)$ and
$u_1 \in L^2(\mathbb{R}^n)$.

## Main declarations

* `Papers.arxiv_1907_09299.integral_mul_schwartz_eq_inner_bochnerPlancherelReal`,
  `Papers.arxiv_1907_09299.coeFn_bochnerPlancherelReal_schwartz`: Parseval pairing and
  almost-everywhere Fourier integral representation on Schwartz test functions.
* `Papers.arxiv_1907_09299.isDampedWaveSolution_mildWaveSol`: existence of genuine mild
  solutions on $[0, \infty)$ for initial data in $H^1(\mathbb{R}^n) \times L^2(\mathbb{R}^n)$.

## Source correspondence

* `main.tex` (`arXiv:1907.09299v1`), Sections 1 and 3 (Eq. (1.1),
  (1.2), and (3.1)).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Topology
open scoped ENNReal InnerProductSpace Laplacian Real SchwartzMap

namespace Papers.arxiv_1907_09299

section SchwartzParseval

private lemma integral_mul_eq_inner_bochnerPlancherelReal {n : ℕ}
    (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ((∫ x : EuclideanSpace ℝ (Fin n), u x * v x : ℝ) : ℂ) =
      ⟪bochnerPlancherelReal n v, bochnerPlancherelReal n u⟫_ℂ := by
  rw [bochnerPlancherelReal_def, bochnerPlancherelReal_def, Lp.inner_bochnerPlancherelEquiv,
    L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp v, Complex.ofRealCLM.coeFn_compLp u] with x hv hu
  rw [hv, hu, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, RCLike.inner_apply,
    starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]

/-- Parseval pairing of $u \in L^2(\mathbb{R}^n)$ against a real Schwartz test function $\varphi$
via `bochnerPlancherelReal`. -/
theorem integral_mul_schwartz_eq_inner_bochnerPlancherelReal {n : ℕ}
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    ((∫ x : EuclideanSpace ℝ (Fin n), u x * φ x : ℝ) : ℂ) =
      ⟪bochnerPlancherelReal n (φ.toLp 2 volume), bochnerPlancherelReal n u⟫_ℂ := by
  rw [← integral_mul_eq_inner_bochnerPlancherelReal u (φ.toLp 2 volume)]
  congr 1; exact integral_congr_ae ((φ.coeFn_toLp 2 volume).mono fun x hx ↦ by dsimp only; rw [hx])

/-- Almost-everywhere agreement of `bochnerPlancherelReal` and `bochnerFourier` on real Schwartz
test functions. -/
theorem coeFn_bochnerPlancherelReal_schwartz {n : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    (⇑(bochnerPlancherelReal n (φ.toLp 2 volume)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      bochnerFourier (fun x ↦ (φ x : ℂ)) := by
  have hφ_int : Integrable (⇑(φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) volume :=
    (φ.integrable (μ := volume)).congr (φ.coeFn_toLp 2 volume).symm
  refine (coeFn_bochnerPlancherelReal_of_integrable hφ_int).trans (.of_forall fun ξ ↦ ?_)
  rw [bochnerFourier_def, bochnerFourier_def]; congr 1
  exact integral_congr_ae ((φ.coeFn_toLp 2 volume).mono fun x hx ↦ by dsimp only; rw [hx])

/-- Bochner–Fourier multiplier identity
$\widehat{\Delta \varphi}(\xi) = -\|\xi\|^2 \widehat{\varphi}(\xi)$ for real Schwartz test
functions. -/
theorem bochnerFourier_ofReal_laplacian {n : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    bochnerFourier (fun x ↦ ((Δ φ) x : ℂ)) ξ =
      (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * bochnerFourier (fun x ↦ (φ x : ℂ)) ξ := by
  let φℂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := φ.postcompCLM Complex.ofRealCLM
  let Δφℂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := Δ φℂ
  have h1 : (fun x ↦ ((Δ φ) x : ℂ)) = ⇑Δφℂ := by
    ext x; change ((Δ φ) x : ℂ) = (Δ φℂ) x
    rw [TauCeti.laplacian_postcompCLM Complex.ofRealCLM φ, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply]
  have h2 : (fun x ↦ (φ x : ℂ)) = ⇑φℂ := by
    ext x; rw [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  rw [h1, h2, bochnerFourier_eq_smul_fourier, bochnerFourier_eq_smul_fourier,
    finrank_euclideanSpace_fin]
  change ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) • (𝓕 (Δ φℂ) ((2 * Real.pi)⁻¹ • ξ)) =
    (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
      (𝓕 φℂ ((2 * Real.pi)⁻¹ • ξ)))
  rw [SchwartzMap.fourier_laplacian_apply]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hnorm : -(2 * Real.pi) ^ 2 * ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 = -(‖ξ‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (by positivity : (0 : ℝ) < 2 * Real.pi)).le,
      mul_pow]; field_simp [h2pi]
  rw [hnorm, Complex.real_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring

/-- Biharmonic Bochner–Fourier multiplier identity
$\widehat{\Delta^2 \varphi}(\xi) = \|\xi\|^4 \widehat{\varphi}(\xi)$ for real Schwartz test
functions. -/
theorem bochnerFourier_ofReal_laplacian_laplacian {n : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    bochnerFourier (fun x ↦ ((Δ (Δ φ)) x : ℂ)) ξ =
      ((‖ξ‖ ^ 4 : ℝ) : ℂ) * bochnerFourier (fun x ↦ (φ x : ℂ)) ξ := by
  rw [bochnerFourier_ofReal_laplacian (Δ φ) ξ, bochnerFourier_ofReal_laplacian φ ξ]; push_cast; ring

end SchwartzParseval

section MildWaveExistence

private lemma continuous_waveKernel₀_freq {n : ℕ} (t : ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ waveKernel₀ t ξ) := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_waveKernel₀ : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      waveKernel₀ p.1 p.2).comp (continuous_const.prodMk continuous_id)

private lemma continuous_waveKernel₁_freq {n : ℕ} (t : ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ waveKernel₁ t ξ) := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_waveKernel₁ : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      waveKernel₁ p.1 p.2).comp (continuous_const.prodMk continuous_id)

private lemma continuous_waveKernel₀_time {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun t : ℝ ↦ waveKernel₀ t ξ) := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_waveKernel₀ : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      waveKernel₀ p.1 p.2).comp (continuous_id.prodMk continuous_const)

private lemma continuous_waveKernel₁_time {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun t : ℝ ↦ waveKernel₁ t ξ) := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_waveKernel₁ : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      waveKernel₁ p.1 p.2).comp (continuous_id.prodMk continuous_const)

private lemma norm_realCoeff_comb_le {c₀ c₁ M : ℝ} {a b : ℂ} (hc₀ : |c₀| ≤ M) (hc₁ : |c₁| ≤ M) :
    ‖(c₀ : ℂ) * a + (c₁ : ℂ) * b‖ ≤ M * (‖a‖ + ‖b‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right hc₀ (norm_nonneg a),
    mul_le_mul_of_nonneg_right hc₁ (norm_nonneg b)]

private lemma aestronglyMeasurable_realCoeff_comb {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {c₀ c₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) :
    AEStronglyMeasurable (fun ξ ↦ (c₀ ξ : ℂ) * (bochnerPlancherelReal n u₀) ξ +
      (c₁ ξ : ℂ) * (bochnerPlancherelReal n u₁) ξ) volume :=
  ((Complex.continuous_ofReal.comp hc₀).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable (bochnerPlancherelReal n u₀))).add
    ((Complex.continuous_ofReal.comp hc₁).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (bochnerPlancherelReal n u₁)))

private lemma memLp_realCoeff_comb {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {c₀ c₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hc₀ : Continuous c₀) (hc₁ : Continuous c₁)
    {M : ℝ} (hc₀_bd : ∀ ξ, |c₀ ξ| ≤ M) (hc₁_bd : ∀ ξ, |c₁ ξ| ≤ M) :
    MemLp (fun ξ ↦ (c₀ ξ : ℂ) * (bochnerPlancherelReal n u₀) ξ +
      (c₁ ξ : ℂ) * (bochnerPlancherelReal n u₁) ξ) 2 volume :=
  (((Lp.memLp (bochnerPlancherelReal n u₀)).norm.add
    (Lp.memLp (bochnerPlancherelReal n u₁)).norm).const_mul M).mono'
    (aestronglyMeasurable_realCoeff_comb u₀ u₁ hc₀ hc₁)
    (.of_forall fun ξ ↦ norm_realCoeff_comb_le (hc₀_bd ξ) (hc₁_bd ξ))

private lemma aestronglyMeasurable_waveFourierSol {n : ℕ} (t : ℝ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    AEStronglyMeasurable (waveFourierSol (⇑(bochnerPlancherelReal n u₀))
      (⇑(bochnerPlancherelReal n u₁)) t) volume := by
  rw [show waveFourierSol (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t =
      fun ξ ↦ ((waveKernel₀ t ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ : ℝ) : ℂ) *
          (bochnerPlancherelReal n u₀) ξ + (waveKernel₁ t ξ : ℂ) * (bochnerPlancherelReal n u₁) ξ
      from funext fun ξ ↦ waveFourierSol_eq_add _ _ t ξ]
  exact aestronglyMeasurable_realCoeff_comb u₀ u₁ ((continuous_waveKernel₀_freq t).add
    (((continuous_norm.pow 4).div_const 2).mul (continuous_waveKernel₁_freq t)))
    (continuous_waveKernel₁_freq t)

private lemma waveFourierSol_ae_bound {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖waveFourierSol (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ≤
      3 * (1 + t) * (‖(bochnerPlancherelReal n u₀) ξ‖ + ‖(bochnerPlancherelReal n u₁) ξ‖) := by
  rw [waveFourierSol_eq_add]
  exact norm_realCoeff_comb_le ((abs_waveKernel₀_add_global ht ξ).trans (by linarith))
    ((le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (norm_nonneg ξ))).trans
      (one_add_norm_mul_abs_waveKernel₁_global ht ξ))

private def waveFourierSolDeriv {n : ℕ}
    (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((-(‖ξ‖ ^ 2) * waveKernel₁ t ξ : ℝ) : ℂ) * u₀hat ξ +
    ((waveKernel₀ t ξ - (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ : ℝ) : ℂ) * u₁hat ξ

private lemma aestronglyMeasurable_waveFourierSolDeriv {n : ℕ} (t : ℝ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    AEStronglyMeasurable (waveFourierSolDeriv (⇑(bochnerPlancherelReal n u₀))
      (⇑(bochnerPlancherelReal n u₁)) t) volume := by
  have hk0 := continuous_waveKernel₀_freq (n := n) t
  have hk1 := continuous_waveKernel₁_freq (n := n) t
  exact aestronglyMeasurable_realCoeff_comb u₀ u₁ ((continuous_norm.pow 2).neg.mul hk1)
    (hk0.sub (((continuous_norm.pow 4).div_const 2).mul hk1))

private lemma waveFourierSolDeriv_ae_bound {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖waveFourierSolDeriv (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t ξ‖ ≤
      2 * (1 + t) * (‖(bochnerPlancherelReal n u₀) ξ‖ + ‖(bochnerPlancherelReal n u₁) ξ‖) := by
  rw [waveFourierSolDeriv]
  exact norm_realCoeff_comb_le (by rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖ξ‖)]
                                   exact norm_sq_mul_abs_waveKernel₁_global ht ξ)
    (abs_waveKernel₀_sub_global ht ξ)

private lemma memLp_waveFourierSolDeriv {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (waveFourierSolDeriv (⇑(bochnerPlancherelReal n u₀))
      (⇑(bochnerPlancherelReal n u₁)) t) 2 volume := by
  have hk0 := continuous_waveKernel₀_freq (n := n) t
  have hk1 := continuous_waveKernel₁_freq (n := n) t
  exact memLp_realCoeff_comb u₀ u₁ ((continuous_norm.pow 2).neg.mul hk1)
    (hk0.sub (((continuous_norm.pow 4).div_const 2).mul hk1))
    (fun ξ ↦ by rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖ξ‖)]
                exact norm_sq_mul_abs_waveKernel₁_global ht ξ)
    (fun ξ ↦ abs_waveKernel₀_sub_global ht ξ)

private def waveFourierDerivLp {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  if ht : 0 ≤ t then (memLp_waveFourierSolDeriv ht u₀ u₁).toLp _ else 0

private lemma coeFn_waveFourierDerivLp {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    (⇑(waveFourierDerivLp u₀ u₁ t) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      waveFourierSolDeriv (⇑(bochnerPlancherelReal n u₀)) (⇑(bochnerPlancherelReal n u₁)) t := by
  rw [waveFourierDerivLp]; split_ifs; exact (memLp_waveFourierSolDeriv ht u₀ u₁).coeFn_toLp

private def mildWaveSolDeriv {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Complex.reCLM.compLp
    ((Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm (waveFourierDerivLp u₀ u₁ t))

private lemma bochnerPlancherelReal_mildWaveSolDeriv {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t : ℝ} (ht : 0 ≤ t) :
    bochnerPlancherelReal n (mildWaveSolDeriv u₀ u₁ t) = waveFourierDerivLp u₀ u₁ t := by
  rw [mildWaveSolDeriv]
  refine bochnerPlancherelReal_reCLM_bochnerPlancherelEquiv_symm
    (bochnerPlancherelReal_even_comb u₀ u₁
      (c₀ := fun ξ ↦ -(‖ξ‖ ^ 2) * waveKernel₁ t ξ)
      (c₁ := fun ξ ↦ waveKernel₀ t ξ - (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ)
      (fun ξ ↦ by simp [waveKernel₁_def])
      (fun ξ ↦ by simp [waveKernel₀_def, waveKernel₁_def]) ?_)
  filter_upwards [coeFn_waveFourierDerivLp u₀ u₁ ht] with ξ hξ; rw [hξ, waveFourierSolDeriv]

private lemma mildWaveSolDeriv_zero {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    mildWaveSolDeriv u₀ u₁ 0 = u₁ := by
  apply (bochnerPlancherelReal n).injective
  rw [bochnerPlancherelReal_mildWaveSolDeriv u₀ u₁ le_rfl]
  ext1; exact (coeFn_waveFourierDerivLp u₀ u₁ le_rfl).trans
    (.of_forall fun ξ ↦ by simp [waveFourierSolDeriv])

private lemma norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2]

private lemma norm_sq_Lp_complex_eq_integral {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) : ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (.of_forall fun ξ ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (f ξ)).symm)

private lemma continuous_waveFourierSol_time {n : ℕ}
    (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun s : ℝ ↦ waveFourierSol u₀hat u₁hat s ξ) := by
  simp_rw [waveFourierSol_eq_add]
  exact ((Complex.continuous_ofReal.comp ((continuous_waveKernel₀_time ξ).add
    (continuous_const.mul (continuous_waveKernel₁_time ξ)))).mul continuous_const).add
    ((Complex.continuous_ofReal.comp (continuous_waveKernel₁_time ξ)).mul continuous_const)

private lemma continuous_waveFourierSolDeriv_time {n : ℕ}
    (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun s : ℝ ↦ waveFourierSolDeriv u₀hat u₁hat s ξ) := by
  simp_rw [waveFourierSolDeriv]
  exact ((Complex.continuous_ofReal.comp (continuous_const.mul
    (continuous_waveKernel₁_time ξ))).mul continuous_const).add ((Complex.continuous_ofReal.comp
      ((continuous_waveKernel₀_time ξ).sub (continuous_const.mul
        (continuous_waveKernel₁_time ξ)))).mul continuous_const)

private lemma norm_sq_integral_eq_zero_tendsto {n : ℕ} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → ℝ} {F : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {bound : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_sq : ∀ᶠ s in l, f s ^ 2 = ∫ ξ, F s ξ) (hf_nn : ∀ s, 0 ≤ f s)
    (hF_meas : ∀ᶠ s in l, AEStronglyMeasurable (F s) volume)
    (hF_bound : ∀ᶠ s in l, ∀ᵐ ξ, ‖F s ξ‖ ≤ bound ξ) (hbound_int : Integrable bound volume)
    (hF_lim : ∀ᵐ ξ, Tendsto (fun s ↦ F s ξ) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have h_int := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int
    hF_lim
  rw [integral_zero] at h_int
  exact (by simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp (h_int.congr' (hf_sq.mono fun s hs ↦ hs.symm)) :
      Tendsto (fun s ↦ Real.sqrt (f s ^ 2)) l (𝓝 0)).congr fun s ↦ Real.sqrt_sq (hf_nn s)

private lemma event_Ico_mem_nhdsWithin_Ici (t₀ : ℝ) :
    ∀ᶠ s in 𝓝[Set.Ici (0 : ℝ)] t₀, 0 ≤ s ∧ s ≤ t₀ + 1 :=
  Filter.Eventually.and self_mem_nhdsWithin
    (Filter.Eventually.mono (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith)))
      fun _ hs ↦ hs.le)

private lemma memSobolevPaper_one_mildWaveSol {n : ℕ}
    {u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu₀ : MemSobolevPaper n 1 u₀) {t : ℝ} (ht : 0 ≤ t) :
    MemSobolevPaper n 1 (mildWaveSol u₀ u₁ t) := by
  simpa only [zero_add] using memSobolevPaper_mildWaveSol le_rfl
    (by simpa only [zero_add] using hu₀ : MemSobolevPaper n (0 + 1) u₀)
    ((memSobolevPaper_zero_iff n u₁).2 trivial) ht

private def mildWaveSolSobolev {n : ℕ}
    {u₀ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu₀ : MemSobolevPaper n 1 u₀) (u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (t : ℝ) : RealSobolevSpace n 1 :=
  if ht : 0 ≤ t then ⟨mildWaveSol u₀ u₁ t, memSobolevPaper_one_mildWaveSol hu₀ ht⟩ else 0

private lemma mildWaveSolSobolev_toLp {n : ℕ}
    {u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu₀ : MemSobolevPaper n 1 u₀) {t : ℝ} (ht : 0 ≤ t) :
    (mildWaveSolSobolev hu₀ u₁ t).toLp = mildWaveSol u₀ u₁ t := by
  dsimp only [mildWaveSolSobolev]; split_ifs; rfl

private lemma integrable_bochner_sum_sq {n : ℕ} (C : ℝ)
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun ξ ↦ C * (‖(bochnerPlancherelReal n u₀) ξ‖ ^ 2 +
      ‖(bochnerPlancherelReal n u₁) ξ‖ ^ 2)) volume :=
  (((Lp.memLp (bochnerPlancherelReal n u₀)).integrable_norm_pow two_ne_zero).add
    ((Lp.memLp (bochnerPlancherelReal n u₁)).integrable_norm_pow two_ne_zero)).const_mul C

private lemma sq_four_mul_add_le {a b c : ℝ} :
    (4 * a * (b + c)) ^ 2 ≤ 32 * a ^ 2 * (b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (b - c), sq_nonneg a]

private lemma continuousOn_mildWaveSolSobolev {n : ℕ}
    {u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu₀ : MemSobolevPaper n 1 u₀) : ContinuousOn (mildWaveSolSobolev hu₀ u₁) (Set.Ici 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let u₀hat := ⇑(bochnerPlancherelReal n u₀); let u₁hat := ⇑(bochnerPlancherelReal n u₁)
  intro t₀ ht₀; rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  let B : ℝ := t₀ + 1; have ht₀B : t₀ ≤ B := by linarith
  let F : ℝ → E → ℝ := fun s ξ ↦
    (1 + ‖ξ‖ ^ 2) * ‖waveFourierSol u₀hat u₁hat s ξ - waveFourierSol u₀hat u₁hat t₀ ξ‖ ^ 2
  let bound : E → ℝ := fun ξ ↦ 8 * ((2 * (1 + B)) ^ 2 * ((1 + ‖ξ‖ ^ 2) * ‖u₀hat ξ‖ ^ 2) +
    9 * (1 + B) ^ 2 * (2 * ‖u₁hat ξ‖ ^ 2))
  refine norm_sq_integral_eq_zero_tendsto (F := F) (bound := bound) ?_ (fun _ ↦ dist_nonneg)
    ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    rw [dist_eq_norm, RealSobolevSpace.norm_def, RealSobolevSpace.toLp_sub, sobolevNorm_def,
      Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)),
      mildWaveSolSobolev_toLp hu₀ hs, mildWaveSolSobolev_toLp hu₀ ht₀]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (bochnerPlancherelReal n (mildWaveSol u₀ u₁ s))
        (bochnerPlancherelReal n (mildWaveSol u₀ u₁ t₀)),
      bochnerPlancherelReal_mildWaveSol_ae u₀ u₁ hs,
      bochnerPlancherelReal_mildWaveSol_ae u₀ u₁ ht₀] with ξ hsub h1 h2
    rw [map_sub, hsub, Pi.sub_apply, h1, h2]; dsimp only [F]
    rw [show (2 : ℝ) * 1 = 2 by norm_num, Real.rpow_two]
  · exact .of_forall fun s ↦ ((by fun_prop : Measurable fun ξ : E ↦
      (1 + ‖ξ‖ ^ 2 : ℝ)).aestronglyMeasurable).mul (((aestronglyMeasurable_waveFourierSol s u₀
        u₁).sub (aestronglyMeasurable_waveFourierSol t₀ u₀ u₁)).norm.pow 2)
  · filter_upwards [event_Ico_mem_nhdsWithin_Ici t₀] with s ⟨hs0, hsB⟩
    refine .of_forall fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    have hdiff := norm_sub_sq_le_two (waveFourierSol u₀hat u₁hat s ξ)
      (waveFourierSol u₀hat u₁hat t₀ ξ)
    have hsub_le (r : ℝ) (hr0 : 0 ≤ r) (hrB : r ≤ B) : (1 + ‖ξ‖ ^ 2) *
        ‖waveFourierSol u₀hat u₁hat r ξ‖ ^ 2 ≤ 2 * ((2 * (1 + B)) ^ 2 *
          ((1 + ‖ξ‖ ^ 2) * ‖u₀hat ξ‖ ^ 2) + 9 * (1 + B) ^ 2 * (2 * ‖u₁hat ξ‖ ^ 2)) := by
      have hr := waveFourierSol_sobolev_pointwise_le (l := 0) le_rfl hr0 u₀hat u₁hat ξ
      simp only [zero_add, mul_one, Real.rpow_two, mul_zero, Real.rpow_zero] at hr
      rw [show (1 + 1 : ℝ) = 2 by norm_num] at hr; refine hr.trans ?_
      have h1B : 1 + r ≤ 1 + B := by linarith
      have h0r : 0 ≤ 1 + r := by linarith
      gcongr
    have hsub1 := hsub_le s hs0 hsB; have hsub2 := hsub_le t₀ ht₀ ht₀B
    dsimp only [F, bound]; nlinarith [show (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 by positivity]
  · have hu₀_int : Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) * ‖u₀hat ξ‖ ^ 2) volume := by
      simpa [Real.rpow_two] using (memSobolevPaper_def n 1 u₀).1 hu₀
    have hu₁_int : Integrable (fun ξ : E ↦ 2 * ‖u₁hat ξ‖ ^ 2) volume :=
      ((Lp.memLp (bochnerPlancherelReal n u₁)).integrable_norm_pow two_ne_zero).const_mul 2
    exact ((hu₀_int.const_mul _).add (hu₁_int.const_mul _)).const_mul 8
  · refine .of_forall fun ξ ↦ ?_
    have hc : Continuous (fun s : ℝ ↦ F s ξ) := continuous_const.mul
      (((continuous_waveFourierSol_time u₀hat u₁hat ξ).sub continuous_const).norm.pow 2)
    have hca : Tendsto (fun s : ℝ ↦ F s ξ) (𝓝[Set.Ici 0] t₀) (𝓝 (F t₀ ξ)) :=
      hc.continuousAt.continuousWithinAt
    simpa [F] using hca

private lemma continuousOn_mildWaveSolDeriv {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ContinuousOn (mildWaveSolDeriv u₀ u₁) (Set.Ici 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let u₀hat := ⇑(bochnerPlancherelReal n u₀); let u₁hat := ⇑(bochnerPlancherelReal n u₁)
  intro t₀ ht₀; rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]; let B : ℝ := t₀ + 1
  let F : ℝ → E → ℝ := fun s ξ ↦
    ‖waveFourierSolDeriv u₀hat u₁hat s ξ - waveFourierSolDeriv u₀hat u₁hat t₀ ξ‖ ^ 2
  refine norm_sq_integral_eq_zero_tendsto (F := F)
    (bound := fun ξ ↦ 32 * (1 + B) ^ 2 * (‖u₀hat ξ‖ ^ 2 + ‖u₁hat ξ‖ ^ 2)) ?_
    (fun _ ↦ dist_nonneg) ?_ ?_ (integrable_bochner_sum_sq _ u₀ u₁) ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    rw [dist_eq_norm, ← norm_bochnerPlancherelReal n (mildWaveSolDeriv u₀ u₁ s -
      mildWaveSolDeriv u₀ u₁ t₀), map_sub, bochnerPlancherelReal_mildWaveSolDeriv u₀ u₁ hs,
      bochnerPlancherelReal_mildWaveSolDeriv u₀ u₁ ht₀, norm_sq_Lp_complex_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (waveFourierDerivLp u₀ u₁ s) (waveFourierDerivLp u₀ u₁ t₀),
      coeFn_waveFourierDerivLp u₀ u₁ hs, coeFn_waveFourierDerivLp u₀ u₁ ht₀] with ξ hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  · exact .of_forall fun s ↦ ((aestronglyMeasurable_waveFourierSolDeriv s u₀ u₁).sub
      (aestronglyMeasurable_waveFourierSolDeriv t₀ u₀ u₁)).norm.pow 2
  · filter_upwards [event_Ico_mem_nhdsWithin_Ici t₀] with s ⟨hs0, hsB⟩
    refine .of_forall fun ξ ↦ ?_; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := (waveFourierSolDeriv_ae_bound hs0 u₀ u₁ ξ).trans
      (by gcongr : 2 * (1 + s) * _ ≤ 2 * (1 + B) * _)
    have h2 := (waveFourierSolDeriv_ae_bound ht₀ u₀ u₁ ξ).trans
      (by gcongr; linarith : 2 * (1 + t₀) * _ ≤ 2 * (1 + B) * _)
    have hn : ‖waveFourierSolDeriv u₀hat u₁hat s ξ - waveFourierSolDeriv u₀hat u₁hat t₀ ξ‖ ≤
        4 * (1 + B) * (‖u₀hat ξ‖ + ‖u₁hat ξ‖) := (norm_sub_le _ _).trans (by linarith)
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans sq_four_mul_add_le
  · refine .of_forall fun ξ ↦ ?_
    have hc : Continuous (fun s : ℝ ↦ F s ξ) :=
      ((continuous_waveFourierSolDeriv_time u₀hat u₁hat ξ).sub continuous_const).norm.pow 2
    have hca : Tendsto (fun s : ℝ ↦ F s ξ) (𝓝[Set.Ici 0] t₀) (𝓝 (F t₀ ξ)) :=
      hc.continuousAt.continuousWithinAt
    simpa [F] using hca

private lemma waveFourierSol_sub_norm_le {n : ℕ} {B s t₀ : ℝ}
    (hs0 : 0 ≤ s) (hsB : s ≤ B) (ht₀ : 0 ≤ t₀) (ht₀B : t₀ ≤ B)
    (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖waveFourierSol u₀hat u₁hat s ξ - waveFourierSol u₀hat u₁hat t₀ ξ‖ ≤
      2 * (1 + B) * (‖u₀hat ξ‖ + ‖u₁hat ξ‖) * ‖s - t₀‖ := by
  let f₀ : ℝ → ℝ := fun r ↦ waveKernel₀ r ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ r ξ
  let f₁ : ℝ → ℝ := fun r ↦ waveKernel₁ r ξ
  have hf₀_le : ‖f₀ s - f₀ t₀‖ ≤ 2 * (1 + B) * ‖s - t₀‖ := by
    refine (convex_Icc 0 B).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ ↦ (hasDerivAt_waveKernel₀_add r ξ).hasDerivWithinAt) (fun r hr ↦ ?_)
      ⟨ht₀, ht₀B⟩ ⟨hs0, hsB⟩
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖ξ‖)]
    exact (norm_sq_mul_abs_waveKernel₁_global hr.1 ξ).trans (by gcongr; exact hr.2)
  have hf₁_le : ‖f₁ s - f₁ t₀‖ ≤ 2 * (1 + B) * ‖s - t₀‖ := by
    refine (convex_Icc 0 B).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ ↦ (hasDerivAt_waveKernel₁ r ξ).hasDerivWithinAt) (fun r hr ↦ ?_)
      ⟨ht₀, ht₀B⟩ ⟨hs0, hsB⟩
    rw [Real.norm_eq_abs]; exact (abs_waveKernel₀_sub_global hr.1 ξ).trans (by gcongr; exact hr.2)
  rw [waveFourierSol_eq_add, waveFourierSol_eq_add,
    show ((f₀ s : ℂ) * u₀hat ξ + (f₁ s : ℂ) * u₁hat ξ) -
      ((f₀ t₀ : ℂ) * u₀hat ξ + (f₁ t₀ : ℂ) * u₁hat ξ) =
      ((f₀ s - f₀ t₀ : ℝ) : ℂ) * u₀hat ξ + ((f₁ s - f₁ t₀ : ℝ) : ℂ) * u₁hat ξ by push_cast; ring]
  refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
  nlinarith [norm_nonneg (u₀hat ξ), norm_nonneg (u₁hat ξ)]

private lemma hasDerivWithinAt_mildWaveSol {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (mildWaveSol u₀ u₁) (mildWaveSolDeriv u₀ u₁ t₀) (Set.Ici 0) t₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  let u₀hat := ⇑(bochnerPlancherelReal n u₀); let u₁hat := ⇑(bochnerPlancherelReal n u₁)
  rw [hasDerivWithinAt_iff_tendsto]; let B : ℝ := t₀ + 1
  let F : ℝ → E → ℝ := fun s ξ ↦ (‖s - t₀‖⁻¹ * ‖waveFourierSol u₀hat u₁hat s ξ -
    waveFourierSol u₀hat u₁hat t₀ ξ - ((s - t₀ : ℝ) : ℂ) *
      waveFourierSolDeriv u₀hat u₁hat t₀ ξ‖) ^ 2
  refine norm_sq_integral_eq_zero_tendsto (f := fun s ↦ ‖s - t₀‖⁻¹ *
    ‖mildWaveSol u₀ u₁ s - mildWaveSol u₀ u₁ t₀ - (s - t₀) • mildWaveSolDeriv u₀ u₁ t₀‖)
    (F := F) (bound := fun ξ ↦ 32 * (1 + B) ^ 2 * (‖u₀hat ξ‖ ^ 2 + ‖u₁hat ξ‖ ^ 2)) ?_
    (fun s ↦ mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _)) ?_ ?_
    (integrable_bochner_sum_sq _ u₀ u₁) ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    have hnorm : ‖mildWaveSol u₀ u₁ s - mildWaveSol u₀ u₁ t₀ -
          (s - t₀) • mildWaveSolDeriv u₀ u₁ t₀‖ = ‖waveFourierLp u₀ u₁ s - waveFourierLp u₀ u₁ t₀ -
          (s - t₀) • waveFourierDerivLp u₀ u₁ t₀‖ := by
      rw [← norm_bochnerPlancherelReal n, map_sub, map_sub, map_smul,
        bochnerPlancherelReal_mildWaveSol u₀ u₁ hs, bochnerPlancherelReal_mildWaveSol u₀ u₁ ht₀,
        bochnerPlancherelReal_mildWaveSolDeriv u₀ u₁ ht₀]
    rw [hnorm, mul_pow, norm_sq_Lp_complex_eq_integral, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (waveFourierLp u₀ u₁ s - waveFourierLp u₀ u₁ t₀)
        ((s - t₀) • waveFourierDerivLp u₀ u₁ t₀),
      Lp.coeFn_sub (waveFourierLp u₀ u₁ s) (waveFourierLp u₀ u₁ t₀),
      Lp.coeFn_smul (s - t₀) (waveFourierDerivLp u₀ u₁ t₀), coeFn_waveFourierLp u₀ u₁ hs,
      coeFn_waveFourierLp u₀ u₁ ht₀, coeFn_waveFourierDerivLp u₀ u₁ ht₀] with ξ ha hb hc hd he hf
    rw [ha, Pi.sub_apply, hb, Pi.sub_apply, hc, Pi.smul_apply, hd, he, hf, Complex.real_smul,
      ← mul_pow]
  · exact .of_forall fun s ↦ (aestronglyMeasurable_const.mul
      (((aestronglyMeasurable_waveFourierSol s u₀ u₁).sub
        (aestronglyMeasurable_waveFourierSol t₀ u₀ u₁)).sub (aestronglyMeasurable_const.mul
          (aestronglyMeasurable_waveFourierSolDeriv t₀ u₀ u₁))).norm).pow 2
  · filter_upwards [event_Ico_mem_nhdsWithin_Ici t₀] with s ⟨hs0, hsB⟩
    refine .of_forall fun ξ ↦ ?_; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hdiff := waveFourierSol_sub_norm_le hs0 hsB ht₀ (by linarith) u₀hat u₁hat ξ
    have hder := (waveFourierSolDeriv_ae_bound ht₀ u₀ u₁ ξ).trans
      (by gcongr; linarith : 2 * (1 + t₀) * _ ≤ 2 * (1 + B) * _)
    have hpt : ‖s - t₀‖⁻¹ * ‖waveFourierSol u₀hat u₁hat s ξ - waveFourierSol u₀hat u₁hat t₀ ξ -
          ((s - t₀ : ℝ) : ℂ) * waveFourierSolDeriv u₀hat u₁hat t₀ ξ‖ ≤
        4 * (1 + B) * (‖u₀hat ξ‖ + ‖u₁hat ξ‖) := by
      by_cases hst : s = t₀
      · subst hst; simp only [sub_self, norm_zero, inv_zero, zero_mul]; positivity
      · have hpos : 0 < ‖s - t₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hst)
        have htri : ‖waveFourierSol u₀hat u₁hat s ξ - waveFourierSol u₀hat u₁hat t₀ ξ -
              ((s - t₀ : ℝ) : ℂ) * waveFourierSolDeriv u₀hat u₁hat t₀ ξ‖ ≤
            4 * (1 + B) * (‖u₀hat ξ‖ + ‖u₁hat ξ‖) * ‖s - t₀‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_real]
          linarith [mul_le_mul_of_nonneg_left hder (norm_nonneg (s - t₀))]
        calc _ ≤ ‖s - t₀‖⁻¹ * (4 * (1 + B) * (‖u₀hat ξ‖ + ‖u₁hat ξ‖) * ‖s - t₀‖) := by gcongr
          _ = _ := by rw [mul_comm _ ‖s - t₀‖, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    exact (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _)) hpt 2).trans
      sq_four_mul_add_le
  · refine .of_forall fun ξ ↦ ?_
    have hd : HasDerivWithinAt (fun r ↦ waveFourierSol u₀hat u₁hat r ξ)
        (waveFourierSolDeriv u₀hat u₁hat t₀ ξ) (Set.Ici 0) t₀ :=
      (hasDerivAt_waveFourierSol u₀hat u₁hat t₀ ξ).hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto] at hd
    have hd' : Tendsto (fun s : ℝ ↦ ‖s - t₀‖⁻¹ * ‖waveFourierSol u₀hat u₁hat s ξ -
        waveFourierSol u₀hat u₁hat t₀ ξ - ((s - t₀ : ℝ) : ℂ) *
          waveFourierSolDeriv u₀hat u₁hat t₀ ξ‖) (𝓝[Set.Ici 0] t₀) (𝓝 0) := by
      simpa only [Complex.real_smul] using hd
    simpa [F] using hd'.pow 2

private lemma integrable_mildWaveSol_weak_pde_prod {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (t : ℝ) :
    Integrable (Function.uncurry fun s ξ ↦
      starRingEnd ℂ (bochnerFourier (fun x ↦ (φ x : ℂ)) ξ) *
        (-(((‖ξ‖ ^ 2 : ℝ) : ℂ) * waveFourierSol (⇑(bochnerPlancherelReal n u₀))
              (⇑(bochnerPlancherelReal n u₁)) s ξ) -
          ((‖ξ‖ ^ 4 : ℝ) : ℂ) * waveFourierSolDeriv (⇑(bochnerPlancherelReal n u₀))
              (⇑(bochnerPlancherelReal n u₁)) s ξ))
      (((volume : Measure ℝ).restrict (Set.Ioc 0 t)).prod (volume : Measure _)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let u₀hat := ⇑(bochnerPlancherelReal n u₀); let u₁hat := ⇑(bochnerPlancherelReal n u₁)
  let φhat := bochnerFourier (fun x ↦ (φ x : ℂ))
  have hΔφ₂ : MemLp (fun ξ : E ↦ (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * φhat ξ) 2 volume :=
    (Lp.memLp (bochnerPlancherelReal n ((Δ φ).toLp 2 volume))).ae_eq
      ((coeFn_bochnerPlancherelReal_schwartz (Δ φ)).mono fun ξ hξ ↦ by
        rw [hξ, bochnerFourier_ofReal_laplacian])
  have hΔΔφ₂ : MemLp (fun ξ : E ↦ ((‖ξ‖ ^ 4 : ℝ) : ℂ) * φhat ξ) 2 volume :=
    (Lp.memLp (bochnerPlancherelReal n ((Δ (Δ φ)).toLp 2 volume))).ae_eq
      ((coeFn_bochnerPlancherelReal_schwartz (Δ (Δ φ))).mono fun ξ hξ ↦ by
        rw [hξ, bochnerFourier_ofReal_laplacian_laplacian])
  have hH_int : Integrable (fun ξ : E ↦
      (3 * (1 + t) * ‖(-(‖ξ‖ ^ 2 : ℝ) : ℂ) * φhat ξ‖ +
        2 * (1 + t) * ‖((‖ξ‖ ^ 4 : ℝ) : ℂ) * φhat ξ‖) * (‖u₀hat ξ‖ + ‖u₁hat ξ‖)) volume := by
    let g₁ : E → ℝ := fun ξ ↦ 3 * (1 + t) * ‖(-(‖ξ‖ ^ 2 : ℝ) : ℂ) * φhat ξ‖ +
      2 * (1 + t) * ‖((‖ξ‖ ^ 4 : ℝ) : ℂ) * φhat ξ‖
    have hg₁ : MemLp g₁ 2 volume := (hΔφ₂.norm.const_mul _).add (hΔΔφ₂.norm.const_mul _)
    have hg₂ : MemLp (fun ξ : E ↦ ‖u₀hat ξ‖ + ‖u₁hat ξ‖) 2 volume :=
      (Lp.memLp (bochnerPlancherelReal n u₀)).norm.add (Lp.memLp (bochnerPlancherelReal n u₁)).norm
    refine (L2.integrable_inner (𝕜 := ℝ) (hg₁.toLp g₁) (hg₂.toLp _)).congr ?_
    filter_upwards [hg₁.coeFn_toLp, hg₂.coeFn_toLp] with ξ h1 h2
    rw [Real.inner_apply, h1, h2, mul_comm]
  have hφ_sm : StronglyMeasurable φhat := by
    let φℂ : 𝓢(E, ℂ) := φ.postcompCLM Complex.ofRealCLM
    rw [show φhat = fun ξ ↦ ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
        ((𝓕 φℂ) ((2 * Real.pi)⁻¹ • ξ)) by
      ext ξ; dsimp only [φhat]
      rw [bochnerFourier_eq_smul_fourier, finrank_euclideanSpace_fin]; rfl]
    exact (((𝓕 φℂ).continuous.comp (continuous_const_smul (2 * Real.pi)⁻¹)).const_smul
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ)).stronglyMeasurable
  have hu₀_sm : StronglyMeasurable (fun p : ℝ × E ↦ u₀hat p.2) :=
    (Lp.stronglyMeasurable (bochnerPlancherelReal n u₀)).comp_measurable measurable_snd
  have hu₁_sm : StronglyMeasurable (fun p : ℝ × E ↦ u₁hat p.2) :=
    (Lp.stronglyMeasurable (bochnerPlancherelReal n u₁)).comp_measurable measurable_snd
  have hnorm : Continuous (fun p : ℝ × E ↦ ‖p.2‖) := continuous_norm.comp continuous_snd
  have hb_sm : StronglyMeasurable (fun p : ℝ × E ↦ waveFourierSol u₀hat u₁hat p.1 p.2) := by
    simp_rw [waveFourierSol_eq_add]
    exact (((Complex.continuous_ofReal.comp (continuous_waveKernel₀.add
      (((hnorm.pow 4).div_const 2).mul continuous_waveKernel₁))).stronglyMeasurable).mul
        hu₀_sm).add (((Complex.continuous_ofReal.comp
          continuous_waveKernel₁).stronglyMeasurable).mul hu₁_sm)
  have hc_sm : StronglyMeasurable (fun p : ℝ × E ↦ waveFourierSolDeriv u₀hat u₁hat p.1 p.2) := by
    simp_rw [waveFourierSolDeriv]
    exact (((Complex.continuous_ofReal.comp ((hnorm.pow 2).neg.mul
      continuous_waveKernel₁)).stronglyMeasurable).mul hu₀_sm).add
      (((Complex.continuous_ofReal.comp (continuous_waveKernel₀.sub
        (((hnorm.pow 4).div_const 2).mul continuous_waveKernel₁))).stronglyMeasurable).mul hu₁_sm)
  refine (hH_int.comp_snd (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 t))).mono'
    (((Complex.continuous_conj.comp_stronglyMeasurable (hφ_sm.comp_measurable measurable_snd)).mul
      ((((Complex.continuous_ofReal.comp (hnorm.pow 2)).stronglyMeasurable.mul hb_sm).neg).sub
        ((Complex.continuous_ofReal.comp (hnorm.pow 4)).stronglyMeasurable.mul
          hc_sm))).aestronglyMeasurable) ?_
  have hIoc_ae : ∀ᵐ p : ℝ × E ∂(((volume : Measure ℝ).restrict (Set.Ioc 0 t)).prod
      (volume : Measure E)), p.1 ∈ Set.Ioc 0 t :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).2
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with _ hs
          exact ae_of_all _ fun _ ↦ hs)
  filter_upwards [hIoc_ae] with p ⟨hp0, hpt⟩; dsimp only [Function.uncurry]
  have hb1 : ‖waveFourierSol u₀hat u₁hat p.1 p.2‖ ≤
      3 * (1 + t) * (‖u₀hat p.2‖ + ‖u₁hat p.2‖) :=
    (waveFourierSol_ae_bound hp0.le u₀ u₁ p.2).trans (by gcongr)
  have hb2 : ‖waveFourierSolDeriv u₀hat u₁hat p.1 p.2‖ ≤
      2 * (1 + t) * (‖u₀hat p.2‖ + ‖u₁hat p.2‖) :=
    (waveFourierSolDeriv_ae_bound hp0.le u₀ u₁ p.2).trans (by gcongr)
  calc ‖starRingEnd ℂ (φhat p.2) * (-(((‖p.2‖ ^ 2 : ℝ) : ℂ) *
          waveFourierSol u₀hat u₁hat p.1 p.2) -
        ((‖p.2‖ ^ 4 : ℝ) : ℂ) * waveFourierSolDeriv u₀hat u₁hat p.1 p.2)‖
      ≤ ‖φhat p.2‖ * (‖p.2‖ ^ 2 * ‖waveFourierSol u₀hat u₁hat p.1 p.2‖ +
          ‖p.2‖ ^ 4 * ‖waveFourierSolDeriv u₀hat u₁hat p.1 p.2‖) := by
        rw [norm_mul, RCLike.norm_conj]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    _ ≤ (3 * (1 + t) * ‖(-(‖p.2‖ ^ 2 : ℝ) : ℂ) * φhat p.2‖ +
          2 * (1 + t) * ‖((‖p.2‖ ^ 4 : ℝ) : ℂ) * φhat p.2‖) * (‖u₀hat p.2‖ + ‖u₁hat p.2‖) := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
        have hp2 : 0 ≤ ‖p.2‖ ^ 2 * ‖φhat p.2‖ := by positivity
        have hp4 : 0 ≤ ‖p.2‖ ^ 4 * ‖φhat p.2‖ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hb1 hp2, mul_le_mul_of_nonneg_left hb2 hp4]

private lemma continuousOn_integral_lp_mul_schwartz_ex {n : ℕ}
    {f : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : ContinuousOn f (Set.Ici 0)) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    ContinuousOn (fun s ↦ ∫ x, f s x * φ x) (Set.Ici 0) := by
  let φLp := φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have h_eq : (fun s ↦ ∫ x, f s x * φ x) = fun s ↦ ⟪f s, φLp⟫_ℝ := by
    ext s; rw [L2.inner_def]; refine integral_congr_ae ((φ.coeFn_toLp 2 volume).mono fun x hx ↦ ?_)
    dsimp only; rw [Real.inner_apply, hx, mul_comm]
  rw [h_eq]; exact hf.inner continuousOn_const

private lemma mildWaveSol_weak_pde {n : ℕ}
    (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, (mildWaveSolDeriv u₀ u₁ t x - u₁ x) * φ x) =
      ∫ s in (0 : ℝ)..t, ((∫ x, mildWaveSol u₀ u₁ s x * (Δ φ) x) -
          (∫ x, mildWaveSolDeriv u₀ u₁ s x * (Δ (Δ φ)) x)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let u₀hat := ⇑(bochnerPlancherelReal n u₀); let u₁hat := ⇑(bochnerPlancherelReal n u₁)
  let φhat : E → ℂ := bochnerFourier (fun x ↦ (φ x : ℂ))
  let G : ℝ → E → ℂ := fun s ξ ↦ starRingEnd ℂ (φhat ξ) *
    (-(((‖ξ‖ ^ 2 : ℝ) : ℂ) * waveFourierSol u₀hat u₁hat s ξ) -
      ((‖ξ‖ ^ 4 : ℝ) : ℂ) * waveFourierSolDeriv u₀hat u₁hat s ξ)
  have hL_eq : ((∫ x, (mildWaveSolDeriv u₀ u₁ t x - u₁ x) * φ x : ℝ) : ℂ) =
      ∫ ξ, starRingEnd ℂ (φhat ξ) * (waveFourierSolDeriv u₀hat u₁hat t ξ - u₁hat ξ) := by
    have h1 : (∫ x, (mildWaveSolDeriv u₀ u₁ t x - u₁ x) * φ x) =
        ∫ x, (mildWaveSolDeriv u₀ u₁ t - u₁) x * φ x := integral_congr_ae
      ((Lp.coeFn_sub (mildWaveSolDeriv u₀ u₁ t) u₁).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.sub_apply])
    rw [h1, integral_mul_schwartz_eq_inner_bochnerPlancherelReal, map_sub, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bochnerPlancherelReal_schwartz φ,
      Lp.coeFn_sub (bochnerPlancherelReal n (mildWaveSolDeriv u₀ u₁ t))
        (bochnerPlancherelReal n u₁),
      bochnerPlancherelReal_mildWaveSolDeriv u₀ u₁ ht ▸ coeFn_waveFourierDerivLp u₀ u₁ ht]
      with ξ hφ hsub hu'; rw [RCLike.inner_apply', hφ, hsub, Pi.sub_apply, hu']
  have hR_pt (s : ℝ) (hs : 0 ≤ s) : ((∫ x, mildWaveSol u₀ u₁ s x * (Δ φ) x) -
      (∫ x, mildWaveSolDeriv u₀ u₁ s x * (Δ (Δ φ)) x) : ℂ) = ∫ ξ, G s ξ := by
    rw [integral_mul_schwartz_eq_inner_bochnerPlancherelReal (mildWaveSol u₀ u₁ s) (Δ φ),
      integral_mul_schwartz_eq_inner_bochnerPlancherelReal (mildWaveSolDeriv u₀ u₁ s) (Δ (Δ φ)),
      L2.inner_def, L2.inner_def,
      ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bochnerPlancherelReal_schwartz (Δ φ),
      coeFn_bochnerPlancherelReal_schwartz (Δ (Δ φ)), bochnerPlancherelReal_mildWaveSol_ae u₀ u₁ hs,
      bochnerPlancherelReal_mildWaveSolDeriv u₀ u₁ hs ▸ coeFn_waveFourierDerivLp u₀ u₁ hs]
      with ξ hΔ hΔΔ hu hu'
    rw [RCLike.inner_apply', RCLike.inner_apply', hΔ, hΔΔ, hu, hu',
      bochnerFourier_ofReal_laplacian, bochnerFourier_ofReal_laplacian_laplacian,
      map_mul, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal]; dsimp only [G]; ring
  have hcont_int : ContinuousOn (fun s ↦ (∫ x, mildWaveSol u₀ u₁ s x * (Δ φ) x) -
      (∫ x, mildWaveSolDeriv u₀ u₁ s x * (Δ (Δ φ)) x)) (Set.Ici 0) :=
    (continuousOn_integral_lp_mul_schwartz_ex
      (fun s hs ↦ (hasDerivWithinAt_mildWaveSol u₀ u₁ hs).continuousWithinAt) (Δ φ)).sub
      (continuousOn_integral_lp_mul_schwartz_ex (continuousOn_mildWaveSolDeriv u₀ u₁) (Δ (Δ φ)))
  have hR_eq : ((∫ s in (0 : ℝ)..t, ((∫ x, mildWaveSol u₀ u₁ s x * (Δ φ) x) -
        (∫ x, mildWaveSolDeriv u₀ u₁ s x * (Δ (Δ φ)) x)) : ℝ) : ℂ) =
      ∫ ξ, starRingEnd ℂ (φhat ξ) * (waveFourierSolDeriv u₀hat u₁hat t ξ - u₁hat ξ) := by
    change Complex.ofRealCLM (∫ s in (0 : ℝ)..t, ((∫ x, mildWaveSol u₀ u₁ s x * (Δ φ) x) -
      (∫ x, mildWaveSolDeriv u₀ u₁ s x * (Δ (Δ φ)) x))) = _
    rw [← Complex.ofRealCLM.intervalIntegral_comp_comm
      ((hcont_int.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)]
    have heq_Icc : ∀ s ∈ Set.uIcc 0 t,
        Complex.ofRealCLM ((∫ x, mildWaveSol u₀ u₁ s x * (Δ φ) x) -
          (∫ x, mildWaveSolDeriv u₀ u₁ s x * (Δ (Δ φ)) x)) = ∫ ξ, G s ξ := fun s hs ↦ by
      rw [Set.uIcc_of_le ht] at hs; simpa [Complex.ofRealCLM_apply] using hR_pt s hs.1
    rw [intervalIntegral.integral_congr heq_Icc, intervalIntegral.integral_of_le ht,
      integral_integral_swap (integrable_mildWaveSol_weak_pde_prod u₀ u₁ φ t)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
    rw [← intervalIntegral.integral_of_le ht]
    have hder : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun r ↦
        starRingEnd ℂ (φhat ξ) * waveFourierSolDeriv u₀hat u₁hat r ξ) (G s ξ) s := fun s _ ↦
      (hasDerivAt_waveFourierSol_deriv u₀hat u₁hat s ξ).const_mul (starRingEnd ℂ (φhat ξ))
    have hint : IntervalIntegrable (fun s ↦ G s ξ) volume 0 t :=
      (continuous_const.mul (((continuous_const.mul
        (continuous_waveFourierSol_time u₀hat u₁hat ξ)).neg).sub (continuous_const.mul
          (continuous_waveFourierSolDeriv_time u₀hat u₁hat ξ)))).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint, ← mul_sub]
    simp [waveFourierSolDeriv]
  exact Complex.ofReal_inj.1 (hL_eq.trans hR_eq.symm)

/-- Existence of a genuine mild solution via `mildWaveSol`: whenever $u_0 \in H^1(\mathbb{R}^n)$
and $u_1 \in L^2(\mathbb{R}^n)$, `mildWaveSol u₀ u₁` is a genuine mild solution in
$C([0,\infty); H^1(\mathbb{R}^n)) \cap C^1([0,\infty); L^2(\mathbb{R}^n))$. -/
theorem isDampedWaveSolution_mildWaveSol {n : ℕ}
    {u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))} (hu₀ : MemSobolevPaper n 1 u₀) :
    IsDampedWaveSolution n u₀ u₁ (mildWaveSol u₀ u₁) :=
  (isDampedWaveSolution_def n u₀ u₁ (mildWaveSol u₀ u₁)).2
    ⟨⟨mildWaveSolSobolev hu₀ u₁, continuousOn_mildWaveSolSobolev hu₀,
        fun _ ht ↦ mildWaveSolSobolev_toLp hu₀ ht⟩,
      ⟨mildWaveSolDeriv u₀ u₁, continuousOn_mildWaveSolDeriv u₀ u₁,
        fun _ ht ↦ hasDerivWithinAt_mildWaveSol u₀ u₁ ht, mildWaveSol_zero u₀ u₁,
        mildWaveSolDeriv_zero u₀ u₁, fun φ _ ht ↦ mildWaveSol_weak_pde u₀ u₁ φ ht⟩⟩

end MildWaveExistence

end Papers.arxiv_1907_09299
