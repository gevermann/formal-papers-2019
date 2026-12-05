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

public import Papers.arxiv_1907_09299.MildSolutionUniqueness

import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Coordinate-Weighted Gaussians, Exact Moments, and Positive-Moment Witnesses

Multidimensional Gaussian and odd coordinate-weighted Gaussian carriers on $\mathbb{R}^n$,
their weighted-$L^1$, Bochner–Fourier, Plancherel, and Sobolev properties, exact zeroth-, first-,
and second-order spatial moments, and joint positive-moment non-vacuity witnesses for genuine
mild solutions of the structurally damped wave equation under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_09299.integral_gaussianLp`,
  `Papers.arxiv_1907_09299.integral_coord_mul_gaussianLp_eq_zero`,
  `Papers.arxiv_1907_09299.integral_sq_coord_mul_gaussianLp`: exact zeroth, first, and second
  spatial moments of `gaussianLp`.
* `Papers.arxiv_1907_09299.coordGaussianLp`,
  `Papers.arxiv_1907_09299.coeFn_coordGaussianLp`,
  `Papers.arxiv_1907_09299.memL1Weighted_coordGaussianLp`,
  `Papers.arxiv_1907_09299.bochnerFourier_coordGaussian`,
  `Papers.arxiv_1907_09299.coeFn_bochnerPlancherelReal_coordGaussianLp`,
  `Papers.arxiv_1907_09299.memSobolevPaper_coordGaussianLp`,
  `Papers.arxiv_1907_09299.integral_coordGaussianLp_eq_zero`,
  `Papers.arxiv_1907_09299.integral_coord_mul_coordGaussianLp`: odd coordinate-weighted
  Gaussian $x_i e^{-\|x\|^2/2}$ in $L^2(\mathbb{R}^n)$, Fourier transform, Sobolev regularity,
  and exact spatial moments.
* `Papers.arxiv_1907_09299.exists_isDampedWaveSolution_pos_moments`: joint non-vacuity witness
  with strictly non-vanishing zeroth-, first-, and second-order moments in every dimension
  $n \ge 1$.

## Source correspondence

* `main.tex` (`arXiv:1907.09299v1`):
  * Positive-moment non-vacuity for Theorems 4.3, 4.4, 4.5, 6.1, 6.2, and 6.3:
    `exists_isDampedWaveSolution_pos_moments`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace LineDeriv Pointwise Real SchwartzMap

namespace Papers.arxiv_1907_09299

section MomentWitnesses

private def coordReflect (n : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrRight 2 (𝕜 := ℝ) fun k ↦
    if k = i then
      { toFun x := -x, invFun x := -x, left_inv := neg_neg, right_inv := neg_neg,
        map_add' := neg_add, map_smul' c x := by simp, norm_map' := norm_neg }
    else LinearIsometryEquiv.refl ℝ ℝ

private lemma coordReflect_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    coordReflect n i x k = if k = i then -x i else x k := by
  dsimp only [coordReflect]
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  change (if k = i then _ else LinearIsometryEquiv.refl ℝ ℝ) (x k) = _
  split_ifs with h <;> [subst h; skip] <;> rfl

private lemma integral_eq_zero_of_coordReflect {n : ℕ} (i : Fin n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hodd : ∀ x, F (coordReflect n i x) = -F x) :
    ∫ x : EuclideanSpace ℝ (Fin n), F x = 0 := by
  let T := coordReflect n i
  have hcomp := T.measurePreserving.integral_comp T.toMeasurableEquiv.measurableEmbedding F
  rw [show (fun x ↦ F (T x)) = fun x ↦ -F x from funext hodd, integral_neg] at hcomp
  linarith

private lemma integral_gaussian_fun (n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-(‖x‖ ^ 2) / 2) =
      (2 * Real.pi) ^ ((n : ℝ) / 2) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(‖x‖ ^ 2) / 2)) =
      TauCeti.PDE.wholeSpaceGaussian (d := n) 1 (1 / 2) from
      funext fun x ↦ by rw [TauCeti.PDE.wholeSpaceGaussian_apply]; ring_nf,
    TauCeti.PDE.integral_wholeSpaceGaussian 1 (by norm_num), one_mul]
  congr 1
  ring

/-- Explicit total integral of the multidimensional Gaussian carrier `gaussianLp`:
$\int_{\mathbb{R}^n} e^{-\|x\|^2/2}\,dx = (2\pi)^{n/2}$. -/
theorem integral_gaussianLp (n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n), (gaussianLp n) x = (2 * Real.pi) ^ ((n : ℝ) / 2) :=
  (integral_congr_ae (coeFn_gaussianLp n)).trans (integral_gaussian_fun n)

private lemma integral_coord_mul_gaussian_eq_zero (n : ℕ) (j : Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n), x j * Real.exp (-(‖x‖ ^ 2) / 2) = 0 := by
  refine integral_eq_zero_of_coordReflect j fun x ↦ ?_
  rw [(coordReflect n j).norm_map x, coordReflect_apply j x j]
  simp

/-- Vanishing first spatial moments of the multidimensional Gaussian `gaussianLp`:
$\int_{\mathbb{R}^n} x_j e^{-\|x\|^2/2}\,dx = 0$. -/
theorem integral_coord_mul_gaussianLp_eq_zero (n : ℕ) (j : Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n), x j * (gaussianLp n) x = 0 :=
  (integral_congr_ae ((coeFn_gaussianLp n).mono fun x hx ↦ by
    dsimp only; rw [hx])).trans (integral_coord_mul_gaussian_eq_zero n j)

private lemma memL1Weighted_coordGaussian_fun (n : ℕ) (i : Fin n) (γ : ℝ) :
    MemL1Weighted n γ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * Real.exp (-(‖x‖ ^ 2) / 2)) := by
  rw [memL1Weighted_def]
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖x‖) ^ γ * (x i * Real.exp (-(‖x‖ ^ 2) / 2))) volume :=
    (((continuous_const.add continuous_norm).rpow_const fun x ↦
      Or.inl (by change (1 : ℝ) + ‖x‖ ≠ 0; positivity)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).mul
        (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2)))).aestronglyMeasurable
  refine (memL1Weighted_gaussian n (γ + 1)).integrable_norm_weight.mono' hmeas
    (.of_forall fun x ↦ ?_)
  have hpos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hxi : ‖x i‖ ≤ 1 + ‖x‖ := (PiLp.norm_apply_le x i).trans (by linarith [norm_nonneg x])
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le γ),
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.rpow_add_one hpos.ne' γ]
  calc (1 + ‖x‖) ^ γ * (‖x i‖ * Real.exp (-(‖x‖ ^ 2) / 2))
      ≤ (1 + ‖x‖) ^ γ * ((1 + ‖x‖) * Real.exp (-(‖x‖ ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hxi (Real.exp_nonneg _)) (Real.rpow_nonneg hpos.le γ)
    _ = (1 + ‖x‖) ^ γ * (1 + ‖x‖) * Real.exp (-(‖x‖ ^ 2) / 2) := by ring

private lemma memLp_two_coordGaussian (n : ℕ) (i : Fin n) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * Real.exp (-(‖x‖ ^ 2) / 2)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      x i * Real.exp (-(‖x‖ ^ 2) / 2)) volume :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).mul
      (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hw : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖x‖) ^ (2 : ℝ) * TauCeti.PDE.wholeSpaceGaussian (d := n) 1 1 x) volume :=
    (memL1Weighted_iff n 2 _).1 ((memL1Weighted_iff_memWeightedL1 n 2 _).2
      (TauCeti.PDE.memWeightedL1_wholeSpaceGaussian (d := n) 2 1 zero_lt_one))
  refine hw.mono' (hmeas.norm.pow 2) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.exp_nat_mul,
    TauCeti.PDE.wholeSpaceGaussian_apply, one_mul, Real.rpow_two,
    show (2 : ℕ) * (-(‖x‖ ^ 2) / 2) = -1 * ‖x‖ ^ 2 by push_cast; ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i).trans (by linarith [norm_nonneg x]))
    2) (Real.exp_nonneg _)

/-- Odd coordinate-weighted Gaussian $x \mapsto x_i e^{-\|x\|^2/2}$ bundled in
$L^2(\mathbb{R}^n)$. -/
def coordGaussianLp (n : ℕ) (i : Fin n) : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_two_coordGaussian n i).toLp (fun x ↦ x i * Real.exp (-(‖x‖ ^ 2) / 2))

/-- Almost-everywhere pointwise evaluation of `coordGaussianLp`. -/
theorem coeFn_coordGaussianLp (n : ℕ) (i : Fin n) :
    (⇑(coordGaussianLp n i) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun x ↦ x i * Real.exp (-(‖x‖ ^ 2) / 2) :=
  (memLp_two_coordGaussian n i).coeFn_toLp

/-- Membership of `coordGaussianLp n i` in $L^{1,\gamma}(\mathbb{R}^n)$ for all
$\gamma \in \mathbb{R}$. -/
theorem memL1Weighted_coordGaussianLp (n : ℕ) (i : Fin n) (γ : ℝ) :
    MemL1Weighted n γ (⇑(coordGaussianLp n i)) :=
  (memL1Weighted_coordGaussian_fun n i γ).congr_ae (coeFn_coordGaussianLp n i).symm

private lemma lineDerivOp_gaussian_single (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (∂_{EuclideanSpace.single i (1 : ℝ)}
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (1 / 2 : ℂ)) (by norm_num))) x =
      -((x i * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) := by
  let G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (1 / 2 : ℂ)) (by norm_num)
  have hG_eq : (G : EuclideanSpace ℝ (Fin n) → ℂ) =
      ⇑Complex.ofRealCLM ∘ TauCeti.PDE.wholeSpaceGaussian (d := n) 1 (1 / 2) := by
    ext y
    rw [SchwartzMap.gaussian_apply, Function.comp_apply, Complex.ofRealCLM_apply,
      TauCeti.PDE.wholeSpaceGaussian_apply, one_mul, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hfd := Complex.ofRealCLM.hasFDerivAt.comp x
    (TauCeti.PDE.hasFDerivAt_wholeSpaceGaussian (d := n) 1 (1 / 2) x)
  rw [← hG_eq] at hfd
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfd.fderiv, ContinuousLinearMap.comp_apply,
    smul_apply, innerSL_apply_apply, Complex.ofRealCLM_apply,
    TauCeti.PDE.wholeSpaceGaussian_apply, EuclideanSpace.inner_single_right]
  simp only [conj_trivial]
  ring_nf
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_exp]

/-- Explicit Bochner–Fourier transform of the coordinate-weighted Gaussian
$x \mapsto x_i e^{-\|x\|^2/2}$ on $\mathbb{R}^n$:
$\mathcal{F}_{\mathrm{B}}(x_i e^{-\|x\|^2/2})(\xi) = -i \xi_i e^{-\|\xi\|^2/2}$. -/
theorem bochnerFourier_coordGaussian (n : ℕ) (i : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) :
    bochnerFourier (fun x : EuclideanSpace ℝ (Fin n) ↦
        ((x i * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ)) ξ =
      -Complex.I * (ξ i : ℂ) * Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2) := by
  let G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (1 / 2 : ℂ)) (by norm_num)
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((x i * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ)) =
      -((∂_{v} G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ) := by
    ext x
    rw [Pi.neg_apply, lineDerivOp_gaussian_single n i x, neg_neg]
  have hG_coe : (G : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x ↦ (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ) := by
    ext x
    rw [SchwartzMap.gaussian_apply, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hlin := SchwartzMap.fourier_lineDerivOp_apply G v ((2 * Real.pi)⁻¹ • ξ)
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, hG_coe] at hlin
  have hinner : ⟪(2 * Real.pi)⁻¹ • ξ, v⟫_ℝ = (2 * Real.pi)⁻¹ * ξ i := by
    rw [inner_smul_left, EuclideanSpace.inner_single_right]
    simp
  have hgauss := bochnerFourier_gaussian n ξ
  rw [bochnerFourier_eq_smul_fourier, finrank_euclideanSpace_fin, Complex.real_smul] at hgauss
  rw [bochnerFourier_eq_smul_fourier, finrank_euclideanSpace_fin, hfn, Real.fourier_neg,
    Pi.neg_apply, hlin, hinner, smul_neg, Complex.real_smul, smul_eq_mul,
    show ((2 * Real.pi * Complex.I) * (((2 * Real.pi)⁻¹ * ξ i : ℝ) : ℂ)) =
      Complex.I * (ξ i : ℂ) by push_cast; field_simp [Real.pi_ne_zero]]
  linear_combination -(Complex.I * (ξ i : ℂ)) * hgauss

/-- Almost-everywhere Plancherel–Fourier evaluation of `coordGaussianLp`:
$\widehat{x_i e^{-\|\cdot\|^2/2}}(\xi) = -i \xi_i e^{-\|\xi\|^2/2}$. -/
theorem coeFn_bochnerPlancherelReal_coordGaussianLp (n : ℕ) (i : Fin n) :
    (⇑(bochnerPlancherelReal n (coordGaussianLp n i)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ -Complex.I * (ξ i : ℂ) * Complex.exp (-((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2) := by
  have hg_int : Integrable (⇑(coordGaussianLp n i)) volume :=
    (memL1Weighted_coordGaussianLp n i 0).integrable le_rfl
  have hcongr : (fun x : EuclideanSpace ℝ (Fin n) ↦ ((coordGaussianLp n i) x : ℂ)) =ᵐ[volume]
      fun x ↦ ((x i * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) :=
    (coeFn_coordGaussianLp n i).mono fun x hx ↦ by dsimp only; rw [hx]
  exact (coeFn_bochnerPlancherelReal_of_integrable hg_int).trans (.of_forall fun ξ ↦ by
    rw [bochnerFourier_eq_smul_fourier, Real.fourier_congr_ae hcongr,
      ← bochnerFourier_eq_smul_fourier, bochnerFourier_coordGaussian])

/-- Sobolev membership of `coordGaussianLp n i` in `MemSobolevPaper n p` for every $p \ge 0$. -/
theorem memSobolevPaper_coordGaussianLp (n : ℕ) (i : Fin n) {p : ℝ} (hp : 0 ≤ p) :
    MemSobolevPaper n p (coordGaussianLp n i) := by
  have hintegrand :
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (1 + ‖ξ‖ ^ (2 * p)) * ‖(bochnerPlancherelReal n (coordGaussianLp n i)) ξ‖ ^ 2) =ᵐ[volume]
        fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (1 + ‖ξ‖ ^ (2 * p)) * (ξ i ^ 2 * Real.exp (-‖ξ‖ ^ 2)) := by
    refine (coeFn_bochnerPlancherelReal_coordGaussianLp n i).mono fun ξ hξ ↦ ?_
    dsimp only
    rw [hξ]
    congr 1
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, show -((‖ξ‖ ^ 2 : ℝ) : ℂ) / 2 = ((-‖ξ‖ ^ 2 / 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_exp_ofReal, mul_pow, sq_abs, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [memSobolevPaper_def, integrable_congr hintegrand]
  have hw_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖ξ‖) ^ (2 * p + 2) * TauCeti.PDE.wholeSpaceGaussian (d := n) 1 1 ξ) volume :=
    (memL1Weighted_iff n (2 * p + 2) _).1 ((memL1Weighted_iff_memWeightedL1 n (2 * p + 2) _).2
      (TauCeti.PDE.memWeightedL1_wholeSpaceGaussian (d := n) (2 * p + 2) 1 zero_lt_one))
  refine (hw_int.const_mul 2).mono' (by fun_prop) (.of_forall fun ξ ↦ ?_)
  have hpos : 0 < 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
      (Real.exp_nonneg _))), TauCeti.PDE.wholeSpaceGaussian_apply, one_mul, neg_one_mul,
    Real.rpow_add hpos (2 * p) 2, Real.rpow_two]
  have h1 : 1 ≤ (1 + ‖ξ‖) ^ (2 * p) :=
    Real.one_le_rpow (by linarith [norm_nonneg ξ]) (by linarith)
  have h2 : ‖ξ‖ ^ (2 * p) ≤ (1 + ‖ξ‖) ^ (2 * p) :=
    Real.rpow_le_rpow (norm_nonneg ξ) (by linarith) (by linarith)
  have hxi : ξ i ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by
    rw [← sq_abs (ξ i), ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((PiLp.norm_apply_le ξ i).trans (by linarith [norm_nonneg ξ])) 2
  calc (1 + ‖ξ‖ ^ (2 * p)) * (ξ i ^ 2 * Real.exp (-‖ξ‖ ^ 2))
      ≤ (2 * (1 + ‖ξ‖) ^ (2 * p)) * ((1 + ‖ξ‖) ^ 2 * Real.exp (-‖ξ‖ ^ 2)) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hxi (Real.exp_nonneg _))
          (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) (by positivity)
    _ = 2 * ((1 + ‖ξ‖) ^ (2 * p) * (1 + ‖ξ‖) ^ 2 * Real.exp (-‖ξ‖ ^ 2)) := by ring

/-- Zero total integral of the odd coordinate-weighted Gaussian `coordGaussianLp n i`. -/
theorem integral_coordGaussianLp_eq_zero (n : ℕ) (i : Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n), (coordGaussianLp n i) x = 0 :=
  (integral_congr_ae (coeFn_coordGaussianLp n i)).trans (integral_coord_mul_gaussian_eq_zero n i)

private lemma integral_sq_coord_mul_gaussian_fun (n : ℕ) (i : Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n), x i ^ 2 * Real.exp (-(‖x‖ ^ 2) / 2) =
      (2 * Real.pi) ^ ((n : ℝ) / 2) := by
  let G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (1 / 2 : ℂ)) (by norm_num)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  let φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.smulLeftCLM ℂ L G
  have hderiv : ∂_{v} φ = SchwartzMap.smulLeftCLM ℂ L (∂_{v} G) + L v • G :=
    SchwartzMap.lineDerivOp_smulLeftCLM_clm L G v
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      (∂_{v} φ) x = (((1 - x i ^ 2) * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) := fun x ↦ by
    have hL_tg : (L : EuclideanSpace ℝ (Fin n) → ℝ).HasTemperateGrowth := by fun_prop
    rw [hderiv, add_apply, smul_apply, show L v = 1 by simp [L, v], one_smul,
      SchwartzMap.smulLeftCLM_apply_apply hL_tg, lineDerivOp_gaussian_single n i x,
      SchwartzMap.gaussian_apply, show L x = x i from rfl, Complex.real_smul,
      show Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2) = (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ) by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring]
    push_cast
    ring
  have hf0 := SchwartzMap.fourier_lineDerivOp_apply φ v 0
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, inner_zero_left, Complex.ofReal_zero,
    mul_zero, zero_smul, Real.fourier_eq'] at hf0
  have hint_zero : ∫ x : EuclideanSpace ℝ (Fin n),
      (1 - x i ^ 2) * Real.exp (-(‖x‖ ^ 2) / 2) = 0 := by
    have h1 : ∫ x : EuclideanSpace ℝ (Fin n),
        (((1 - x i ^ 2) * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) = 0 := by simpa [hpt] using hf0
    rw [integral_complex_ofReal] at h1
    exact Complex.ofReal_eq_zero.mp h1
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 - x i ^ 2) * Real.exp (-(‖x‖ ^ 2) / 2)) =
      fun x ↦ Real.exp (-(‖x‖ ^ 2) / 2) - x i ^ 2 * Real.exp (-(‖x‖ ^ 2) / 2) from
      funext fun x ↦ by ring,
    integral_sub ((memL1Weighted_gaussian n 0).integrable le_rfl)
      (integrable_sq_coord_mul_of_memL1Weighted le_rfl (memL1Weighted_gaussian n 2) i),
    sub_eq_zero] at hint_zero
  rw [← hint_zero, integral_gaussian_fun]

/-- Exact first-moment orthogonality and normalization for `coordGaussianLp`:
$\int_{\mathbb{R}^n} x_j (x_i e^{-\|x\|^2/2})\,dx = (2\pi)^{n/2} \delta_{ij}$. -/
theorem integral_coord_mul_coordGaussianLp (n : ℕ) (i j : Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n), x j * (coordGaussianLp n i) x =
      if j = i then (2 * Real.pi) ^ ((n : ℝ) / 2) else 0 := by
  have hcongr : (fun x : EuclideanSpace ℝ (Fin n) ↦ x j * (coordGaussianLp n i) x) =ᵐ[volume]
      fun x ↦ x j * (x i * Real.exp (-(‖x‖ ^ 2) / 2)) :=
    (coeFn_coordGaussianLp n i).mono fun x hx ↦ by dsimp only; rw [hx]
  rw [integral_congr_ae hcongr]
  split_ifs with hji
  · subst hji
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ x j * (x j * Real.exp (-(‖x‖ ^ 2) / 2))) =
      fun x ↦ x j ^ 2 * Real.exp (-(‖x‖ ^ 2) / 2) by ext x; ring]
    exact integral_sq_coord_mul_gaussian_fun n j
  · refine integral_eq_zero_of_coordReflect j fun x ↦ ?_
    rw [(coordReflect n j).norm_map x, coordReflect_apply j x j, coordReflect_apply j x i]
    simp only [↓reduceIte, Ne.symm hji]
    ring

/-- Exact second diagonal moment of `gaussianLp`:
$\int_{\mathbb{R}^n} x_i^2 e^{-\|x\|^2/2}\,dx = (2\pi)^{n/2}$. -/
theorem integral_sq_coord_mul_gaussianLp (n : ℕ) (i : Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n), x i ^ 2 * (gaussianLp n) x =
      (2 * Real.pi) ^ ((n : ℝ) / 2) :=
  (integral_congr_ae ((coeFn_gaussianLp n).mono fun x hx ↦ by dsimp only; rw [hx])).trans
    (integral_sq_coord_mul_gaussian_fun n i)

/-- Joint non-vacuity witness in every dimension $n \ge 1$, regularity order $l \ge 0$, and
weight order $\gamma \in \mathbb{R}$: there exist admissible initial data $(u_0, u_1)$ and a
genuine mild solution $u$ for which all zeroth-, first-, and second-order moment coefficients
appearing in the low-frequency and global asymptotic lower bounds are strictly non-zero. -/
theorem exists_isDampedWaveSolution_pos_moments {n : ℕ} (hn : 1 ≤ n) {l : ℝ}
    (hl : 0 ≤ l) (γ : ℝ) :
    ∃ (u₀ u₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (u : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      MemSobolevPaper n (l + 1) u₀ ∧ MemSobolevPaper n l u₁ ∧
        MemL1Weighted n γ (⇑u₀) ∧ MemL1Weighted n (γ + 1) (⇑u₁) ∧
        IsDampedWaveSolution n u₀ u₁ u ∧
        ∫ x, u₁ x ≠ 0 ∧
        0 < (∫ x, u₀ x) ^ 2 + ∑ j : Fin n, (∫ x, x j * u₁ x) ^ 2 ∧
        0 < ∫ x, x ⟨0, hn⟩ ^ 2 * u₁ x ∧
        ∫ x, x ⟨0, hn⟩ * u₀ x ≠ 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let w : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    gaussianLp n + coordGaussianLp n i₀
  have hw_ae : (⇑w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      fun x ↦ (gaussianLp n) x + (coordGaussianLp n i₀) x :=
    Lp.coeFn_add (gaussianLp n) (coordGaussianLp n i₀)
  have hw_sob : ∀ {p : ℝ}, 0 ≤ p → MemSobolevPaper n p w := fun hp ↦
    (memSobolevPaper_gaussian n hp).add (memSobolevPaper_coordGaussianLp n i₀ hp)
  have hw_l1 : ∀ β : ℝ, MemL1Weighted n β (⇑w) := fun β ↦
    (((memL1Weighted_gaussian n β).congr_ae (coeFn_gaussianLp n).symm).add
      (memL1Weighted_coordGaussianLp n i₀ β)).congr_ae hw_ae.symm
  have hP_pos : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  have hint_w : ∫ x, w x = (2 * Real.pi) ^ ((n : ℝ) / 2) := by
    rw [integral_congr_ae hw_ae,
      integral_add (((memL1Weighted_gaussian n 0).congr_ae (coeFn_gaussianLp n).symm).integrable
        le_rfl) ((memL1Weighted_coordGaussianLp n i₀ 0).integrable le_rfl),
      integral_gaussianLp, integral_coordGaussianLp_eq_zero, add_zero]
  have hint_xw : ∫ x, x i₀ * w x = (2 * Real.pi) ^ ((n : ℝ) / 2) := by
    have hcongr : (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀ * w x) =ᵐ[volume]
        fun x ↦ x i₀ * (gaussianLp n) x + x i₀ * (coordGaussianLp n i₀) x :=
      hw_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, mul_add]
    rw [integral_congr_ae hcongr,
      integral_add (integrable_coord_mul_of_memL1Weighted le_rfl
        ((memL1Weighted_gaussian n 1).congr_ae (coeFn_gaussianLp n).symm) i₀)
        (integrable_coord_mul_of_memL1Weighted le_rfl (memL1Weighted_coordGaussianLp n i₀ 1) i₀),
      integral_coord_mul_gaussianLp_eq_zero, integral_coord_mul_coordGaussianLp]
    simp only [↓reduceIte, zero_add]
  have hint_x2w : ∫ x, x i₀ ^ 2 * w x = (2 * Real.pi) ^ ((n : ℝ) / 2) := by
    have hodd_ae : (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀ ^ 2 * (coordGaussianLp n i₀) x)
        =ᵐ[volume] fun x ↦ x i₀ ^ 2 * (x i₀ * Real.exp (-(‖x‖ ^ 2) / 2)) :=
      (coeFn_coordGaussianLp n i₀).mono fun x hx ↦ by dsimp only; rw [hx]
    have hodd : ∫ x : EuclideanSpace ℝ (Fin n), x i₀ ^ 2 * (coordGaussianLp n i₀) x = 0 :=
      (integral_congr_ae hodd_ae).trans (integral_eq_zero_of_coordReflect i₀ fun x ↦ by
        rw [(coordReflect n i₀).norm_map x, coordReflect_apply i₀ x i₀]
        simp only [↓reduceIte]
        ring)
    have hcongr : (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀ ^ 2 * w x) =ᵐ[volume]
        fun x ↦ x i₀ ^ 2 * (gaussianLp n) x + x i₀ ^ 2 * (coordGaussianLp n i₀) x :=
      hw_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, mul_add]
    rw [integral_congr_ae hcongr,
      integral_add (integrable_sq_coord_mul_of_memL1Weighted le_rfl
        ((memL1Weighted_gaussian n 2).congr_ae (coeFn_gaussianLp n).symm) i₀)
        (integrable_sq_coord_mul_of_memL1Weighted le_rfl (memL1Weighted_coordGaussianLp n i₀ 2) i₀),
      integral_sq_coord_mul_gaussianLp, hodd, add_zero]
  refine ⟨w, w, mildWaveSol w w, hw_sob (by linarith), hw_sob hl, hw_l1 γ, hw_l1 (γ + 1),
    isDampedWaveSolution_mildWaveSol (hw_sob zero_le_one), by rw [hint_w]; exact hP_pos.ne',
    add_pos_of_pos_of_nonneg (by rw [hint_w]; positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    by rw [hint_x2w]; exact hP_pos, by rw [hint_xw]; exact hP_pos.ne'⟩

end MomentWitnesses

end Papers.arxiv_1907_09299
