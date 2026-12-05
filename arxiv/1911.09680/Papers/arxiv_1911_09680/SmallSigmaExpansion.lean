module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Lockhart, Chandanie W.
   Navaratna, "On comparison of estimators for proportional error nonlinear regression models in
   the limit of small measurement error", arXiv:1911.09680v1, https://arxiv.org/abs/1911.09680.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_09680.EstimatingEquations
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Small-$\sigma$ Asymptotic Expansions, Second-Order Biases, and Scale-Separable Equivalence

This module formalizes Section 2, Section 2.1 (Result 1), Section 2.2 (Table 1 and Table 2),
and Result 2 from Lockhart and Navaratna (`arXiv:1911.09680v1`).

## Main declarations

* `secondOrderParamExpansion`, `secondOrderResponseApprox`, `secondOrderResponseApprox_isBigO`:
  second-order Taylor expansion $\hat{\theta} = \theta_0 + C_1 \sigma + C_2 \sigma^2$ and
  $f_{\hat{\theta}} = f_0 + (C_1^T \nabla f_0)\sigma
  + (C_2^T \nabla f_0 + \frac{1}{2} C_1^T H_0 C_1)\sigma^2 + O(\sigma^3)$.
* `olsFirstOrderStep`, `firstOrderCoeff_eq_olsFirstOrderStep`: Result 1 (Section 2.1),
  showing that to order $\sigma$ all four estimators (ML, QL, WLS, DWLS) share the common OLS
  coefficient $C_1 = (\mathbf{J}^T\mathbf{J})^{-1}\mathbf{J}^T \epsilon$.
* `mlRandomTermA`, `qlRandomTermA`, `wlsRandomTermA`, `dwlsRandomTermA`: Table 1
  random error vectors $A$ determining $C_2 = (\mathbf{J}^T\mathbf{J})^{-1} A$.
* `mlSecondOrderBias`, `qlSecondOrderBias`, `wlsSecondOrderBias`, `dwlsSecondOrderBias`: Table 2
  $O(\sigma^2)$ bias formulas derived from $E[A]$ under uncorrelated
  standardized errors, together with `covariance_olsFirstOrderStep` giving common $O(\sigma^2)$
  variance $\sigma^2 (\mathbf{J}^T\mathbf{J})^{-1}$.
* `wlsSecondOrderBias_eq_mlSecondOrderBias_of_scaleSeparable`: Result 2 (Section 2.2), proving
  that for scale-separable response functions
  $f(x, \theta_1, \dots, \theta_p) = \theta_1 f^*(x, \theta_2, \dots, \theta_p)$,
  ML and WLS have identical $O(\sigma^2)$ biases for every parameter except $\theta_1$.

## Source correspondence

From Lockhart and Navaratna (`arXiv:1911.09680v1`, `main.tex`):

- Section 2: `secondOrderParamExpansion`, `secondOrderResponseApprox`,
  `secondOrderResponseApprox_isBigO`.
- Section 2.1 (Result 1): `olsFirstOrderStep`,
  `firstOrderCoeff_eq_olsFirstOrderStep`.
- Section 2.2 (Table 1): `mlRandomTermA`, `qlRandomTermA`,
  `wlsRandomTermA`, `dwlsRandomTermA`, `qlSecondOrderApproxEq_expansion`,
  `wlsSecondOrderApproxEq_expansion`, `mlSecondOrderApproxEq_expansion`,
  `dwlsSecondOrderApproxEq_expansion`, `secondOrderCoeff_eq_inv_gram_mulVec`.
- Section 2.2 (Table 2): `mlSecondOrderBias`,
  `qlSecondOrderBias`, `wlsSecondOrderBias`, `dwlsSecondOrderBias`,
  `integral_qlRandomTermA`, `integral_wlsRandomTermA`, `integral_mlRandomTermA`,
  `integral_dwlsRandomTermA`, `mlSecondOrderBias_eq_smul_inv_gram_integral`,
  `qlSecondOrderBias_eq_smul_inv_gram_integral`, `wlsSecondOrderBias_eq_smul_inv_gram_integral`,
  `dwlsSecondOrderBias_eq_smul_inv_gram_integral`, `covariance_olsFirstOrderStep`.
- Section 2.2 (Result 2): `inv_gram_mul_sum_logGrad_scaleSeparable`,
  `wlsSecondOrderBias_eq_mlSecondOrderBias_of_scaleSeparable`.
-/

@[expose] public section
open Filter Matrix MeasureTheory Asymptotics
open scoped BigOperators Topology

namespace Papers.arxiv_1911_09680
section TaylorApproximation
variable {p : ℕ}

/-- Second-order parameter expansion $\hat{\theta}(\sigma) = \theta_0 + C_1 \sigma + C_2 \sigma^2$
from Section 2. -/
def secondOrderParamExpansion (θ₀ C₁ C₂ : Fin p → ℝ) (σ : ℝ) : Fin p → ℝ :=
  θ₀ + σ • C₁ + (σ ^ 2) • C₂

/-- Second-order Taylor approximation (Section 2):
$f_0 + (C_1^T \nabla f_0)\sigma + (C_2^T \nabla f_0 + \frac{1}{2} C_1^T H_0 C_1)\sigma^2$. -/
noncomputable def secondOrderResponseApprox (f₀ : ℝ) (grad₀ : Fin p → ℝ)
    (hess₀ : Matrix (Fin p) (Fin p) ℝ) (C₁ C₂ : Fin p → ℝ) (σ : ℝ) : ℝ :=
  f₀ + σ * dotProduct C₁ grad₀ +
    σ ^ 2 * (dotProduct C₂ grad₀ + (1 / 2 : ℝ) * dotProduct C₁ (hess₀ *ᵥ C₁))

/-- Second-order Taylor approximation remainder for a $C^3$ scalar function along the curve
$\sigma \mapsto \theta_0 + \sigma C_1 + \sigma^2 C_2$ is $O(\sigma^3)$ as $\sigma \to 0$. -/
theorem secondOrderResponseApprox_isBigO {g : (Fin p → ℝ) → ℝ} (hg : ContDiff ℝ 3 g)
    (θ₀ C₁ C₂ : Fin p → ℝ) :
    (fun σ : ℝ ↦ g (secondOrderParamExpansion θ₀ C₁ C₂ σ) -
        secondOrderResponseApprox (g θ₀) (fun k ↦ fderiv ℝ g θ₀ (Pi.single k 1))
          (Matrix.of fun j k ↦ fderiv ℝ (fun θ' ↦ fderiv ℝ g θ' (Pi.single j 1)) θ₀ (Pi.single k 1))
          C₁ C₂ σ) =O[𝓝 (0 : ℝ)] fun σ ↦ σ ^ 3 := by
  let γ : ℝ → (Fin p → ℝ) := secondOrderParamExpansion θ₀ C₁ C₂
  let φ : ℝ → ℝ := g ∘ γ
  have hγ_smooth : ContDiff ℝ 3 γ := by
    unfold γ secondOrderParamExpansion
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).add
      ((contDiff_id.pow 2).smul contDiff_const)
  have hφ_smooth : ContDiff ℝ 3 φ := hg.comp hγ_smooth
  have hγ_deriv1 (σ : ℝ) : HasDerivAt γ (C₁ + (2 * σ) • C₂) σ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ θ₀ + t • C₁) C₁ σ := by
      simpa using ((hasDerivAt_id σ).smul_const C₁).const_add θ₀
    have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2) • C₂) ((2 * σ) • C₂) σ := by
      convert ((hasDerivAt_pow 2 σ).smul_const C₂) using 1
      simp
    exact h1.add h2
  have hφ_deriv1 (σ : ℝ) : HasDerivAt φ (fderiv ℝ g (γ σ) (C₁ + (2 * σ) • C₂)) σ :=
    (hg.differentiable (by norm_num) (γ σ)).hasFDerivAt.comp_hasDerivAt σ (hγ_deriv1 σ)
  have hfderiv_basis (θ : Fin p → ℝ) (v : Fin p → ℝ) :
      fderiv ℝ g θ v = ∑ k : Fin p, v k * fderiv ℝ g θ (Pi.single k 1) := by
    have hv : v = ∑ k : Fin p, v k • Pi.single k 1 := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hφ_deriv2_zero :
      HasDerivAt (deriv φ)
        (dotProduct C₁ ((Matrix.of fun j k ↦
          fderiv ℝ (fun θ' ↦ fderiv ℝ g θ' (Pi.single j 1)) θ₀ (Pi.single k 1)) *ᵥ C₁) +
          2 * dotProduct C₂ (fun k ↦ fderiv ℝ g θ₀ (Pi.single k 1))) 0 := by
    have heq_deriv : deriv φ = fun σ ↦
        ∑ k : Fin p, (C₁ k + 2 * σ * C₂ k) * fderiv ℝ g (γ σ) (Pi.single k 1) := by
      ext σ
      rw [(hφ_deriv1 σ).deriv, hfderiv_basis]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq_deriv]
    have hterm (k : Fin p) :
        HasDerivAt (fun σ : ℝ ↦ (C₁ k + 2 * σ * C₂ k) * fderiv ℝ g (γ σ) (Pi.single k 1))
          ((2 * C₂ k) * fderiv ℝ g θ₀ (Pi.single k 1) +
            C₁ k * ∑ j : Fin p, C₁ j *
              fderiv ℝ (fun θ' ↦ fderiv ℝ g θ' (Pi.single k 1)) θ₀ (Pi.single j 1)) 0 := by
      have ha : HasDerivAt (fun σ : ℝ ↦ C₁ k + 2 * σ * C₂ k) (2 * C₂ k) 0 := by
        have hlin : HasDerivAt (fun σ : ℝ ↦ 2 * σ * C₂ k) (2 * 1 * C₂ k) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (C₂ k)
        convert hlin.const_add (C₁ k) using 1
        ring
      have hgk : ContDiff ℝ 2 (fun θ' : Fin p → ℝ ↦ fderiv ℝ g θ' (Pi.single k 1)) := by
        have hclm : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
        exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).contDiff.comp hclm
      have hb0 : HasDerivAt (fun σ : ℝ ↦ fderiv ℝ g (γ σ) (Pi.single k 1))
          (fderiv ℝ (fun θ' ↦ fderiv ℝ g θ' (Pi.single k 1)) (γ 0)
            (C₁ + (2 * (0 : ℝ)) • C₂)) 0 :=
        (hgk.differentiable (by norm_num) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv1 0)
      have hγ0 : γ 0 = θ₀ := by simp [γ, secondOrderParamExpansion]
      have hb : HasDerivAt (fun σ : ℝ ↦ fderiv ℝ g (γ σ) (Pi.single k 1))
          (∑ j : Fin p, C₁ j *
            fderiv ℝ (fun θ' ↦ fderiv ℝ g θ' (Pi.single k 1)) θ₀ (Pi.single j 1)) 0 := by
        convert hb0 using 1
        rw [hγ0]
        simp only [mul_zero, zero_smul, add_zero]
        have hv : C₁ = ∑ j : Fin p, C₁ j • Pi.single j 1 := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        refine (Eq.symm ?_)
        calc fderiv ℝ (fun θ' ↦ fderiv ℝ g θ' (Pi.single k 1)) θ₀ C₁
            = fderiv ℝ (fun θ' ↦ fderiv ℝ g θ' (Pi.single k 1)) θ₀
                (∑ j : Fin p, C₁ j • Pi.single j 1) := congrArg _ hv
          _ = ∑ j : Fin p, C₁ j *
                fderiv ℝ (fun θ' ↦ fderiv ℝ g θ' (Pi.single k 1)) θ₀ (Pi.single j 1) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_smul, smul_eq_mul]
      have hmul := ha.mul hb
      convert hmul using 1
      rw [hγ0]
      simp [mul_zero, add_zero]
    have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    convert hsum using 1
    · ext σ; simp only [Finset.sum_apply]
    · simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Matrix.of_apply,
        Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcont_deriv3 : Continuous (iteratedDeriv 3 φ) :=
    hφ_smooth.continuous_iteratedDeriv 3 (le_refl 3)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_deriv3.continuousOn
  rw [Asymptotics.isBigO_iff]
  refine ⟨C / 6, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with σ hσ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hσ
  rcases eq_or_ne σ 0 with rfl | hσ_ne
  · simp [secondOrderParamExpansion, secondOrderResponseApprox]
  · have hlt : min (0 : ℝ) σ < max 0 σ := min_lt_max.mpr hσ_ne.symm
    have huIcc_sub : Set.uIcc (0 : ℝ) σ ⊆ Set.Icc (-1 : ℝ) 1 := by
      intro y hy
      rw [Set.mem_uIcc] at hy
      rw [Set.mem_Icc]
      rcases abs_lt.mp hσ with ⟨hlo, hhi⟩
      rcases hy with ⟨hy0, hyσ⟩ | ⟨hyσ, hy0⟩ <;> constructor <;> linarith
    have hud_on : UniqueDiffOn ℝ (Set.uIcc 0 σ) := uniqueDiffOn_Icc hlt
    have hdiff3 : DifferentiableOn ℝ (iteratedDerivWithin 2 φ (Set.uIcc 0 σ)) (Set.uIoo 0 σ) :=
      ((hφ_smooth.contDiffOn (s := Set.uIcc 0 σ)).differentiableOn_iteratedDerivWithin
        (m := 2) (by norm_num) hud_on).mono Set.Ioo_subset_Icc_self
    obtain ⟨ξ, hξ_mem, hlag⟩ := taylor_mean_remainder_lagrange hσ_ne.symm
      (hφ_smooth.contDiffOn.of_le (by norm_num)) hdiff3
    have hξ_uIcc : ξ ∈ Set.uIcc (0 : ℝ) σ := Set.Ioo_subset_Icc_self hξ_mem
    have hderiv3_eq : iteratedDerivWithin (2 + 1) φ (Set.uIcc 0 σ) ξ = iteratedDeriv 3 φ ξ :=
      iteratedDerivWithin_eq_iteratedDeriv hud_on
        (hφ_smooth.contDiffAt.of_le (by norm_num)) hξ_uIcc
    rw [hderiv3_eq] at hlag
    have hpoly_eq : taylorWithinEval φ 2 (Set.uIcc 0 σ) 0 σ =
        secondOrderResponseApprox (g θ₀) (fun k ↦ fderiv ℝ g θ₀ (Pi.single k 1))
          (Matrix.of fun j k ↦ fderiv ℝ (fun θ' ↦ fderiv ℝ g θ' (Pi.single j 1)) θ₀ (Pi.single k 1))
          C₁ C₂ σ := by
      rw [taylor_within_apply]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        pow_zero, pow_one, sub_zero, inv_one, iteratedDerivWithin_zero]
      have hφ0 : φ 0 = g θ₀ := by simp [φ, γ, secondOrderParamExpansion]
      have hγ0 : γ 0 = θ₀ := by simp [γ, secondOrderParamExpansion]
      have hd1 : iteratedDerivWithin 1 φ (Set.uIcc 0 σ) 0 =
          dotProduct C₁ (fun k ↦ fderiv ℝ g θ₀ (Pi.single k 1)) := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hud_on
          (hφ_smooth.contDiffAt.of_le (by norm_num)) Set.left_mem_uIcc,
          iteratedDeriv_one, (hφ_deriv1 0).deriv, hγ0, hfderiv_basis]
        simp only [Pi.add_apply, mul_zero, zero_smul, Pi.zero_apply, add_zero, dotProduct]
      have hd2 : iteratedDerivWithin 2 φ (Set.uIcc 0 σ) 0 =
          dotProduct C₁ ((Matrix.of fun j k ↦
            fderiv ℝ (fun θ' ↦ fderiv ℝ g θ' (Pi.single j 1)) θ₀ (Pi.single k 1)) *ᵥ C₁) +
            2 * dotProduct C₂ (fun k ↦ fderiv ℝ g θ₀ (Pi.single k 1)) := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hud_on
          (hφ_smooth.contDiffAt.of_le (by norm_num)) Set.left_mem_uIcc,
          iteratedDeriv_succ, iteratedDeriv_one, hφ_deriv2_zero.deriv]
      rw [hφ0, hd1, hd2]
      unfold secondOrderResponseApprox
      simp only [smul_eq_mul]
      ring
    rw [hpoly_eq] at hlag
    change g (secondOrderParamExpansion θ₀ C₁ C₂ σ) -
      secondOrderResponseApprox (g θ₀) (fun k ↦ fderiv ℝ g θ₀ (Pi.single k 1))
        (Matrix.of fun j k ↦ fderiv ℝ (fun θ' ↦ fderiv ℝ g θ' (Pi.single j 1)) θ₀ (Pi.single k 1))
        C₁ C₂ σ = _ at hlag
    rw [hlag]
    have hfact : ((2 + 1).factorial : ℝ) = 6 := by norm_num
    rw [hfact, sub_zero]
    have hbound : ‖iteratedDeriv 3 φ ξ‖ ≤ C := hC ξ (huIcc_sub hξ_uIcc)
    simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_ofNat] at hbound ⊢
    calc |iteratedDeriv 3 φ ξ| * |σ| ^ 3 / 6 ≤ C * |σ| ^ 3 / 6 := by gcongr
      _ = C / 6 * |σ| ^ 3 := by ring

end TaylorApproximation

section FirstAndSecondOrderCoefficients

variable {n p : ℕ}

/-- Ordinary Least Squares (OLS) first-order coefficient
$C_1 = (\mathbf{J}^T \mathbf{J})^{-1} \mathbf{J}^T \epsilon$ from Result 1 (Section 2.1). -/
noncomputable def olsFirstOrderStep (J : Matrix (Fin n) (Fin p) ℝ) (ε : Fin n → ℝ) : Fin p → ℝ :=
  (Jᵀ * J)⁻¹ *ᵥ (Jᵀ *ᵥ ε)

/-- Random error vector $A_{\mathrm{ML}}$ from Table 1 (Section 2.2). -/
noncomputable def mlRandomTermA (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (ε : Fin n → ℝ) (C₁ : Fin p → ℝ) (k : Fin p) : ℝ :=
  -(1 / (n : ℝ)) * (∑ i : Fin n, (ε i ^ 2 - 2 * ε i * dotProduct C₁ (J i) +
      dotProduct C₁ (J i) ^ 2)) * (∑ i : Fin n, J i k) +
    (∑ i : Fin n, (K i *ᵥ C₁) k * ε i) -
    4 * (∑ i : Fin n, J i k * dotProduct (J i) C₁ * ε i) -
    (∑ i : Fin n, dotProduct C₁ (J i) * (K i *ᵥ C₁) k) +
    3 * (∑ i : Fin n, dotProduct C₁ (J i) ^ 2 * J i k) -
    (1 / 2 : ℝ) * (∑ i : Fin n, dotProduct C₁ (K i *ᵥ C₁) * J i k) +
    (∑ i : Fin n, ε i ^ 2 * J i k)

/-- Random error vector $A_{\mathrm{QL}}$ from Table 1 (Section 2.2). -/
noncomputable def qlRandomTermA (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (ε : Fin n → ℝ) (C₁ : Fin p → ℝ) (k : Fin p) : ℝ :=
  (∑ i : Fin n, (K i *ᵥ C₁) k * ε i) -
    2 * (∑ i : Fin n, J i k * dotProduct (J i) C₁ * ε i) -
    (∑ i : Fin n, dotProduct C₁ (J i) * (K i *ᵥ C₁) k) +
    2 * (∑ i : Fin n, dotProduct C₁ (J i) ^ 2 * J i k) -
    (1 / 2 : ℝ) * (∑ i : Fin n, dotProduct C₁ (K i *ᵥ C₁) * J i k)

/-- Random error vector $A_{\mathrm{WLS}}$ from Table 1 (Section 2.2). -/
noncomputable def wlsRandomTermA (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (ε : Fin n → ℝ) (C₁ : Fin p → ℝ) (k : Fin p) : ℝ :=
  (∑ i : Fin n, ε i * (K i *ᵥ C₁) k) -
    4 * (∑ i : Fin n, J i k * dotProduct (J i) C₁ * ε i) -
    (∑ i : Fin n, dotProduct C₁ (J i) * (K i *ᵥ C₁) k) +
    3 * (∑ i : Fin n, dotProduct C₁ (J i) ^ 2 * J i k) -
    (1 / 2 : ℝ) * (∑ i : Fin n, dotProduct C₁ (K i *ᵥ C₁) * J i k) +
    (∑ i : Fin n, ε i ^ 2 * J i k)

/-- Random error vector $A_{\mathrm{DWLS}}$ from Table 1 (Section 2.2). -/
noncomputable def dwlsRandomTermA (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (ε : Fin n → ℝ) (C₁ : Fin p → ℝ) (k : Fin p) : ℝ :=
  (∑ i : Fin n, ε i * (K i *ᵥ C₁) k) -
    2 * (∑ i : Fin n, ε i ^ 2 * J i k) -
    (∑ i : Fin n, dotProduct C₁ (J i) * (K i *ᵥ C₁) k) +
    2 * (∑ i : Fin n, ε i * dotProduct C₁ (J i) * J i k) -
    (1 / 2 : ℝ) * (∑ i : Fin n, dotProduct C₁ (K i *ᵥ C₁) * J i k)

/-- Truncated second-order ML estimating polynomial in $\sigma$ from Section 2. -/
noncomputable def mlSecondOrderApproxEq (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (ε : Fin n → ℝ) (C₁ C₂ : Fin p → ℝ)
    (σ : ℝ) (k : Fin p) : ℝ :=
  (∑ i : Fin n, ((ε i - dotProduct C₁ (J i)) * σ -
      (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * σ ^ 2) *
      (1 - 2 * dotProduct C₁ (J i) * σ) *
      (J i k + (K i *ᵥ C₁) k * σ + (K i *ᵥ C₂) k * σ ^ 2)) +
    (∑ i : Fin n, (ε i ^ 2 - 2 * ε i * dotProduct C₁ (J i) + dotProduct C₁ (J i) ^ 2) * σ ^ 2 *
      (1 - 3 * dotProduct C₁ (J i) * σ) *
      (J i k + (K i *ᵥ C₁) k * σ + (K i *ᵥ C₂) k * σ ^ 2)) -
    ((1 / (n : ℝ)) * ∑ i : Fin n, (ε i ^ 2 - 2 * ε i * dotProduct C₁ (J i) +
      dotProduct C₁ (J i) ^ 2) * σ ^ 2 * (1 - 2 * dotProduct C₁ (J i) * σ)) *
      (∑ i : Fin n, (J i k + (K i *ᵥ C₁) k * σ + (K i *ᵥ C₂) k * σ ^ 2) *
        (1 - dotProduct C₁ (J i) * σ + dotProduct C₁ (J i) ^ 2 * σ ^ 2))

/-- Truncated second-order QL estimating polynomial in $\sigma$ from Section 2. -/
noncomputable def qlSecondOrderApproxEq (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (ε : Fin n → ℝ) (C₁ C₂ : Fin p → ℝ)
    (σ : ℝ) (k : Fin p) : ℝ :=
  ∑ i : Fin n, ((ε i - dotProduct C₁ (J i)) * σ -
      (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * σ ^ 2) *
    (1 - 2 * dotProduct C₁ (J i) * σ) *
    (J i k + (K i *ᵥ C₁) k * σ + (K i *ᵥ C₂) k * σ ^ 2)

/-- Truncated second-order WLS estimating polynomial in $\sigma$
from Section 2. -/
noncomputable def wlsSecondOrderApproxEq (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (ε : Fin n → ℝ) (C₁ C₂ : Fin p → ℝ)
    (σ : ℝ) (k : Fin p) : ℝ :=
  qlSecondOrderApproxEq J K ε C₁ C₂ σ k +
    ∑ i : Fin n, (ε i ^ 2 - 2 * ε i * dotProduct C₁ (J i) + dotProduct C₁ (J i) ^ 2) * σ ^ 2 *
      (1 - 3 * dotProduct C₁ (J i) * σ) *
      (J i k + (K i *ᵥ C₁) k * σ + (K i *ᵥ C₂) k * σ ^ 2)

/-- Truncated second-order DWLS estimating polynomial in $\sigma$
from Section 2. -/
noncomputable def dwlsSecondOrderApproxEq (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (ε : Fin n → ℝ) (C₁ C₂ : Fin p → ℝ)
    (σ : ℝ) (k : Fin p) : ℝ :=
  ∑ i : Fin n, ((ε i - dotProduct C₁ (J i)) * σ -
      (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * σ ^ 2) *
    (1 - 2 * σ * ε i + 3 * σ ^ 2 * ε i ^ 2) *
    (J i k + (K i *ᵥ C₁) k * σ + (K i *ᵥ C₂) k * σ ^ 2)

private lemma sum_dotProduct_mul_eq_gram_mulVec (J : Matrix (Fin n) (Fin p) ℝ)
    (C : Fin p → ℝ) (k : Fin p) :
    ∑ i : Fin n, dotProduct C (J i) * J i k = ((Jᵀ * J) *ᵥ C) k := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_eps_mul_eq_transpose_mulVec (J : Matrix (Fin n) (Fin p) ℝ)
    (ε : Fin n → ℝ) (k : Fin p) :
    ∑ i : Fin n, ε i * J i k = (Jᵀ *ᵥ ε) k := by
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact power-series expansion of `qlSecondOrderApproxEq` in powers of $\sigma$. -/
theorem qlSecondOrderApproxEq_expansion (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (ε : Fin n → ℝ) (C₁ C₂ : Fin p → ℝ)
    (σ : ℝ) (k : Fin p) :
    qlSecondOrderApproxEq J K ε C₁ C₂ σ k =
      σ * ((Jᵀ *ᵥ ε) k - ((Jᵀ * J) *ᵥ C₁) k) +
        σ ^ 2 * (qlRandomTermA J K ε C₁ k - ((Jᵀ * J) *ᵥ C₂) k) +
        σ ^ 3 * ∑ i : Fin n,
          (((ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₂) k -
              (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * (K i *ᵥ C₁) k -
              2 * dotProduct C₁ (J i) * (ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₁) k +
              2 * dotProduct C₁ (J i) *
                (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * J i k) +
            σ * (-(dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) *
                (K i *ᵥ C₂) k -
              2 * dotProduct C₁ (J i) * (ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₂) k +
              2 * dotProduct C₁ (J i) *
                (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * (K i *ᵥ C₁) k) +
            σ ^ 2 * (2 * dotProduct C₁ (J i) *
              (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) *
              (K i *ᵥ C₂) k)) := by
  unfold qlSecondOrderApproxEq qlRandomTermA
  rw [← sum_eps_mul_eq_transpose_mulVec, ← sum_dotProduct_mul_eq_gram_mulVec J C₁,
    ← sum_dotProduct_mul_eq_gram_mulVec J C₂]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdot : dotProduct (J i) C₁ = dotProduct C₁ (J i) := dotProduct_comm (J i) C₁
  rw [hdot]
  ring

/-- Exact power-series expansion of `wlsSecondOrderApproxEq` in powers of $\sigma$. -/
theorem wlsSecondOrderApproxEq_expansion (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (ε : Fin n → ℝ) (C₁ C₂ : Fin p → ℝ)
    (σ : ℝ) (k : Fin p) :
    ∃ R₃ : ℝ, wlsSecondOrderApproxEq J K ε C₁ C₂ σ k =
      σ * ((Jᵀ *ᵥ ε) k - ((Jᵀ * J) *ᵥ C₁) k) +
        σ ^ 2 * (wlsRandomTermA J K ε C₁ k - ((Jᵀ * J) *ᵥ C₂) k) + σ ^ 3 * R₃ := by
  unfold wlsSecondOrderApproxEq wlsRandomTermA
  rw [qlSecondOrderApproxEq_expansion]
  unfold qlRandomTermA
  refine ⟨∑ i : Fin n,
      ((((ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₂) k -
          (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * (K i *ᵥ C₁) k -
          2 * dotProduct C₁ (J i) * (ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₁) k +
          2 * dotProduct C₁ (J i) *
            (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * J i k) +
        σ * (-(dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) *
            (K i *ᵥ C₂) k -
          2 * dotProduct C₁ (J i) * (ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₂) k +
          2 * dotProduct C₁ (J i) *
            (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * (K i *ᵥ C₁) k) +
        σ ^ 2 * (2 * dotProduct C₁ (J i) *
          (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) *
          (K i *ᵥ C₂) k)) +
        (ε i ^ 2 - 2 * ε i * dotProduct C₁ (J i) + dotProduct C₁ (J i) ^ 2) *
          ((K i *ᵥ C₁) k - 3 * dotProduct C₁ (J i) * J i k +
            σ * ((K i *ᵥ C₂) k - 3 * dotProduct C₁ (J i) * (K i *ᵥ C₁) k) +
            σ ^ 2 * (-3 * dotProduct C₁ (J i) * (K i *ᵥ C₂) k))), ?_⟩
  have htail :
      (σ ^ 3 * ∑ i : Fin n,
        ((ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₂) k -
          (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * (K i *ᵥ C₁) k -
          2 * dotProduct C₁ (J i) * (ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₁) k +
          2 * dotProduct C₁ (J i) *
            (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * J i k +
          σ * (-(dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * (K i *ᵥ C₂) k -
            2 * dotProduct C₁ (J i) * (ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₂) k +
            2 * dotProduct C₁ (J i) *
              (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * (K i *ᵥ C₁) k) +
          σ ^ 2 * (2 * dotProduct C₁ (J i) *
            (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) *
            (K i *ᵥ C₂) k))) +
      ∑ i : Fin n,
        (ε i ^ 2 - 2 * ε i * dotProduct C₁ (J i) + dotProduct C₁ (J i) ^ 2) * σ ^ 2 *
          (1 - 3 * dotProduct C₁ (J i) * σ) *
          (J i k + (K i *ᵥ C₁) k * σ + (K i *ᵥ C₂) k * σ ^ 2) =
      σ ^ 2 *
        (∑ i : Fin n, ε i ^ 2 * J i k - 2 * ∑ i : Fin n, J i k * dotProduct (J i) C₁ * ε i +
          ∑ i : Fin n, dotProduct C₁ (J i) ^ 2 * J i k) +
      σ ^ 3 * ∑ i : Fin n,
        ((ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₂) k -
          (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * (K i *ᵥ C₁) k -
          2 * dotProduct C₁ (J i) * (ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₁) k +
          2 * dotProduct C₁ (J i) *
            (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * J i k +
          σ * (-(dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * (K i *ᵥ C₂) k -
            2 * dotProduct C₁ (J i) * (ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₂) k +
            2 * dotProduct C₁ (J i) *
              (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * (K i *ᵥ C₁) k) +
          σ ^ 2 * (2 * dotProduct C₁ (J i) *
            (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) *
            (K i *ᵥ C₂) k) +
          (ε i ^ 2 - 2 * ε i * dotProduct C₁ (J i) + dotProduct C₁ (J i) ^ 2) *
            ((K i *ᵥ C₁) k - 3 * dotProduct C₁ (J i) * J i k +
              σ * ((K i *ᵥ C₂) k - 3 * dotProduct C₁ (J i) * (K i *ᵥ C₁) k) +
              σ ^ 2 * (-3 * dotProduct C₁ (J i) * (K i *ᵥ C₂) k))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdot : dotProduct (J i) C₁ = dotProduct C₁ (J i) := dotProduct_comm (J i) C₁
    rw [hdot]
    ring
  have hcomm : ∑ i : Fin n, (K i *ᵥ C₁) k * ε i = ∑ i : Fin n, ε i * (K i *ᵥ C₁) k :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hcoeff :
      (∑ i : Fin n, (K i *ᵥ C₁) k * ε i - 2 * ∑ i : Fin n, J i k * dotProduct (J i) C₁ * ε i -
        ∑ i : Fin n, dotProduct C₁ (J i) * (K i *ᵥ C₁) k +
        2 * ∑ i : Fin n, dotProduct C₁ (J i) ^ 2 * J i k -
        (1 / 2 : ℝ) * ∑ i : Fin n, dotProduct C₁ (K i *ᵥ C₁) * J i k - ((Jᵀ * J) *ᵥ C₂) k) +
      (∑ i : Fin n, ε i ^ 2 * J i k - 2 * ∑ i : Fin n, J i k * dotProduct (J i) C₁ * ε i +
        ∑ i : Fin n, dotProduct C₁ (J i) ^ 2 * J i k) =
      (∑ i : Fin n, ε i * (K i *ᵥ C₁) k - 4 * ∑ i : Fin n, J i k * dotProduct (J i) C₁ * ε i -
        ∑ i : Fin n, dotProduct C₁ (J i) * (K i *ᵥ C₁) k +
        3 * ∑ i : Fin n, dotProduct C₁ (J i) ^ 2 * J i k -
        (1 / 2 : ℝ) * ∑ i : Fin n, dotProduct C₁ (K i *ᵥ C₁) * J i k +
        ∑ i : Fin n, ε i ^ 2 * J i k - ((Jᵀ * J) *ᵥ C₂) k) := by
    linarith [hcomm]
  have hrearr : ∀ a b c d : ℝ, (a + b + c) + d = a + b + (c + d) := fun _ _ _ _ ↦ by ring
  rw [hrearr, htail, ← hcoeff]
  ring

/-- Exact power-series expansion of `mlSecondOrderApproxEq` in powers of $\sigma$. -/
theorem mlSecondOrderApproxEq_expansion (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (ε : Fin n → ℝ) (C₁ C₂ : Fin p → ℝ)
    (σ : ℝ) (k : Fin p) :
    ∃ R₃ : ℝ, mlSecondOrderApproxEq J K ε C₁ C₂ σ k =
      σ * ((Jᵀ *ᵥ ε) k - ((Jᵀ * J) *ᵥ C₁) k) +
        σ ^ 2 * (mlRandomTermA J K ε C₁ k - ((Jᵀ * J) *ᵥ C₂) k) + σ ^ 3 * R₃ := by
  obtain ⟨Rwls, hwls⟩ := wlsSecondOrderApproxEq_expansion J K ε C₁ C₂ σ k
  have hrel : mlSecondOrderApproxEq J K ε C₁ C₂ σ k =
      wlsSecondOrderApproxEq J K ε C₁ C₂ σ k -
        ((1 / (n : ℝ)) * ∑ i : Fin n, (ε i ^ 2 - 2 * ε i * dotProduct C₁ (J i) +
            dotProduct C₁ (J i) ^ 2) * σ ^ 2 * (1 - 2 * dotProduct C₁ (J i) * σ)) *
          (∑ i : Fin n, (J i k + (K i *ᵥ C₁) k * σ + (K i *ᵥ C₂) k * σ ^ 2) *
            (1 - dotProduct C₁ (J i) * σ + dotProduct C₁ (J i) ^ 2 * σ ^ 2)) := by
    unfold mlSecondOrderApproxEq wlsSecondOrderApproxEq qlSecondOrderApproxEq
    ring
  set Q := ∑ i : Fin n, (ε i ^ 2 - 2 * ε i * dotProduct C₁ (J i) + dotProduct C₁ (J i) ^ 2)
  set Q₁ := ∑ i : Fin n, (ε i ^ 2 - 2 * ε i * dotProduct C₁ (J i) + dotProduct C₁ (J i) ^ 2) *
      (-2 * dotProduct C₁ (J i))
  set S₀ := ∑ i : Fin n, J i k
  set S₁ := ∑ i : Fin n, ((K i *ᵥ C₁) k - J i k * dotProduct C₁ (J i))
  set S₂ := ∑ i : Fin n, ((K i *ᵥ C₂) k - (K i *ᵥ C₁) k * dotProduct C₁ (J i) +
      J i k * dotProduct C₁ (J i) ^ 2)
  set S₃ := ∑ i : Fin n, (-(K i *ᵥ C₂) k * dotProduct C₁ (J i) +
      (K i *ᵥ C₁) k * dotProduct C₁ (J i) ^ 2)
  set S₄ := ∑ i : Fin n, (K i *ᵥ C₂) k * dotProduct C₁ (J i) ^ 2
  have hfirst :
      ∑ i : Fin n, (ε i ^ 2 - 2 * ε i * dotProduct C₁ (J i) + dotProduct C₁ (J i) ^ 2) *
        σ ^ 2 * (1 - 2 * dotProduct C₁ (J i) * σ) =
      σ ^ 2 * Q + σ ^ 3 * Q₁ := by
    dsimp only [Q, Q₁]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsecond :
      ∑ i : Fin n, (J i k + (K i *ᵥ C₁) k * σ + (K i *ᵥ C₂) k * σ ^ 2) *
        (1 - dotProduct C₁ (J i) * σ + dotProduct C₁ (J i) ^ 2 * σ ^ 2) =
      S₀ + σ * S₁ + σ ^ 2 * S₂ + σ ^ 3 * S₃ + σ ^ 4 * S₄ := by
    dsimp only [S₀, S₁, S₂, S₃, S₄]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hmlA : mlRandomTermA J K ε C₁ k = -(1 / (n : ℝ)) * Q * S₀ + wlsRandomTermA J K ε C₁ k := by
    unfold mlRandomTermA wlsRandomTermA
    dsimp only [Q, S₀]
    simp only [mul_comm (ε _ ) ((K _ *ᵥ _) k)]
    ring
  refine ⟨Rwls - (1 / (n : ℝ)) * (Q * S₁ + Q₁ * S₀ + σ * (Q * S₂ + Q₁ * S₁) +
      σ ^ 2 * (Q * S₃ + Q₁ * S₂) + σ ^ 3 * (Q * S₄ + Q₁ * S₃) + σ ^ 4 * (Q₁ * S₄)), ?_⟩
  rw [hrel, hwls, hfirst, hsecond, hmlA]
  ring

/-- Exact power-series expansion of `dwlsSecondOrderApproxEq` in powers of $\sigma$. -/
theorem dwlsSecondOrderApproxEq_expansion (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (ε : Fin n → ℝ) (C₁ C₂ : Fin p → ℝ)
    (σ : ℝ) (k : Fin p) :
    dwlsSecondOrderApproxEq J K ε C₁ C₂ σ k =
      σ * ((Jᵀ *ᵥ ε) k - ((Jᵀ * J) *ᵥ C₁) k) +
        σ ^ 2 * (dwlsRandomTermA J K ε C₁ k - ((Jᵀ * J) *ᵥ C₂) k) +
        σ ^ 3 * ∑ i : Fin n,
          (((ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₂) k -
              (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * (K i *ᵥ C₁) k -
              2 * ε i * (ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₁) k +
              2 * ε i * (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) * J i k +
              3 * ε i ^ 2 * (ε i - dotProduct C₁ (J i)) * J i k) +
            σ * (-(dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) *
                (K i *ᵥ C₂) k -
              2 * ε i * (ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₂) k +
              2 * ε i * (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) *
                (K i *ᵥ C₁) k +
              3 * ε i ^ 2 * (ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₁) k -
              3 * ε i ^ 2 * (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) *
                J i k) +
            σ ^ 2 * (2 * ε i *
                (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) *
                (K i *ᵥ C₂) k +
              3 * ε i ^ 2 * (ε i - dotProduct C₁ (J i)) * (K i *ᵥ C₂) k -
              3 * ε i ^ 2 * (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) *
                (K i *ᵥ C₁) k) +
            σ ^ 3 * (-3 * ε i ^ 2 *
              (dotProduct C₂ (J i) + (1 / 2 : ℝ) * dotProduct C₁ (K i *ᵥ C₁)) *
              (K i *ᵥ C₂) k)) := by
  unfold dwlsSecondOrderApproxEq dwlsRandomTermA
  rw [← sum_eps_mul_eq_transpose_mulVec, ← sum_dotProduct_mul_eq_gram_mulVec J C₁,
    ← sum_dotProduct_mul_eq_gram_mulVec J C₂]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Result 1** (Section 2.1): Whenever $\mathbf{J}^T \mathbf{J}$ is invertible, the common
$O(\sigma)$ normal equation $(\mathbf{J}^T \mathbf{J}) C_1 = \mathbf{J}^T \epsilon$ of ML, QL, WLS,
and DWLS has unique solution $C_1 = (\mathbf{J}^T \mathbf{J})^{-1} \mathbf{J}^T \epsilon$, matching
the ordinary least squares estimator for design matrix $\mathbf{J}$. -/
theorem firstOrderCoeff_eq_olsFirstOrderStep {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J)) (ε : Fin n → ℝ) {C₁ : Fin p → ℝ}
    (hnorm : (Jᵀ * J) *ᵥ C₁ = Jᵀ *ᵥ ε) : C₁ = olsFirstOrderStep J ε := by
  unfold olsFirstOrderStep
  have hunit : IsUnit (Jᵀ * J).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  rw [← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- **Table 1 (Section 2.2)**: Whenever $\mathbf{J}^T \mathbf{J}$ is invertible, the
$O(\sigma^2)$ coefficient $C_2$ solving $(\mathbf{J}^T \mathbf{J}) C_2 = A_{\mathrm{method}}$ is
$C_2 = (\mathbf{J}^T \mathbf{J})^{-1} A_{\mathrm{method}}$. -/
theorem secondOrderCoeff_eq_inv_gram_mulVec {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J)) (A : Fin p → ℝ) {C₂ : Fin p → ℝ}
    (hnorm : (Jᵀ * J) *ᵥ C₂ = A) : C₂ = (Jᵀ * J)⁻¹ *ᵥ A := by
  have hunit : IsUnit (Jᵀ * J).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  rw [← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

end FirstAndSecondOrderCoefficients

section SecondOrderBiasesAndVariance
variable {n p : ℕ}

/-- Table 2 (Section 2.2) $O(\sigma^2)$ bias of Maximum Likelihood (ML). -/
noncomputable def mlSecondOrderBias (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (σ : ℝ) : Fin p → ℝ :=
  (σ ^ 2) • ((Jᵀ * J)⁻¹ *ᵥ fun k ↦
    -(∑ i : Fin n, (leverageWeight J i - (p : ℝ) / (n : ℝ)) * J i k) -
      (1 / 2 : ℝ) * ∑ i : Fin n, curvatureWeight J K i * J i k)
/-- Table 2 (Section 2.2) $O(\sigma^2)$ bias of Quasi-Likelihood (QL). -/
noncomputable def qlSecondOrderBias (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (σ : ℝ) : Fin p → ℝ :=
  (σ ^ 2) • ((Jᵀ * J)⁻¹ *ᵥ fun k ↦
    -(1 / 2 : ℝ) * ∑ i : Fin n, curvatureWeight J K i * J i k)
/-- Table 2 (Section 2.2) $O(\sigma^2)$ bias of Weighted Least Squares (WLS). -/
noncomputable def wlsSecondOrderBias (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (σ : ℝ) : Fin p → ℝ :=
  (σ ^ 2) • ((Jᵀ * J)⁻¹ *ᵥ fun k ↦
    (∑ i : Fin n, J i k) - (∑ i : Fin n, leverageWeight J i * J i k) -
      (1 / 2 : ℝ) * ∑ i : Fin n, curvatureWeight J K i * J i k)
/-- Table 2 (Section 2.2) $O(\sigma^2)$ bias of Data Weighted Least Squares (DWLS). -/
noncomputable def dwlsSecondOrderBias (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ) (σ : ℝ) : Fin p → ℝ :=
  (σ ^ 2) • ((Jᵀ * J)⁻¹ *ᵥ fun k ↦
    -2 * (∑ i : Fin n, J i k) + 2 * (∑ i : Fin n, leverageWeight J i * J i k) -
      (1 / 2 : ℝ) * ∑ i : Fin n, curvatureWeight J K i * J i k)

section Expectations
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Uncorrelated standardized error model: $E[\epsilon_i] = 0$, $E[\epsilon_i^2] = 1$,
and $E[\epsilon_i \epsilon_j] = 0$ for $i \ne j$. -/
structure IsStandardUncorrelatedError (ε : Fin n → Ω → ℝ) (P : Measure Ω) : Prop where
  integrable_error : ∀ i, Integrable (ε i) P
  integral_error_eq_zero : ∀ i, ∫ ω, ε i ω ∂P = 0
  integrable_mul : ∀ i j, Integrable (fun ω ↦ ε i ω * ε j ω) P
  integral_sq_eq_one : ∀ i, ∫ ω, ε i ω ^ 2 ∂P = 1
  integral_mul_eq_zero : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0

private lemma mulVec_apply_eq_sum {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (v : Fin k → ℝ) (i : Fin m) :
    (M *ᵥ v) i = ∑ j : Fin k, M i j * v j := by
  rw [Matrix.mulVec_apply]
  simp only [dotProduct, Matrix.row_apply]

private lemma dotProduct_eq_sum {k : ℕ} (u v : Fin k → ℝ) :
    dotProduct u v = ∑ j : Fin k, u j * v j := by
  simp only [dotProduct]

private lemma olsFirstOrderStep_apply (J : Matrix (Fin n) (Fin p) ℝ) (v : Fin n → ℝ)
    (m : Fin p) :
    olsFirstOrderStep J v m = ∑ a : Fin p, ∑ r : Fin n, (Jᵀ * J)⁻¹ m a * J r a * v r := by
  unfold olsFirstOrderStep
  rw [mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mulVec_apply_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.transpose_apply, mul_assoc]

/-- First-order OLS error term $C_1 = (\mathbf{J}^T\mathbf{J})^{-1}\mathbf{J}^T\epsilon$ has zero
expectation: $E[C_1] = 0$. -/
theorem integral_olsFirstOrderStep_eq_zero (J : Matrix (Fin n) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (k : Fin p) :
    ∫ ω, olsFirstOrderStep J (fun i ↦ ε i ω) k ∂P = 0 := by
  simp_rw [olsFirstOrderStep_apply]
  rw [integral_finset_sum' Finset.univ fun j _ ↦
    integrable_finset_sum' Finset.univ fun i _ ↦ (hε.integrable_error i).const_mul _]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_finset_sum' Finset.univ fun i _ ↦ (hε.integrable_error i).const_mul _]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, hε.integral_error_eq_zero i, mul_zero]

private lemma gram_isSymm (J : Matrix (Fin n) (Fin p) ℝ) : (Jᵀ * J).IsSymm := by
  ext a b; simp [Matrix.mul_apply, mul_comm]

/-- **Table 2 (Section 2.2) common variance**: When $\mathbf{J}^T\mathbf{J}$ is
invertible, $E[C_1 C_1^T] = (\mathbf{J}^T\mathbf{J})^{-1}$, so
$\mathrm{Var}(C_1 \sigma) = \sigma^2 (\mathbf{J}^T\mathbf{J})^{-1}$ for all four estimators. -/
theorem covariance_olsFirstOrderStep {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J))
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (j k : Fin p) :
    ∫ ω, olsFirstOrderStep J (fun i ↦ ε i ω) j * olsFirstOrderStep J (fun i ↦ ε i ω) k ∂P =
      (Jᵀ * J)⁻¹ j k := by
  set G := (Jᵀ * J)⁻¹
  have hG_symm : G.IsSymm := Matrix.IsSymm.inv (gram_isSymm J)
  have hunit : IsUnit (Jᵀ * J).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hexp (ω : Ω) :
      olsFirstOrderStep J (fun i ↦ ε i ω) j * olsFirstOrderStep J (fun i ↦ ε i ω) k =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n,
          ((G * Jᵀ) j i₁ * (G * Jᵀ) k i₂) * (ε i₁ ω * ε i₂ ω) := by
    rw [olsFirstOrderStep_apply, olsFirstOrderStep_apply]
    calc (∑ a : Fin p, ∑ i₁ : Fin n, G j a * J i₁ a * ε i₁ ω) *
          ∑ b : Fin p, ∑ i₂ : Fin n, G k b * J i₂ b * ε i₂ ω
        = ∑ a : Fin p, ∑ i₁ : Fin n, ∑ b : Fin p, ∑ i₂ : Fin n,
            (G j a * J i₁ a * ε i₁ ω) * (G k b * J i₂ b * ε i₂ ω) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ i₁ : Fin n, ∑ a : Fin p, ∑ b : Fin p, ∑ i₂ : Fin n,
            (G j a * J i₁ a * ε i₁ ω) * (G k b * J i₂ b * ε i₂ ω) :=
          Finset.sum_comm
      _ = ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ a : Fin p, ∑ b : Fin p,
            (G j a * J i₁ a * ε i₁ ω) * (G k b * J i₂ b * ε i₂ ω) := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          calc (∑ a : Fin p, ∑ b : Fin p, ∑ i₂ : Fin n,
                  (G j a * J i₁ a * ε i₁ ω) * (G k b * J i₂ b * ε i₂ ω))
              = ∑ b : Fin p, ∑ a : Fin p, ∑ i₂ : Fin n,
                  (G j a * J i₁ a * ε i₁ ω) * (G k b * J i₂ b * ε i₂ ω) := Finset.sum_comm
            _ = ∑ b : Fin p, ∑ i₂ : Fin n, ∑ a : Fin p,
                  (G j a * J i₁ a * ε i₁ ω) * (G k b * J i₂ b * ε i₂ ω) :=
                Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
            _ = ∑ i₂ : Fin n, ∑ b : Fin p, ∑ a : Fin p,
                  (G j a * J i₁ a * ε i₁ ω) * (G k b * J i₂ b * ε i₂ ω) := Finset.sum_comm
            _ = ∑ i₂ : Fin n, ∑ a : Fin p, ∑ b : Fin p,
                  (G j a * J i₁ a * ε i₁ ω) * (G k b * J i₂ b * ε i₂ ω) :=
                Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_comm
      _ = ∑ i₁ : Fin n, ∑ i₂ : Fin n,
            ((G * Jᵀ) j i₁ * (G * Jᵀ) k i₂) * (ε i₁ ω * ε i₂ ω) := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finset_sum' Finset.univ fun i₁ _ ↦
    integrable_finset_sum' Finset.univ fun i₂ _ ↦ (hε.integrable_mul i₁ i₂).const_mul _]
  have hdiag :
      ∑ i₁ : Fin n, ∫ ω, ∑ i₂ : Fin n,
          ((G * Jᵀ) j i₁ * (G * Jᵀ) k i₂) * (ε i₁ ω * ε i₂ ω) ∂P =
        ∑ i : Fin n, (G * Jᵀ) j i * (G * Jᵀ) k i := by
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [integral_finset_sum' Finset.univ fun i₂ _ ↦ (hε.integrable_mul i₁ i₂).const_mul _]
    rw [Finset.sum_eq_single i₁]
    · rw [integral_const_mul]
      have hsq : (fun ω ↦ ε i₁ ω * ε i₁ ω) = fun ω ↦ ε i₁ ω ^ 2 := by ext ω; ring
      rw [hsq, hε.integral_sq_eq_one i₁, mul_one]
    · intro i₂ _ hne
      rw [integral_const_mul, hε.integral_mul_eq_zero i₁ i₂ hne.symm, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i₁)).elim
  rw [hdiag]
  have hprod : (G * Jᵀ) * ((G * Jᵀ)ᵀ) = G := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hG_symm.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc G Jᵀ J, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  calc ∑ i : Fin n, (G * Jᵀ) j i * (G * Jᵀ) k i
      = ((G * Jᵀ) * (G * Jᵀ)ᵀ) j k := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
    _ = G j k := by rw [hprod]

private lemma integrable_ols_mul_error (J : Matrix (Fin n) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (i : Fin n) (m : Fin p) :
    Integrable (fun ω ↦ olsFirstOrderStep J (fun r ↦ ε r ω) m * ε i ω) P := by
  have hexp (ω : Ω) :
      olsFirstOrderStep J (fun r ↦ ε r ω) m * ε i ω =
        ∑ a : Fin p, ∑ r : Fin n, ((Jᵀ * J)⁻¹ m a * J r a) * (ε r ω * ε i ω) := by
    rw [olsFirstOrderStep_apply]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hexp]
  exact integrable_finset_sum' Finset.univ fun a _ ↦
    integrable_finset_sum' Finset.univ fun r _ ↦ (hε.integrable_mul r i).const_mul _

/-- Expectation of `C₁ m * ε i` under uncorrelated standardized errors is
`((Jᵀ * J)⁻¹ *ᵥ J i) m`. -/
theorem integral_ols_mul_error (J : Matrix (Fin n) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (i : Fin n) (m : Fin p) :
    ∫ ω, olsFirstOrderStep J (fun r ↦ ε r ω) m * ε i ω ∂P = ((Jᵀ * J)⁻¹ *ᵥ J i) m := by
  have hexp (ω : Ω) :
      olsFirstOrderStep J (fun r ↦ ε r ω) m * ε i ω =
        ∑ a : Fin p, ∑ r : Fin n, ((Jᵀ * J)⁻¹ m a * J r a) * (ε r ω * ε i ω) := by
    rw [olsFirstOrderStep_apply]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finset_sum' Finset.univ fun a _ ↦
    integrable_finset_sum' Finset.univ fun r _ ↦ (hε.integrable_mul r i).const_mul _]
  rw [mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finset_sum' Finset.univ fun r _ ↦ (hε.integrable_mul r i).const_mul _,
    Finset.sum_eq_single i]
  · rw [integral_const_mul]
    have hsq : (fun ω ↦ ε i ω * ε i ω) = fun ω ↦ ε i ω ^ 2 := by ext ω; ring
    rw [hsq, hε.integral_sq_eq_one i, mul_one]
  · intro r _ hne
    rw [integral_const_mul, hε.integral_mul_eq_zero r i hne, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma integrable_ols_mul_ols (J : Matrix (Fin n) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (a b : Fin p) :
    Integrable (fun ω ↦ olsFirstOrderStep J (fun r ↦ ε r ω) a *
      olsFirstOrderStep J (fun r ↦ ε r ω) b) P := by
  have hexp (ω : Ω) :
      olsFirstOrderStep J (fun r ↦ ε r ω) a * olsFirstOrderStep J (fun r ↦ ε r ω) b =
        ∑ x : Fin p, ∑ r₁ : Fin n, ∑ y : Fin p, ∑ r₂ : Fin n,
          ((Jᵀ * J)⁻¹ a x * J r₁ x * (Jᵀ * J)⁻¹ b y * J r₂ y) * (ε r₁ ω * ε r₂ ω) := by
    rw [olsFirstOrderStep_apply, olsFirstOrderStep_apply]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ ↦ by ring
  simp_rw [hexp]
  exact integrable_finset_sum' Finset.univ fun x _ ↦
    integrable_finset_sum' Finset.univ fun r₁ _ ↦
      integrable_finset_sum' Finset.univ fun y _ ↦
        integrable_finset_sum' Finset.univ fun r₂ _ ↦
          (hε.integrable_mul r₁ r₂).const_mul _

private lemma integral_KC_mul_error (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (i : Fin n) (k : Fin p) :
    ∫ ω, (K i *ᵥ olsFirstOrderStep J (fun r ↦ ε r ω)) k * ε i ω ∂P =
      (K i *ᵥ ((Jᵀ * J)⁻¹ *ᵥ J i)) k := by
  have hexp (ω : Ω) :
      (K i *ᵥ olsFirstOrderStep J (fun r ↦ ε r ω)) k * ε i ω =
        ∑ m : Fin p, K i k m * (olsFirstOrderStep J (fun r ↦ ε r ω) m * ε i ω) := by
    rw [mulVec_apply_eq_sum]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finset_sum' Finset.univ fun m _ ↦ (integrable_ols_mul_error J hε i m).const_mul _]
  rw [mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul, integral_ols_mul_error J hε i m]

private lemma bilinear_ols_expand (J : Matrix (Fin n) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (v : Fin n → ℝ) (c : ℝ) :
    dotProduct (olsFirstOrderStep J v) (M *ᵥ olsFirstOrderStep J v) * c =
      ∑ a : Fin p, ∑ b : Fin p, (M a b * c) *
        (olsFirstOrderStep J v a * olsFirstOrderStep J v b) := by
  rw [dotProduct_eq_sum]
  simp_rw [mulVec_apply_eq_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma integral_dot_KC {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J))
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (i : Fin n) (k : Fin p) :
    ∫ ω, dotProduct (olsFirstOrderStep J (fun r ↦ ε r ω)) (J i) *
        (K i *ᵥ olsFirstOrderStep J (fun r ↦ ε r ω)) k ∂P =
      (K i *ᵥ ((Jᵀ * J)⁻¹ *ᵥ J i)) k := by
  have hexp (ω : Ω) :
      dotProduct (olsFirstOrderStep J (fun r ↦ ε r ω)) (J i) *
          (K i *ᵥ olsFirstOrderStep J (fun r ↦ ε r ω)) k =
        ∑ b : Fin p, ∑ a : Fin p, (J i a * K i k b) *
          (olsFirstOrderStep J (fun r ↦ ε r ω) a * olsFirstOrderStep J (fun r ↦ ε r ω) b) := by
    rw [dotProduct_eq_sum, mulVec_apply_eq_sum]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finset_sum' Finset.univ fun b _ ↦
    integrable_finset_sum' Finset.univ fun a _ ↦ (integrable_ols_mul_ols J hε a b).const_mul _]
  have hG_symm : (Jᵀ * J)⁻¹.IsSymm := Matrix.IsSymm.inv (gram_isSymm J)
  calc ∑ b : Fin p, ∫ ω, ∑ a : Fin p, (J i a * K i k b) *
          (olsFirstOrderStep J (fun r ↦ ε r ω) a * olsFirstOrderStep J (fun r ↦ ε r ω) b) ∂P
      = ∑ b : Fin p, ∑ a : Fin p, (J i a * K i k b) * (Jᵀ * J)⁻¹ a b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [integral_finset_sum' Finset.univ fun a _ ↦
          (integrable_ols_mul_ols J hε a b).const_mul _]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_const_mul, covariance_olsFirstOrderStep hJ hε a b]
    _ = (K i *ᵥ ((Jᵀ * J)⁻¹ *ᵥ J i)) k := by
        rw [mulVec_apply_eq_sum]
        simp_rw [mulVec_apply_eq_sum]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hG_symm.apply a b]; ring

private lemma integral_JJ_mul_error (J : Matrix (Fin n) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (i : Fin n) (k : Fin p) :
    ∫ ω, J i k * dotProduct (J i) (olsFirstOrderStep J (fun r ↦ ε r ω)) * ε i ω ∂P =
      leverageWeight J i * J i k := by
  have hexp (ω : Ω) :
      J i k * dotProduct (J i) (olsFirstOrderStep J (fun r ↦ ε r ω)) * ε i ω =
        ∑ a : Fin p, (J i k * J i a) * (olsFirstOrderStep J (fun r ↦ ε r ω) a * ε i ω) := by
    rw [dotProduct_eq_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finset_sum' Finset.univ fun a _ ↦ (integrable_ols_mul_error J hε i a).const_mul _]
  rw [leverageWeight_eq_quadratic, dotProduct_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul, integral_ols_mul_error J hε i a]
  ring

private lemma integral_dot_sq_J {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J))
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (i : Fin n) (k : Fin p) :
    ∫ ω, dotProduct (olsFirstOrderStep J (fun r ↦ ε r ω)) (J i) ^ 2 * J i k ∂P =
      leverageWeight J i * J i k := by
  have hexp (ω : Ω) :
      dotProduct (olsFirstOrderStep J (fun r ↦ ε r ω)) (J i) ^ 2 * J i k =
        ∑ a : Fin p, ∑ b : Fin p, (J i a * J i b * J i k) *
          (olsFirstOrderStep J (fun r ↦ ε r ω) a * olsFirstOrderStep J (fun r ↦ ε r ω) b) := by
    rw [sq, dotProduct_eq_sum]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finset_sum' Finset.univ fun a _ ↦
    integrable_finset_sum' Finset.univ fun b _ ↦ (integrable_ols_mul_ols J hε a b).const_mul _]
  rw [leverageWeight_eq_quadratic, dotProduct_eq_sum]
  simp_rw [mulVec_apply_eq_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finset_sum' Finset.univ fun b _ ↦ (integrable_ols_mul_ols J hε a b).const_mul _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul, covariance_olsFirstOrderStep hJ hε a b]
  ring

private lemma integral_quad_K {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J))
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (i : Fin n) (k : Fin p) :
    ∫ ω, dotProduct (olsFirstOrderStep J (fun r ↦ ε r ω))
        (K i *ᵥ olsFirstOrderStep J (fun r ↦ ε r ω)) * J i k ∂P =
      curvatureWeight J K i * J i k := by
  simp_rw [bilinear_ols_expand]
  rw [integral_finset_sum' Finset.univ fun a _ ↦
    integrable_finset_sum' Finset.univ fun b _ ↦ (integrable_ols_mul_ols J hε a b).const_mul _]
  rw [curvatureWeight_eq_sum]
  have hG_symm : (Jᵀ * J)⁻¹.IsSymm := Matrix.IsSymm.inv (gram_isSymm J)
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finset_sum' Finset.univ fun b _ ↦ (integrable_ols_mul_ols J hε a b).const_mul _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul, covariance_olsFirstOrderStep hJ hε a b, hG_symm.apply a b]
  ring

private lemma integrable_KC_mul_error (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (i : Fin n) (k : Fin p) :
    Integrable (fun ω ↦ (K i *ᵥ olsFirstOrderStep J (fun r ↦ ε r ω)) k * ε i ω) P := by
  simp_rw [mulVec_apply_eq_sum, Finset.sum_mul, mul_assoc]
  exact integrable_finset_sum' Finset.univ fun m _ ↦ (integrable_ols_mul_error J hε i m).const_mul _

private lemma integrable_JJ_mul_error (J : Matrix (Fin n) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (i : Fin n) (k : Fin p) :
    Integrable (fun ω ↦
      J i k * dotProduct (J i) (olsFirstOrderStep J (fun r ↦ ε r ω)) * ε i ω) P := by
  simp_rw [dotProduct_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact integrable_finset_sum' Finset.univ fun a _ ↦
    ((integrable_ols_mul_error J hε i a).const_mul _).const_mul _

private lemma integrable_dot_KC (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (i : Fin n) (k : Fin p) :
    Integrable (fun ω ↦ dotProduct (olsFirstOrderStep J (fun r ↦ ε r ω)) (J i) *
      (K i *ᵥ olsFirstOrderStep J (fun r ↦ ε r ω)) k) P := by
  have hexp (ω : Ω) :
      dotProduct (olsFirstOrderStep J (fun r ↦ ε r ω)) (J i) *
          (K i *ᵥ olsFirstOrderStep J (fun r ↦ ε r ω)) k =
        ∑ b : Fin p, ∑ a : Fin p, (J i a * K i k b) *
          (olsFirstOrderStep J (fun r ↦ ε r ω) a * olsFirstOrderStep J (fun r ↦ ε r ω) b) := by
    rw [dotProduct_eq_sum, mulVec_apply_eq_sum]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hexp]
  exact integrable_finset_sum' Finset.univ fun b _ ↦
    integrable_finset_sum' Finset.univ fun a _ ↦ (integrable_ols_mul_ols J hε a b).const_mul _

private lemma integrable_dot_sq_J (J : Matrix (Fin n) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (i : Fin n) (k : Fin p) :
    Integrable (fun ω ↦ dotProduct (olsFirstOrderStep J (fun r ↦ ε r ω)) (J i) ^ 2 * J i k) P := by
  have hexp (ω : Ω) :
      dotProduct (olsFirstOrderStep J (fun r ↦ ε r ω)) (J i) ^ 2 * J i k =
        ∑ a : Fin p, ∑ b : Fin p, (J i a * J i b * J i k) *
          (olsFirstOrderStep J (fun r ↦ ε r ω) a * olsFirstOrderStep J (fun r ↦ ε r ω) b) := by
    rw [sq, dotProduct_eq_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hexp]
  exact integrable_finset_sum' Finset.univ fun a _ ↦
    integrable_finset_sum' Finset.univ fun b _ ↦ (integrable_ols_mul_ols J hε a b).const_mul _

private lemma integrable_quad_K (J : Matrix (Fin n) (Fin p) ℝ)
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (i : Fin n) (k : Fin p) :
    Integrable (fun ω ↦ dotProduct (olsFirstOrderStep J (fun r ↦ ε r ω))
      (K i *ᵥ olsFirstOrderStep J (fun r ↦ ε r ω)) * J i k) P := by
  simp_rw [bilinear_ols_expand]
  exact integrable_finset_sum' Finset.univ fun a _ ↦
    integrable_finset_sum' Finset.univ fun b _ ↦ (integrable_ols_mul_ols J hε a b).const_mul _

private lemma integrable_eps_sq_J (J : Matrix (Fin n) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (i : Fin n) (k : Fin p) :
    Integrable (fun ω ↦ ε i ω ^ 2 * J i k) P := by
  have hsq : (fun ω ↦ ε i ω ^ 2 * J i k) = fun ω ↦ J i k * (ε i ω * ε i ω) := by ext ω; ring
  rw [hsq]
  exact (hε.integrable_mul i i).const_mul _

private lemma integral_eps_sq_J (J : Matrix (Fin n) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (i : Fin n) (k : Fin p) :
    ∫ ω, ε i ω ^ 2 * J i k ∂P = J i k := by
  rw [integral_mul_const, hε.integral_sq_eq_one i, one_mul]

/-- Expectation of `qlRandomTermA` matches Table 2 (Section 2.2):
$E[A_{\mathrm{QL}}] = -\frac{1}{2}\sum_{i=1}^n w_{2,i} J_i$. -/
theorem integral_qlRandomTermA {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J))
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (k : Fin p) :
    ∫ ω, qlRandomTermA J K (fun i ↦ ε i ω) (olsFirstOrderStep J (fun i ↦ ε i ω)) k ∂P =
      -(1 / 2 : ℝ) * ∑ i : Fin n, curvatureWeight J K i * J i k := by
  have h1 := integrable_finset_sum' Finset.univ fun i _ ↦ integrable_KC_mul_error J K hε i k
  have h2 :=
    (integrable_finset_sum' Finset.univ fun i _ ↦ integrable_JJ_mul_error J hε i k).const_mul 2
  have h3 := integrable_finset_sum' Finset.univ fun i _ ↦ integrable_dot_KC J K hε i k
  have h4 :=
    (integrable_finset_sum' Finset.univ fun i _ ↦ integrable_dot_sq_J J hε i k).const_mul 2
  have h5 :=
    (integrable_finset_sum' Finset.univ fun i _ ↦ integrable_quad_K J K hε i k).const_mul (1 / 2)
  have h12 : Integrable (fun ω ↦
      (∑ i, (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k * ε i ω) -
        (2 * ∑ i, J i k * dotProduct (J i) (olsFirstOrderStep J fun r ↦ ε r ω) * ε i ω)) P :=
    h1.sub h2
  have h123 : Integrable (fun ω ↦
      (∑ i, (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k * ε i ω) -
        (2 * ∑ i, J i k * dotProduct (J i) (olsFirstOrderStep J fun r ↦ ε r ω) * ε i ω) -
        (∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) *
          (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k)) P :=
    h12.sub h3
  have h1234 : Integrable (fun ω ↦
      (∑ i, (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k * ε i ω) -
        (2 * ∑ i, J i k * dotProduct (J i) (olsFirstOrderStep J fun r ↦ ε r ω) * ε i ω) -
        (∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) *
          (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) +
        (2 * ∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2 * J i k)) P :=
    h123.add h4
  change ∫ ω,
      ((∑ i, (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k * ε i ω) -
        (2 * ∑ i, J i k * dotProduct (J i) (olsFirstOrderStep J fun r ↦ ε r ω) * ε i ω) -
        (∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) *
          (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) +
        (2 * ∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2 * J i k) -
        ((1 / 2 : ℝ) * ∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω)
          (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) * J i k)) ∂P = _
  rw [integral_sub h1234 h5, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finset_sum' Finset.univ fun i _ ↦ integrable_KC_mul_error J K hε i k,
    integral_finset_sum' Finset.univ fun i _ ↦ integrable_JJ_mul_error J hε i k,
    integral_finset_sum' Finset.univ fun i _ ↦ integrable_dot_KC J K hε i k,
    integral_finset_sum' Finset.univ fun i _ ↦ integrable_dot_sq_J J hε i k,
    integral_finset_sum' Finset.univ fun i _ ↦ integrable_quad_K J K hε i k]
  simp_rw [integral_KC_mul_error J K hε, integral_JJ_mul_error J hε,
    integral_dot_KC hJ K hε, integral_dot_sq_J hJ hε,
    integral_quad_K hJ K hε]
  ring

/-- Expectation of `wlsRandomTermA` matches Table 2 (Section 2.2):
$E[A_{\mathrm{WLS}}] = \sum_{i=1}^n J_i - \sum_{i=1}^n w_{1,i} J_i
- \frac{1}{2}\sum_{i=1}^n w_{2,i} J_i$. -/
theorem integral_wlsRandomTermA {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J))
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (k : Fin p) :
    ∫ ω, wlsRandomTermA J K (fun i ↦ ε i ω) (olsFirstOrderStep J (fun i ↦ ε i ω)) k ∂P =
      (∑ i : Fin n, J i k) - (∑ i : Fin n, leverageWeight J i * J i k) -
        (1 / 2 : ℝ) * ∑ i : Fin n, curvatureWeight J K i * J i k := by
  have h1_int (i : Fin n) :
      Integrable (fun ω ↦ ε i ω * (K i *ᵥ olsFirstOrderStep J (fun r ↦ ε r ω)) k) P := by
    simpa only [mul_comm] using integrable_KC_mul_error J K hε i k
  have h1 := integrable_finset_sum' Finset.univ fun i _ ↦ h1_int i
  have h2 :=
    (integrable_finset_sum' Finset.univ fun i _ ↦ integrable_JJ_mul_error J hε i k).const_mul 4
  have h3 := integrable_finset_sum' Finset.univ fun i _ ↦ integrable_dot_KC J K hε i k
  have h4 :=
    (integrable_finset_sum' Finset.univ fun i _ ↦ integrable_dot_sq_J J hε i k).const_mul 3
  have h5 :=
    (integrable_finset_sum' Finset.univ fun i _ ↦ integrable_quad_K J K hε i k).const_mul (1 / 2)
  have h6 := integrable_finset_sum' Finset.univ fun i _ ↦ integrable_eps_sq_J J hε i k
  have h12 : Integrable (fun ω ↦
      (∑ i, ε i ω * (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) -
        (4 * ∑ i, J i k * dotProduct (J i) (olsFirstOrderStep J fun r ↦ ε r ω) * ε i ω)) P :=
    h1.sub h2
  have h123 : Integrable (fun ω ↦
      (∑ i, ε i ω * (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) -
        (4 * ∑ i, J i k * dotProduct (J i) (olsFirstOrderStep J fun r ↦ ε r ω) * ε i ω) -
        (∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) *
          (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k)) P :=
    h12.sub h3
  have h1234 : Integrable (fun ω ↦
      (∑ i, ε i ω * (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) -
        (4 * ∑ i, J i k * dotProduct (J i) (olsFirstOrderStep J fun r ↦ ε r ω) * ε i ω) -
        (∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) *
          (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) +
        (3 * ∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2 * J i k)) P :=
    h123.add h4
  have h12345 : Integrable (fun ω ↦
      (∑ i, ε i ω * (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) -
        (4 * ∑ i, J i k * dotProduct (J i) (olsFirstOrderStep J fun r ↦ ε r ω) * ε i ω) -
        (∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) *
          (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) +
        (3 * ∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2 * J i k) -
        ((1 / 2 : ℝ) * ∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω)
          (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) * J i k)) P :=
    h1234.sub h5
  change ∫ ω,
      ((∑ i, ε i ω * (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) -
        (4 * ∑ i, J i k * dotProduct (J i) (olsFirstOrderStep J fun r ↦ ε r ω) * ε i ω) -
        (∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) *
          (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) +
        (3 * ∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2 * J i k) -
        ((1 / 2 : ℝ) * ∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω)
          (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) * J i k) +
        (∑ i, ε i ω ^ 2 * J i k)) ∂P = _
  rw [integral_add h12345 h6, integral_sub h1234 h5, integral_add h123 h4, integral_sub h12 h3,
    integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finset_sum' Finset.univ fun i _ ↦ h1_int i,
    integral_finset_sum' Finset.univ fun i _ ↦ integrable_JJ_mul_error J hε i k,
    integral_finset_sum' Finset.univ fun i _ ↦ integrable_dot_KC J K hε i k,
    integral_finset_sum' Finset.univ fun i _ ↦ integrable_dot_sq_J J hε i k,
    integral_finset_sum' Finset.univ fun i _ ↦ integrable_quad_K J K hε i k,
    integral_finset_sum' Finset.univ fun i _ ↦ integrable_eps_sq_J J hε i k]
  have h1_eval (i : Fin n) :
      ∫ ω, ε i ω * (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k ∂P =
        (K i *ᵥ ((Jᵀ * J)⁻¹ *ᵥ J i)) k := by
    simp_rw [mul_comm (ε i _)]
    exact integral_KC_mul_error J K hε i k
  simp_rw [h1_eval, integral_JJ_mul_error J hε, integral_dot_KC hJ K hε,
    integral_dot_sq_J hJ hε, integral_quad_K hJ K hε, integral_eps_sq_J J hε]
  ring

/-- Expectation of `mlRandomTermA` matches Table 2 (Section 2.2):
$E[A_{\mathrm{ML}}] = -\sum_{i=1}^n \left(w_{1,i} - \frac{p}{n}\right) J_i
- \frac{1}{2}\sum_{i=1}^n w_{2,i} J_i$. -/
theorem integral_mlRandomTermA {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J))
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (k : Fin p) :
    ∫ ω, mlRandomTermA J K (fun i ↦ ε i ω) (olsFirstOrderStep J (fun i ↦ ε i ω)) k ∂P =
      -(∑ i : Fin n, (leverageWeight J i - (p : ℝ) / (n : ℝ)) * J i k) -
        (1 / 2 : ℝ) * ∑ i : Fin n, curvatureWeight J K i * J i k := by
  have h_decomp (ω : Ω) :
      mlRandomTermA J K (fun i ↦ ε i ω) (olsFirstOrderStep J (fun i ↦ ε i ω)) k =
        (-(1 / (n : ℝ)) * ∑ i : Fin n, J i k) *
          (∑ i : Fin n,
            (ε i ω ^ 2 - 2 * ε i ω * dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) +
              dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2)) +
          wlsRandomTermA J K (fun i ↦ ε i ω) (olsFirstOrderStep J (fun i ↦ ε i ω)) k := by
    unfold mlRandomTermA wlsRandomTermA
    simp only [mul_comm (ε _ ω) ((K _ *ᵥ _) k)]
    ring
  have h_term_int (i : Fin n) :
      Integrable (fun ω ↦ ε i ω ^ 2 -
        2 * ε i ω * dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) +
        dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2) P := by
    have h_sq : Integrable (fun ω ↦ ε i ω ^ 2) P := by
      have : (fun ω ↦ ε i ω ^ 2) = fun ω ↦ ε i ω * ε i ω := by ext ω; ring
      rw [this]; exact hε.integrable_mul i i
    have h_mid :
        Integrable
          (fun ω ↦ 2 * ε i ω * dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i)) P := by
      have hexp (ω : Ω) :
          2 * ε i ω * dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) =
            ∑ a : Fin p, (2 * J i a) * (olsFirstOrderStep J (fun r ↦ ε r ω) a * ε i ω) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      simp_rw [hexp]
      exact integrable_finset_sum' Finset.univ fun a _ ↦
        (integrable_ols_mul_error J hε i a).const_mul _
    have h_quad :
        Integrable (fun ω ↦ dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2) P := by
      have hexp (ω : Ω) :
          dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2 =
            ∑ a : Fin p, ∑ b : Fin p, (J i a * J i b) *
              (olsFirstOrderStep J (fun r ↦ ε r ω) a * olsFirstOrderStep J (fun r ↦ ε r ω) b) := by
        simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hexp]
      exact integrable_finset_sum' Finset.univ fun a _ ↦
        integrable_finset_sum' Finset.univ fun b _ ↦ (integrable_ols_mul_ols J hε a b).const_mul _
    exact (h_sq.sub h_mid).add h_quad
  have h_wls_int :
      Integrable (fun ω ↦
        wlsRandomTermA J K (fun i ↦ ε i ω) (olsFirstOrderStep J fun i ↦ ε i ω) k) P := by
    have h1_int (i : Fin n) :
        Integrable (fun ω ↦ ε i ω * (K i *ᵥ olsFirstOrderStep J (fun r ↦ ε r ω)) k) P := by
      simpa only [mul_comm] using integrable_KC_mul_error J K hε i k
    have h1 := integrable_finset_sum' Finset.univ fun i _ ↦ h1_int i
    have h2 :=
      (integrable_finset_sum' Finset.univ fun i _ ↦ integrable_JJ_mul_error J hε i k).const_mul 4
    have h3 := integrable_finset_sum' Finset.univ fun i _ ↦ integrable_dot_KC J K hε i k
    have h4 :=
      (integrable_finset_sum' Finset.univ fun i _ ↦ integrable_dot_sq_J J hε i k).const_mul 3
    have h5 :=
      (integrable_finset_sum' Finset.univ fun i _ ↦ integrable_quad_K J K hε i k).const_mul (1 / 2)
    have h6 := integrable_finset_sum' Finset.univ fun i _ ↦ integrable_eps_sq_J J hε i k
    exact (((h1.sub h2).sub h3).add h4).sub h5 |>.add h6
  have h_sum_int :=
    (integrable_finset_sum' Finset.univ fun i _ ↦ h_term_int i).const_mul
      (-(1 / (n : ℝ)) * ∑ i : Fin n, J i k)
  simp_rw [h_decomp]
  rw [integral_add h_sum_int h_wls_int, integral_const_mul,
    integral_finset_sum' Finset.univ fun i _ ↦ h_term_int i,
    integral_wlsRandomTermA hJ K hε k]
  have h_rss :
      ∑ i : Fin n, ∫ ω, (ε i ω ^ 2 -
        2 * ε i ω * dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) +
        dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2) ∂P =
      (n : ℝ) - (p : ℝ) := by
    have h_each (i : Fin n) :
        ∫ ω, (ε i ω ^ 2 -
          2 * ε i ω * dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) +
          dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2) ∂P =
        1 - leverageWeight J i := by
      have h_sq : Integrable (fun ω ↦ ε i ω ^ 2) P := by
        have : (fun ω ↦ ε i ω ^ 2) = fun ω ↦ ε i ω * ε i ω := by ext ω; ring
        rw [this]; exact hε.integrable_mul i i
      have h_mid :
          Integrable
            (fun ω ↦ 2 * ε i ω * dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i)) P := by
        have hexp (ω : Ω) :
            2 * ε i ω * dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) =
              ∑ a : Fin p, (2 * J i a) * (olsFirstOrderStep J (fun r ↦ ε r ω) a * ε i ω) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
        simp_rw [hexp]
        exact integrable_finset_sum' Finset.univ fun a _ ↦
          (integrable_ols_mul_error J hε i a).const_mul _
      have h_quad :
          Integrable (fun ω ↦ dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2) P := by
        have hexp (ω : Ω) :
            dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2 =
              ∑ a : Fin p, ∑ b : Fin p, (J i a * J i b) *
                (olsFirstOrderStep J (fun r ↦ ε r ω) a *
                  olsFirstOrderStep J (fun r ↦ ε r ω) b) := by
          simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hexp]
        exact integrable_finset_sum' Finset.univ fun a _ ↦
          integrable_finset_sum' Finset.univ fun b _ ↦ (integrable_ols_mul_ols J hε a b).const_mul _
      have h_sub :
          Integrable (fun ω ↦
            ε i ω ^ 2 - 2 * ε i ω * dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i)) P :=
        h_sq.sub h_mid
      rw [integral_add h_sub h_quad, integral_sub h_sq h_mid, hε.integral_sq_eq_one i]
      have h_mid_eq :
          ∫ ω, 2 * ε i ω * dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ∂P =
            2 * leverageWeight J i := by
        have hexp (ω : Ω) :
            2 * ε i ω * dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) =
              ∑ a : Fin p, (2 * J i a) * (olsFirstOrderStep J (fun r ↦ ε r ω) a * ε i ω) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
        simp_rw [hexp]
        rw [integral_finset_sum' Finset.univ fun a _ ↦
            (integrable_ols_mul_error J hε i a).const_mul _,
          leverageWeight_eq_quadratic]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_const_mul, integral_ols_mul_error J hε i a]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      have h_quad_eq :
          ∫ ω, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2 ∂P =
            leverageWeight J i := by
        have hexp (ω : Ω) :
            dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) ^ 2 =
              ∑ a : Fin p, ∑ b : Fin p, (J i a * J i b) *
                (olsFirstOrderStep J (fun r ↦ ε r ω) a *
                  olsFirstOrderStep J (fun r ↦ ε r ω) b) := by
          simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hexp]
        rw [integral_finset_sum' Finset.univ fun a _ ↦
          integrable_finset_sum' Finset.univ fun b _ ↦
            (integrable_ols_mul_ols J hε a b).const_mul _,
          leverageWeight_eq_quadratic]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_finset_sum' Finset.univ fun b _ ↦
          (integrable_ols_mul_ols J hε a b).const_mul _]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [integral_const_mul, covariance_olsFirstOrderStep hJ hε a b]
        ring
      rw [h_mid_eq, h_quad_eq]
      ring
    simp_rw [h_each, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sum_leverageWeight_eq_card hJ]
  rw [h_rss]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpn :
        (-(1 / (n : ℝ)) * ∑ i : Fin n, J i k) * ((n : ℝ) - (p : ℝ)) =
          -(∑ i : Fin n, J i k) + ∑ i : Fin n, ((p : ℝ) / (n : ℝ)) * J i k := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hn_ne]
      ring
    rw [hpn]
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    ring

/-- Expectation of `dwlsRandomTermA` matches Table 2 (Section 2.2):
$E[A_{\mathrm{DWLS}}] = -2\sum_{i=1}^n J_i + 2\sum_{i=1}^n w_{1,i} J_i
- \frac{1}{2}\sum_{i=1}^n w_{2,i} J_i$. -/
theorem integral_dwlsRandomTermA {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J))
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (k : Fin p) :
    ∫ ω, dwlsRandomTermA J K (fun i ↦ ε i ω) (olsFirstOrderStep J (fun i ↦ ε i ω)) k ∂P =
      -2 * (∑ i : Fin n, J i k) + 2 * (∑ i : Fin n, leverageWeight J i * J i k) -
        (1 / 2 : ℝ) * ∑ i : Fin n, curvatureWeight J K i * J i k := by
  have h1_int (i : Fin n) :
      Integrable (fun ω ↦ ε i ω * (K i *ᵥ olsFirstOrderStep J (fun r ↦ ε r ω)) k) P := by
    simpa only [mul_comm] using integrable_KC_mul_error J K hε i k
  have h4_int (i : Fin n) :
      Integrable
        (fun ω ↦ ε i ω * dotProduct (olsFirstOrderStep J (fun r ↦ ε r ω)) (J i) * J i k) P := by
    have heq :
        (fun ω ↦ ε i ω * dotProduct (olsFirstOrderStep J (fun r ↦ ε r ω)) (J i) * J i k) =
          fun ω ↦ J i k * dotProduct (J i) (olsFirstOrderStep J (fun r ↦ ε r ω)) * ε i ω := by
      ext ω; rw [dotProduct_comm]; ring
    rw [heq]; exact integrable_JJ_mul_error J hε i k
  have h1 := integrable_finset_sum' Finset.univ fun i _ ↦ h1_int i
  have h2 := (integrable_finset_sum' Finset.univ fun i _ ↦ integrable_eps_sq_J J hε i k).const_mul 2
  have h3 := integrable_finset_sum' Finset.univ fun i _ ↦ integrable_dot_KC J K hε i k
  have h4 := (integrable_finset_sum' Finset.univ fun i _ ↦ h4_int i).const_mul 2
  have h5 :=
    (integrable_finset_sum' Finset.univ fun i _ ↦ integrable_quad_K J K hε i k).const_mul (1 / 2)
  have h12 : Integrable (fun ω ↦
      (∑ i, ε i ω * (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) -
        (2 * ∑ i, ε i ω ^ 2 * J i k)) P :=
    h1.sub h2
  have h123 : Integrable (fun ω ↦
      (∑ i, ε i ω * (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) -
        (2 * ∑ i, ε i ω ^ 2 * J i k) -
        (∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) *
          (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k)) P :=
    h12.sub h3
  have h1234 : Integrable (fun ω ↦
      (∑ i, ε i ω * (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) -
        (2 * ∑ i, ε i ω ^ 2 * J i k) -
        (∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) *
          (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) +
        (2 * ∑ i, ε i ω * dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) * J i k)) P :=
    h123.add h4
  change ∫ ω,
      ((∑ i, ε i ω * (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) -
        (2 * ∑ i, ε i ω ^ 2 * J i k) -
        (∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) *
          (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k) +
        (2 * ∑ i, ε i ω * dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) * J i k) -
        ((1 / 2 : ℝ) * ∑ i, dotProduct (olsFirstOrderStep J fun r ↦ ε r ω)
          (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) * J i k)) ∂P = _
  rw [integral_sub h1234 h5, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finset_sum' Finset.univ fun i _ ↦ h1_int i,
    integral_finset_sum' Finset.univ fun i _ ↦ integrable_eps_sq_J J hε i k,
    integral_finset_sum' Finset.univ fun i _ ↦ integrable_dot_KC J K hε i k,
    integral_finset_sum' Finset.univ fun i _ ↦ h4_int i,
    integral_finset_sum' Finset.univ fun i _ ↦ integrable_quad_K J K hε i k]
  have h1_eval (i : Fin n) :
      ∫ ω, ε i ω * (K i *ᵥ olsFirstOrderStep J fun r ↦ ε r ω) k ∂P =
        (K i *ᵥ ((Jᵀ * J)⁻¹ *ᵥ J i)) k := by
    simp_rw [mul_comm (ε i _)]
    exact integral_KC_mul_error J K hε i k
  have h4_eval (i : Fin n) :
      ∫ ω, ε i ω * dotProduct (olsFirstOrderStep J fun r ↦ ε r ω) (J i) * J i k ∂P =
        leverageWeight J i * J i k := by
    have heq :
        (fun ω ↦ ε i ω * dotProduct (olsFirstOrderStep J (fun r ↦ ε r ω)) (J i) * J i k) =
          fun ω ↦ J i k * dotProduct (J i) (olsFirstOrderStep J (fun r ↦ ε r ω)) * ε i ω := by
      ext ω; rw [dotProduct_comm]; ring
    rw [heq]; exact integral_JJ_mul_error J hε i k
  simp_rw [h1_eval, integral_eps_sq_J J hε, integral_dot_KC hJ K hε,
    h4_eval, integral_quad_K hJ K hε]
  ring

/-- **Table 2 (Section 2.2) ML bias**:
$\sigma^2 (\mathbf{J}^T\mathbf{J})^{-1} E[A_{\mathrm{ML}}]$. -/
theorem mlSecondOrderBias_eq_smul_inv_gram_integral {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J))
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (σ : ℝ) :
    mlSecondOrderBias J K σ =
      (σ ^ 2) • ((Jᵀ * J)⁻¹ *ᵥ fun k ↦
        ∫ ω, mlRandomTermA J K (fun i ↦ ε i ω) (olsFirstOrderStep J (fun i ↦ ε i ω)) k ∂P) := by
  unfold mlSecondOrderBias
  simp_rw [integral_mlRandomTermA hJ K hε]

/-- **Table 2 (Section 2.2) QL bias**:
$\sigma^2 (\mathbf{J}^T\mathbf{J})^{-1} E[A_{\mathrm{QL}}]$. -/
theorem qlSecondOrderBias_eq_smul_inv_gram_integral {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J))
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (σ : ℝ) :
    qlSecondOrderBias J K σ =
      (σ ^ 2) • ((Jᵀ * J)⁻¹ *ᵥ fun k ↦
        ∫ ω, qlRandomTermA J K (fun i ↦ ε i ω) (olsFirstOrderStep J (fun i ↦ ε i ω)) k ∂P) := by
  unfold qlSecondOrderBias
  simp_rw [integral_qlRandomTermA hJ K hε]

/-- **Table 2 (Section 2.2) WLS bias**:
$\sigma^2 (\mathbf{J}^T\mathbf{J})^{-1} E[A_{\mathrm{WLS}}]$. -/
theorem wlsSecondOrderBias_eq_smul_inv_gram_integral {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J))
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (σ : ℝ) :
    wlsSecondOrderBias J K σ =
      (σ ^ 2) • ((Jᵀ * J)⁻¹ *ᵥ fun k ↦
        ∫ ω, wlsRandomTermA J K (fun i ↦ ε i ω) (olsFirstOrderStep J (fun i ↦ ε i ω)) k ∂P) := by
  unfold wlsSecondOrderBias
  simp_rw [integral_wlsRandomTermA hJ K hε]

/-- **Table 2 (Section 2.2) DWLS bias**:
$\sigma^2 (\mathbf{J}^T\mathbf{J})^{-1} E[A_{\mathrm{DWLS}}]$. -/
theorem dwlsSecondOrderBias_eq_smul_inv_gram_integral {J : Matrix (Fin n) (Fin p) ℝ}
    (hJ : IsUnit (Jᵀ * J))
    (K : Fin n → Matrix (Fin p) (Fin p) ℝ)
    {ε : Fin n → Ω → ℝ} (hε : IsStandardUncorrelatedError ε P) (σ : ℝ) :
    dwlsSecondOrderBias J K σ =
      (σ ^ 2) • ((Jᵀ * J)⁻¹ *ᵥ fun k ↦
        ∫ ω, dwlsRandomTermA J K (fun i ↦ ε i ω) (olsFirstOrderStep J (fun i ↦ ε i ω)) k ∂P) := by
  unfold dwlsSecondOrderBias
  simp_rw [integral_dwlsRandomTermA hJ K hε]

end Expectations

end SecondOrderBiasesAndVariance

section ScaleSeparableResult2

variable {n m : ℕ}

/-- **Result 2 (Section 2.2) key matrix identity**: When the first column of $\mathbf{J}$ is
constant $1/\theta_0$ ($\theta_0 \ne 0$, corresponding to
$f(x, \theta_0, \theta^*) = \theta_0 f^*(x, \theta^*)$) and $\mathbf{J}^T\mathbf{J}$ is invertible,
$(\mathbf{J}^T \mathbf{J})^{-1} \sum_{i=1}^n J_i = [\theta_0, 0, \ldots, 0]^T$. -/
theorem inv_gram_mul_sum_logGrad_scaleSeparable {J : Matrix (Fin n) (Fin (m + 1)) ℝ}
    (hJ : IsUnit (Jᵀ * J)) {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0)
    (hcol0 : ∀ i : Fin n, J i 0 = θ₀⁻¹) :
    (Jᵀ * J)⁻¹ *ᵥ (fun k : Fin (m + 1) ↦ ∑ i : Fin n, J i k) =
      Pi.single 0 θ₀ := by
  have hsum_eq : (fun k : Fin (m + 1) ↦ ∑ i : Fin n, J i k) =
      (Jᵀ * J) *ᵥ (Pi.single 0 θ₀) := by
    ext k
    simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc J i k = (θ₀⁻¹ * θ₀) * J i k := by rw [inv_mul_cancel₀ hθ₀, one_mul]
      _ = J i k * J i 0 * θ₀ := by rw [hcol0 i]; ring
  have hunit : IsUnit (Jᵀ * J).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hmul : (Jᵀ * J)⁻¹ *ᵥ ((Jᵀ * J) *ᵥ (Pi.single 0 θ₀)) = Pi.single 0 θ₀ := by
    rw [Matrix.mulVec_mulVec (Pi.single 0 θ₀) (Jᵀ * J)⁻¹ (Jᵀ * J),
      Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  rw [hsum_eq, hmul]

/-- **Result 2 (Section 2.2)**: For scale-separable response functions
$f(x, \theta_0, \theta^*) = \theta_0 f^*(x, \theta^*)$ ($\theta_0 \ne 0$), Maximum Likelihood and
Weighted Least Squares have identical $O(\sigma^2)$ biases for all parameters except $\theta_0$. -/
theorem wlsSecondOrderBias_eq_mlSecondOrderBias_of_scaleSeparable
    {J : Matrix (Fin n) (Fin (m + 1)) ℝ} (hJ : IsUnit (Jᵀ * J))
    (K : Fin n → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) (hcol0 : ∀ i : Fin n, J i 0 = θ₀⁻¹)
    (σ : ℝ) {k : Fin (m + 1)} (hk : k ≠ 0) :
    wlsSecondOrderBias J K σ k = mlSecondOrderBias J K σ k := by
  unfold wlsSecondOrderBias mlSecondOrderBias
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  have hdiff_vec :
      (fun j : Fin (m + 1) ↦
          (∑ i : Fin n, J i j) - (∑ i : Fin n, leverageWeight J i * J i j) -
            (1 / 2 : ℝ) * ∑ i : Fin n, curvatureWeight J K i * J i j) -
        (fun j : Fin (m + 1) ↦
          -(∑ i : Fin n, (leverageWeight J i - ((m + 1 : ℕ) : ℝ) / (n : ℝ)) * J i j) -
            (1 / 2 : ℝ) * ∑ i : Fin n, curvatureWeight J K i * J i j) =
      (1 - ((m + 1 : ℕ) : ℝ) / (n : ℝ)) • (fun j : Fin (m + 1) ↦ ∑ i : Fin n, J i j) := by
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum]
    ring_nf
  exact sub_eq_zero.mp (by
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub, hdiff_vec, Matrix.mulVec_smul,
      inv_gram_mul_sum_logGrad_scaleSeparable hJ hθ₀ hcol0, Pi.smul_apply,
      Pi.single_eq_of_ne hk, smul_zero])

end ScaleSeparableResult2
end Papers.arxiv_1911_09680
