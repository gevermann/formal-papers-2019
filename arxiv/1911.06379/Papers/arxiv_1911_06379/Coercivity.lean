module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario González, Andrés Almansa, Mauricio
   Delbracio, Pablo Musé, Pauline Tan, "Solving Inverse Problems by Joint Posterior Maximization
   with a VAE Prior", arXiv:1911.06379, https://arxiv.org/abs/1911.06379v1. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario González, Andrés Almansa,
Mauricio Delbracio, Pablo Musé, and Pauline Tan, "Solving Inverse Problems by Joint Posterior
Maximization with a VAE Prior", arXiv:1911.06379 (v1), https://arxiv.org/abs/1911.06379v1.
Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_1911_06379.GaussianVAE

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Coercivity, Compactness of Sublevel Sets, and Lemma 3 Case-1 Errata Disproofs

Formalization of Lemma 3 from Appendix A (`newdemo.tex` lines 86–100) of
Mario González, Andrés Almansa, Mauricio Delbracio, Pablo Musé, and Pauline Tan,
*Solving Inverse Problems by Joint Posterior Maximization with a VAE Prior* (`arXiv:1911.06379v1`),
together with explicit Case-1 counterexamples showing that:

1. the Gaussian decoder coupling $H_\theta(x, z)$ can take strictly negative values
   (`newdemo.tex:92`), and
2. Lemma 3 fails without a uniform determinant lower bound
   $\det \Sigma_\theta(z) \ge \underline{d} > 0$ (`newdemo.tex:86–98`).

## Main declarations

* `Papers.arxiv_1911_06379.decoder_coupling_ge_add_sq`,
  `Papers.arxiv_1911_06379.decoder_coupling_ge`: uniform lower bounds on $H_\theta(x, z)$.
* `Papers.arxiv_1911_06379.isBounded_sublevel_jpmapEnergy1`,
  `Papers.arxiv_1911_06379.isCompact_sublevel_jpmapEnergy1`,
  `Papers.arxiv_1911_06379.tendsto_jpmapEnergy1_cocompact_atTop`: boundedness and compactness of
  all sublevel sets $\{(x, z) \mid J_1(x, z) \le C\}$ and coercivity $J_1(x, z) \to +\infty$
  along `cocompact`.
* `Papers.arxiv_1911_06379.coupling_neg_witness`: Case-1 witness that $H_\theta(0, 0) < 0$ for an
  isotropic Gaussian decoder with $\gamma = (4\pi)^{-1}$.
* `Papers.arxiv_1911_06379.lemma3_counterexample_without_detLowerBound`: Case-1 counterexample
  showing that dropping the uniform lower bound $\det \Sigma_\theta(z) \ge \underline{d} > 0$ allows
  a smooth, zero-mean, pointwise positive-definite decoder whose $\Sigma_\theta^{1/2}$ is globally
  bounded yet whose $J_1$ energy has unbounded sublevel sets and is not coercive.

## Source correspondence

* Appendix A, Lemma 3 (, `newdemo.tex:86–100`) and Proposition 1 proof
  (`newdemo.tex:133`) ↔ `Papers.arxiv_1911_06379.decoder_coupling_ge_add_sq`,
  `Papers.arxiv_1911_06379.decoder_coupling_ge`,
  `Papers.arxiv_1911_06379.isBounded_sublevel_jpmapEnergy1`,
  `Papers.arxiv_1911_06379.isCompact_sublevel_jpmapEnergy1`,
  `Papers.arxiv_1911_06379.tendsto_jpmapEnergy1_cocompact_atTop`.

## Formalization Notes

* Appendix A (`newdemo.tex:92`) calls all three terms of $J_1(x, z)$ non-negative; in fact
  $H_\theta(x, z)$ can be negative when $\det \Sigma_\theta(z) < (2\pi)^{-n}$, as witnessed by
  `Papers.arxiv_1911_06379.coupling_neg_witness`.
* Appendix A, Lemma 3 (, `newdemo.tex:86–98`) omits a uniform positive lower
  bound $\det \Sigma_\theta(z) \ge \underline{d} > 0$ (satisfied with $\underline{d} = \gamma^n$
  by Section 3.1's isotropic decoder); without this bound $J_1$ need not be coercive, as witnessed
  by `Papers.arxiv_1911_06379.lemma3_counterexample_without_detLowerBound`. See
  `README.md#formalization-notes`.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_1911_06379

section Coercivity

variable {n m k : ℕ} (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)

/-- Uniform lower bound on the Gaussian decoder coupling term $H_\theta(x, z)$:
$\frac{1}{2}(n \log(2\pi) + \log \underline{d}) +
\frac{1}{2}\|\Sigma_\theta^{-1/2}(z)(x - \mu_\theta(z))\|^2 \le H_\theta(x, z)$. -/
theorem decoder_coupling_ge_add_sq (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) :
    (1 / 2 : ℝ) * ((n : ℝ) * Real.log (2 * Real.pi) + Real.log dec.detLowerBound) +
      (1 / 2 : ℝ) * ‖dec.covInvHalf z (x - dec.μ z)‖ ^ 2 ≤ dec.coupling x z := by
  rw [GaussianDecoder.coupling_def]
  have hlog : Real.log dec.detLowerBound ≤ Real.log (dec.covDet z) :=
    Real.log_le_log dec.detLowerBound_pos (dec.detLowerBound_le z)
  linarith

/-- Uniform constant lower bound on the Gaussian decoder coupling term $H_\theta(x, z)$:
$\frac{1}{2}(n \log(2\pi) + \log \underline{d}) \le H_\theta(x, z)$. -/
theorem decoder_coupling_ge (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k)) :
    (1 / 2 : ℝ) * ((n : ℝ) * Real.log (2 * Real.pi) + Real.log dec.detLowerBound) ≤
      dec.coupling x z := by
  have h := decoder_coupling_ge_add_sq dec x z
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖dec.covInvHalf z (x - dec.μ z)‖ ^ 2 := by positivity
  linarith

/-- Every sublevel set $\{(x, z) \in \mathbb{R}^n \times \mathbb{R}^k \mid J_1(x, z) \le C\}$ of
the joint posterior objective $J_1$ is bounded (Lemma 3, , and Proposition 1
proof, `newdemo.tex` line 133). -/
theorem isBounded_sublevel_jpmapEnergy1 (C : ℝ) :
    Bornology.IsBounded
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) |
        jpmapEnergy1 M dec p.1 p.2 ≤ C} := by
  set c₀ := (1 / 2 : ℝ) * ((n : ℝ) * Real.log (2 * Real.pi) + Real.log dec.detLowerBound)
  set Rz := Real.sqrt (max 0 (2 * (C - c₀)))
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) Rz) :=
    isCompact_closedBall 0 Rz
  obtain ⟨Mμ, hMμ⟩ := hK.exists_bound_of_continuousOn dec.continuous_μ.continuousOn
  obtain ⟨Mc, hMc⟩ := hK.exists_bound_of_continuousOn dec.continuous_covHalf.continuousOn
  set Rx := max 0 Mc * Rz + max 0 Mμ
  refine (isBounded_closedBall
    (x := (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)))
    (r := max Rx Rz)).subset ?_
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp
  have hdata : 0 ≤ M.dataFidelity p.1 := M.dataFidelity_nonneg p.1
  have hcoupl : c₀ + (1 / 2 : ℝ) * ‖dec.covInvHalf p.2 (p.1 - dec.μ p.2)‖ ^ 2 ≤
      dec.coupling p.1 p.2 := decoder_coupling_ge_add_sq dec p.1 p.2
  have hsum : c₀ + (1 / 2 : ℝ) * ‖dec.covInvHalf p.2 (p.1 - dec.μ p.2)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖p.2‖ ^ 2 ≤ C := by rw [jpmapEnergy1_def] at hp; linarith
  have hz_sq : ‖p.2‖ ^ 2 ≤ max 0 (2 * (C - c₀)) := by
    have : 0 ≤ (1 / 2 : ℝ) * ‖dec.covInvHalf p.2 (p.1 - dec.μ p.2)‖ ^ 2 := by positivity
    exact le_max_of_le_right (by linarith)
  have hC_sq : ‖dec.covInvHalf p.2 (p.1 - dec.μ p.2)‖ ^ 2 ≤ max 0 (2 * (C - c₀)) := by
    have : 0 ≤ (1 / 2 : ℝ) * ‖p.2‖ ^ 2 := by positivity
    exact le_max_of_le_right (by linarith)
  have hz_norm : ‖p.2‖ ≤ Rz := by
    rw [← Real.sqrt_sq (norm_nonneg p.2)]; exact Real.sqrt_le_sqrt hz_sq
  have hC_norm : ‖dec.covInvHalf p.2 (p.1 - dec.μ p.2)‖ ≤ Rz := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hC_sq
  have hz_mem : p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) Rz := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz_norm
  have hμ_le : ‖dec.μ p.2‖ ≤ max 0 Mμ := le_trans (hMμ p.2 hz_mem) (le_max_right 0 Mμ)
  have hc_le :
      ‖(dec.covHalf p.2 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
        max 0 Mc :=
    le_trans (hMc p.2 hz_mem) (le_max_right 0 Mc)
  have hx_sub : ‖p.1 - dec.μ p.2‖ ≤ max 0 Mc * Rz :=
    le_trans (dec.norm_le_norm_covHalf_mul_norm_covInvHalf p.2 (p.1 - dec.μ p.2))
      (mul_le_mul hc_le hC_norm (norm_nonneg _) (le_max_left 0 Mc))
  have hx_norm : ‖p.1‖ ≤ Rx := by
    calc
      ‖p.1‖ = ‖(p.1 - dec.μ p.2) + dec.μ p.2‖ := by rw [sub_add_cancel]
      _ ≤ ‖p.1 - dec.μ p.2‖ + ‖dec.μ p.2‖ := norm_add_le _ _
      _ ≤ max 0 Mc * Rz + max 0 Mμ := add_le_add hx_sub hμ_le
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le (le_trans hx_norm (le_max_left Rx Rz)) (le_trans hz_norm (le_max_right Rx Rz))

/-- Every sublevel set $\{(x, z) \in \mathbb{R}^n \times \mathbb{R}^k \mid J_1(x, z) \le C\}$ of
the joint posterior objective $J_1$ is compact (Proposition 1 proof, `newdemo.tex` line 133). -/
theorem isCompact_sublevel_jpmapEnergy1 (C : ℝ) :
    IsCompact
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) |
        jpmapEnergy1 M dec p.1 p.2 ≤ C} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_sublevel_jpmapEnergy1 M dec C)
  exact isClosed_Iic.preimage (continuous_jpmapEnergy1 M dec)

/-- The exact joint posterior objective $J_1(x, z)$ is coercive:
$J_1(x, z) \to +\infty$ as $\|(x, z)\| \to \infty$ (Lemma 3, ). -/
theorem tendsto_jpmapEnergy1_cocompact_atTop :
    Tendsto (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      jpmapEnergy1 M dec p.1 p.2) (cocompact _) atTop :=
  tendsto_atTop.mpr fun C ↦
    mem_of_superset (isCompact_sublevel_jpmapEnergy1 M dec C).compl_mem_cocompact
      fun _ hp ↦ le_of_not_ge hp

end Coercivity

/-! ### Case-1 Counterexamples for `newdemo.tex:92` and Lemma 3 -/

section Case1Errata

/-- **Case-1 Disproof of `newdemo.tex:92` non-negativity claim**: for an isotropic Gaussian
decoder on $\mathbb{R}^1$ with variance $\gamma = (4\pi)^{-1}$, the decoder coupling term
$H_\theta(0, 0) = \frac{1}{2}\log(1/2)$ is strictly negative. -/
theorem coupling_neg_witness :
    ∃ dec : GaussianDecoder 1 1,
      ∃ x : EuclideanSpace ℝ (Fin 1), ∃ z : EuclideanSpace ℝ (Fin 1),
        dec.coupling x z < 0 := by
  have hγ : 0 < (4 * Real.pi)⁻¹ := by positivity
  refine ⟨isotropicGaussianDecoder (fun _ ↦ 0) continuous_const (4 * Real.pi)⁻¹ hγ, 0, 0, ?_⟩
  rw [GaussianDecoder.coupling_def, isotropicGaussianDecoder_covDet, isotropicGaussianDecoder_μ]
  simp only [Nat.cast_one, one_mul, pow_one, sub_zero, map_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have h4pi : (4 * Real.pi)⁻¹ ≠ 0 := by positivity
  have hlog : Real.log (2 * Real.pi) + Real.log (4 * Real.pi)⁻¹ = Real.log (1 / 2 : ℝ) := by
    rw [← Real.log_mul h2pi h4pi]
    congr 1
    field_simp
    norm_num
  have hneg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-- **Case-1 Counterexample for Lemma 3 (, `newdemo.tex:86–98`) without the
uniform positive determinant lower bound**: with smooth zero-mean $\mu_\theta = 0$ and globally
bounded, smooth, symmetric positive-definite covariance square root
$\Sigma_\theta^{1/2}(z) = \exp(-\|z\|^2) I_1$, for every `M : LinearDegradationModel 1 1`
(including non-degenerate forward models $A \ne 0$) the resulting objective $J_1$ has unbounded
sublevel sets and fails to diverge to $+\infty$ along `cocompact`. -/
theorem lemma3_counterexample_without_detLowerBound :
    let μ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let covHalf : EuclideanSpace ℝ (Fin 1) →
        (EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      fun z ↦ ContinuousLinearEquiv.smulLeft
        (Units.mk0 (Real.exp (-‖z‖ ^ 2)) (Real.exp_ne_zero _))
    Continuous μ ∧
      (∃ C ≥ 0, ∀ z, ‖μ z‖ ≤ C * ‖z‖) ∧
      (∀ z u v, ⟪covHalf z u, v⟫ = ⟪u, covHalf z v⟫) ∧
      Continuous (fun z ↦ (covHalf z :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) ∧
      Continuous (fun z ↦ ((covHalf z).symm :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) ∧
      (∀ z, ‖(covHalf z : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))‖ ≤ 1) ∧
      (∀ z, 0 < LinearMap.det ((covHalf z).trans (covHalf z)).toLinearMap) ∧
      ∀ M : LinearDegradationModel 1 1,
        let J₁ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦
          M.dataFidelity p.1 + (1 / 2 : ℝ) * ((1 : ℝ) * Real.log (2 * Real.pi) +
            Real.log (LinearMap.det ((covHalf p.2).trans (covHalf p.2)).toLinearMap) +
            ‖(covHalf p.2).symm (p.1 - μ p.2)‖ ^ 2) + (1 / 2 : ℝ) * ‖p.2‖ ^ 2
        ¬ Bornology.IsBounded {p | J₁ p ≤ M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi)} ∧
        ¬ Tendsto J₁ (cocompact _) atTop := by
  intro μ covHalf
  have hsymm : ∀ z u v, ⟪covHalf z u, v⟫ = ⟪u, covHalf z v⟫ := fun z u v ↦ by
    change ⟪Real.exp (-‖z‖ ^ 2) • u, v⟫ = ⟪u, Real.exp (-‖z‖ ^ 2) • v⟫
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hcont_half : Continuous (fun z ↦
      (covHalf z : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) := by
    have hfun : (fun z ↦ (covHalf z : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) =
        fun z ↦ Real.exp (-‖z‖ ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext z u i
      rfl
    rw [hfun]
    exact (Real.continuous_exp.comp (continuous_norm.pow 2).neg).smul continuous_const
  have hcont_invhalf : Continuous (fun z ↦
      ((covHalf z).symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) := by
    have hfun : (fun z ↦
        ((covHalf z).symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) =
        fun z ↦ Real.exp (‖z‖ ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext z u i
      change ((Real.exp (-‖z‖ ^ 2))⁻¹ • u) i = (Real.exp (‖z‖ ^ 2) • u) i
      rw [Real.exp_neg, inv_inv]
    rw [hfun]
    exact (Real.continuous_exp.comp (continuous_norm.pow 2)).smul continuous_const
  have hnorm_half : ∀ z,
      ‖(covHalf z : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))‖ ≤ 1 := by
    intro z
    have hlin : (covHalf z : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
        Real.exp (-‖z‖ ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext u i; rfl
    rw [hlin, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : Real.exp (-‖z‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    nlinarith [Real.exp_pos (-‖z‖ ^ 2), norm_nonneg
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))]
  have hdet_eq : ∀ z,
      LinearMap.det ((covHalf z).trans (covHalf z)).toLinearMap = Real.exp (-2 * ‖z‖ ^ 2) := by
    intro z
    have hlin : ((covHalf z).trans (covHalf z)).toLinearMap =
        Real.exp (-2 * ‖z‖ ^ 2) •
          (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) := by
      apply LinearMap.ext
      intro u
      change Real.exp (-‖z‖ ^ 2) • (Real.exp (-‖z‖ ^ 2) • u) = Real.exp (-2 * ‖z‖ ^ 2) • u
      rw [smul_smul, ← Real.exp_add]
      congr 1
      ring
    rw [hlin, LinearMap.det_smul, finrank_euclideanSpace_fin, pow_one, LinearMap.det_id, mul_one]
  refine ⟨continuous_const, ⟨0, le_rfl, fun z ↦ by simp [μ]⟩, hsymm, hcont_half, hcont_invhalf,
    hnorm_half, fun z ↦ by rw [hdet_eq]; exact Real.exp_pos _, fun M ↦ ?_⟩
  intro J₁
  have hval : ∀ z : EuclideanSpace ℝ (Fin 1),
      J₁ (0, z) = M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * ‖z‖ ^ 2 :=
    fun z ↦ by
      dsimp only [J₁, μ]
      rw [hdet_eq, Real.log_exp, sub_zero, map_zero, norm_zero, zero_pow two_ne_zero, add_zero,
        one_mul]
      ring
  have hnotbdd : ¬ Bornology.IsBounded
      {p | J₁ p ≤ M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi)} := by
    intro hbdd
    obtain ⟨R, hR⟩ :=
      hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ max R 0 + 1)
    have hz_mem : ((0 : EuclideanSpace ℝ (Fin 1)), z) ∈
        {p | J₁ p ≤ M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi)} := by
      change J₁ (0, z) ≤ _
      rw [hval z]
      have hnn : 0 ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by positivity
      linarith
    have hball := hR hz_mem
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, norm_zero] at hball
    have hznorm : ‖z‖ = max R 0 + 1 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_sq (by positivity)
    have hle : max R 0 + 1 ≤ R := by
      have := le_trans (le_max_right (0 : ℝ) ‖z‖) hball
      linarith [hznorm]
    linarith [le_max_left R (0 : ℝ)]
  refine ⟨hnotbdd, fun htend ↦ hnotbdd ?_⟩
  rw [Filter.tendsto_atTop] at htend
  have hmem := htend (M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi) + 1)
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp hmem
  refine hK_comp.isBounded.subset fun p hp ↦ ?_
  by_contra hpK
  have hge := hK_sub hpK
  change M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi) + 1 ≤ J₁ p at hge
  change J₁ p ≤ M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi) at hp
  linarith

end Case1Errata

end Papers.arxiv_1911_06379
