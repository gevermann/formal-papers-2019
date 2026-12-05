module

public import Papers.arxiv_1909_06776.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Orlicz Norm Equivalences, Vector $\tau_{\varphi_1}$ Bounds, and Sub-Exponential Bernstein Tails

Formalization of the Section 1 $\psi_p$ tail bound and Section 2 of Krzysztof Zajkowski,
*Concentration of norms of random vectors with independent $p$-sub-exponential coordinates*
(`arXiv:1909.06776v4`):

1. **Orlicz tail & three-way equivalence**: Chebyshev tail `measureReal_abs_ge_le_psiOrliczNorm`,
   Lemma 2.1 (`memOrliczPsi_charlem_tfae`), Remark 2.2 (`3^{1/p}` bound
   `psiOrliczNorm_le_rpow_three_mul_of_tail_bound`), and Lemma 2.3
   (`memOrliczPsi_rpow_abs_and_norm`).
2. **Exact $\psi_p$ norms**: Example 2.4 (`Exp(1)` = `2`, Weibull = `θ * 2 ^ (1 / p)`, Gaussian =
   `√(8 / 3)`, squared Gaussian = `8 / 3`, `pNormalMeasure` = `(8 / 3) ^ (1 / p)`), and
   Equation (1) centering bounds (`psiOrliczNorm_const_integral_le`,
   `psiOrliczNorm_sub_integral_le`).
3. **Approximate rotation invariance & $L^1$ concentration**: Lemma 2.6
   (`tauPhiOneNorm_sum_sub_integral_sq_le`), Remark 2.7 / Equation (4)
   (`tauPhiOneNorm_vecLpNorm_one_sub_eq`, `tauPhiOneNorm_vecLpNorm_one_sub_le`), and Equation (5)
   (`psiOrliczNorm_vecLpNorm_one_sub_le`, `exists_psiOrliczNorm_vecLpNorm_one_sub_le`).
4. **Formalization notes (counterexamples & amended bounds)**: Example 2.5, Example 2.8, and
   Proposition 2.9 / Remark 2.11 (`not_prop_bernstein_without_nonneg` plus amended bounds with
   `hn : 0 < n`, `ht : 0 ≤ t`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1909_06776`:

* `measureReal_abs_ge_le_psiOrliczNorm`, `memOrliczPsi_charlem_tfae`,
  `psiOrliczNorm_le_rpow_three_mul_of_tail_bound`, `memOrliczPsi_rpow_abs_and_norm`.
* `psiOrliczNorm_one_id_expMeasure_one`, `psiOrliczNorm_mul_rpow_expMeasure_one`,
  `psiOrliczNorm_id_weibullMeasure`, `psiOrliczNorm_one_sq_gaussianReal`,
  `psiOrliczNorm_two_id_gaussianReal`, `psiOrliczNorm_pNormalMeasure`.
* `psiOrliczNorm_const_integral_le`, `psiOrliczNorm_sub_integral_le`,
  `tauPhiOneNorm_sum_sub_integral_sq_le`, `tauPhiOneNorm_vecLpNorm_one_sub_le`,
  `psiOrliczNorm_vecLpNorm_one_sub_le`, `exists_psiOrliczNorm_vecLpNorm_one_sub_le`.
* `tauPhiOneNorm_sub_one_expMeasure_one_bounds`, `tauPhiOneNorm_sub_one_expMeasure_one_ne_two`,
  `tauPhiOneNorm_sum_sub_one_expMeasure_one_bounds`,
  `tauPhiOneNorm_sum_sub_one_expMeasure_one_ne`, `not_prop_bernstein_without_nonneg`,
  `measureReal_abs_mean_sub_ge_le_phiOne`, `measureReal_abs_mean_sub_ge_le_min`.

## Source correspondence (`New-Concentration-3.tex`, `arXiv:1909.06776v4`)

* Lines 161–165 ($\psi_p$ Chebyshev tail): `measureReal_abs_ge_le_psiOrliczNorm`.
* Lines 232–245 (Lemma 2.1, Remark 2.2): `memOrliczPsi_charlem_tfae`,
  `psiOrliczNorm_le_rpow_three_mul_of_tail_bound`.
* Lines 267–278 (Lemma 2.3): `memOrliczPsi_rpow_abs_and_norm`.
* Lines 280–292 (Example 2.4): `psiOrliczNorm_one_id_expMeasure_one`,
  `psiOrliczNorm_mul_rpow_expMeasure_one`, `psiOrliczNorm_id_weibullMeasure`,
  `psiOrliczNorm_one_sq_gaussianReal`, `psiOrliczNorm_two_id_gaussianReal`,
  `psiOrliczNorm_pNormalMeasure`.
* Lines 293–302 (Equation (1)): `psiOrliczNorm_const_integral_le`,
  `psiOrliczNorm_sub_integral_le`.
* Lines 321–349 (Example 2.5, Note 2):
  `tauPhiOneNorm_sub_one_expMeasure_one_bounds`, `tauPhiOneNorm_sub_one_expMeasure_one_ne_two`.
* Lines 351–392 (Lemma 2.6, Remark 2.7 & Equation (4)): `tauPhiOneNorm_sum_sub_integral_sq_le`,
  `tauPhiOneNorm_vecLpNorm_one_sub_eq`, `tauPhiOneNorm_vecLpNorm_one_sub_le`.
* Lines 394–405 (Example 2.8, Note 3): `tauPhiOneNorm_sum_sub_one_expMeasure_one_bounds`,
  `tauPhiOneNorm_sum_sub_one_expMeasure_one_ne`, `exists_pi_expMeasure_one_sum_sub_bounds`.
* Lines 443–453 (Equation (5)): `psiOrliczNorm_vecLpNorm_one_sub_le`,
  `exists_psiOrliczNorm_vecLpNorm_one_sub_le`.
* Lines 467–530 (Proposition 2.9 & Remark 2.11, Note 4): `not_prop_bernstein_without_nonneg`,
  `measureReal_abs_mean_sub_ge_le_phiOne`, `measureReal_abs_mean_sub_ge_le_min`.

## Formalization notes

* **Note 2** (`New-Concentration-3.tex:321-349`, Example 2.5): states $\tau_{\varphi_1}(X - 1) = 2$
  for $X \sim \mathrm{Exp}(1)$ from a Taylor-remainder upper bound, whereas
  $1 \le \tau_{\varphi_1}(X - 1) \le 3 / 2 < 2$; see `tauPhiOneNorm_sub_one_expMeasure_one_ne_two`
  and `tauPhiOneNorm_sub_one_expMeasure_one_bounds`.
* **Note 3** (`New-Concentration-3.tex:394-405`, Example 2.8): states
  $\tau_{\varphi_1}(\sum X_i - n) = \sqrt{n} + 1$, whereas
  $\tau_{\varphi_1}(\sum X_i - n) \in [\sqrt{n}, \sqrt{n} + 3 / 4]$ for every $n \ge 1$ (and
  $0 \ne 1$ at $n = 0$); see `tauPhiOneNorm_sum_sub_one_expMeasure_one_ne` and
  `tauPhiOneNorm_sum_sub_one_expMeasure_one_bounds`.
* **Note 4** (`New-Concentration-3.tex:467-530`, Proposition 2.9 & Remark 2.11): omits $t \ge 0$
  (and $n > 0$), while $\varphi_1$ is even on $\mathbb{R}$, so the inequality fails for $t < 0$;
  see `not_prop_bernstein_without_nonneg` and the amended statements (`hn : 0 < n`, `ht : 0 ≤ t`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1909_06776

/-! ### Orlicz tail bound, three-way characterization, and power homogeneity -/

section OrliczCharacterization

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {p r L : ℝ}

/-- Tail decay controlled by `psiOrliczNorm p X μ` (`0 < p`):
`μ.real {ω | t ≤ |X ω|} ≤ 2 * exp (-((t / psiOrliczNorm p X μ) ^ p))` for `t ≥ 0`. -/
theorem measureReal_abs_ge_le_psiOrliczNorm [IsProbabilityMeasure μ] (hp : 0 < p)
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi p X μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-((t / psiOrliczNorm p X μ) ^ p)) := by
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg p X μ) with hzero | hpos
  · rw [← hzero, div_zero, Real.zero_rpow hp.ne', neg_zero, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp [measureReal_def])
  · exact measureReal_abs_ge_le_of_memOrliczPsi hp hX hmem hpos ht

/-- **Three-way characterization of $L^{\psi_p}$**: equivalence between finite `psiOrliczNorm`,
`∃ K > 0` with `∫ exp (|X / K| ^ p) ≤ 2` and `psiOrliczNorm p X μ ≤ K`, tail decay
`2 * exp (-(t / L) ^ p)`, and Gamma-type $L^\alpha$ moments. -/
theorem memOrliczPsi_charlem_tfae [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hp : 0 < p) :
    List.TFAE [
      MemOrliczPsi p X μ,
      ∃ K : ℝ, 0 < K ∧ Integrable (fun ω ↦ Real.exp (|X ω / K| ^ p)) μ ∧
        ∫ ω, Real.exp (|X ω / K| ^ p) ∂μ ≤ 2 ∧ psiOrliczNorm p X μ ≤ K,
      ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-((t / L) ^ p)),
      ∃ M : ℝ, 0 < M ∧ ∀ α : ℝ, 0 < α → Integrable (fun ω ↦ |X ω| ^ α) μ ∧
        ∫ ω, |X ω| ^ α ∂μ ≤ 2 * M ^ α * Real.Gamma (α / p + 1)
    ] := by
  have htfae3 := memOrliczPsi_iff_tail_iff_rpow_moments hX hp
  tfae_have 1 → 2 := fun hmem ↦ by
    set K : ℝ := max (psiOrliczNorm p X μ) 1
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have he : eOrliczPsiNorm p X μ ≤ ENNReal.ofReal K := by
      rw [← ENNReal.ofReal_toReal hmem, ← psiOrliczNorm_def]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    obtain ⟨hint, hle⟩ := (eOrliczPsiNorm_le_coe_iff_integral_exp_le_two hX hp hK).mp he
    exact ⟨K, hK, hint, hle, le_max_left _ _⟩
  tfae_have 2 → 3 := by
    let h12 := htfae3.out 1 2
    exact fun ⟨K, hK, hint, hle, _⟩ ↦ h12.mp ⟨K, hK, hint, hle⟩
  tfae_have 3 → 4 := fun htail ↦ (htfae3.out 2 3).mp htail
  tfae_have 4 → 1 := fun hmom ↦ by
    obtain ⟨K, hK, hint, hle⟩ := (htfae3.out 3 1).mp hmom
    rw [memOrliczPsi_iff_lt_top]
    exact ((eOrliczPsiNorm_le_coe_iff_integral_exp_le_two hX hp hK).mpr ⟨hint, hle⟩).trans_lt
      ENNReal.ofReal_lt_top
  tfae_finish

/-- Remark `3^{1/p}` bound: a $p$-sub-exponential tail `≤ 2 * exp (-(t / L) ^ p)` (`L > 0, p > 0`)
implies `MemOrliczPsi p X μ` and `psiOrliczNorm p X μ ≤ 3 ^ (1 / p) * L`. -/
theorem psiOrliczNorm_le_rpow_three_mul_of_tail_bound [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hp : 0 < p) (hL : 0 < L)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-((t / L) ^ p))) :
    MemOrliczPsi p X μ ∧ psiOrliczNorm p X μ ≤ 3 ^ (1 / p) * L :=
  ⟨memOrliczPsi_of_tail_rpow hX hp hL htail,
    psiOrliczNorm_le_rpow_three_mul_of_tail hX hp hL htail⟩

/-- Power homogeneity lemma: for `p, r > 0` and `X ∈ L^{ψ_{pr}}(μ)`, `|X| ^ p ∈ L^{ψ_r}(μ)` and
`psiOrliczNorm r (|X| ^ p) μ = (psiOrliczNorm (p * r) X μ) ^ p`. -/
theorem memOrliczPsi_rpow_abs_and_norm (hp : 0 < p) (hr : 0 < r)
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi (p * r) X μ) :
    MemOrliczPsi r (fun ω ↦ |X ω| ^ p) μ ∧
      psiOrliczNorm r (fun ω ↦ |X ω| ^ p) μ = psiOrliczNorm (p * r) X μ ^ p :=
  ⟨(memOrliczPsi_rpow_abs_iff hX hp hr).mpr hmem, psiOrliczNorm_rpow_abs hX hp hr⟩

end OrliczCharacterization

/-! ### Exact $\psi_p$-norms of Exponential, Weibull, Gaussian, and $p$-Normal Laws -/

section Examples

private lemma eOrliczPsiNorm_eq_ofReal_of_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ} {X : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hiff : ∀ K : ℝ, 0 < K → (eOrliczPsiNorm p X μ ≤ ENNReal.ofReal K ↔ r ≤ K)) :
    eOrliczPsiNorm p X μ = ENNReal.ofReal r := by
  have hup : eOrliczPsiNorm p X μ ≤ ENNReal.ofReal r := (hiff r hr).mpr le_rfl
  have hfin : eOrliczPsiNorm p X μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  refine le_antisymm hup ?_
  set s : ℝ := (eOrliczPsiNorm p X μ).toReal
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  rcases hs0.eq_or_lt with hzero | hpos
  · have he0 : eOrliczPsiNorm p X μ = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hzero.symm).resolve_right hfin
    have hhalf : r ≤ r / 2 := (hiff (r / 2) (half_pos hr)).mp (by rw [he0]; exact zero_le)
    linarith
  · have hle : eOrliczPsiNorm p X μ ≤ ENNReal.ofReal s := by
      rw [ENNReal.ofReal_toReal hfin]
    have hrs : r ≤ s := (hiff s hpos).mp hle
    calc ENNReal.ofReal r ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hrs
      _ = eOrliczPsiNorm p X μ := ENNReal.ofReal_toReal hfin

private lemma eOrliczPsiNorm_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {f : Ω → Ω'} (hf : AEMeasurable f μ) {g : Ω' → ℝ}
    (hg : AEMeasurable g (μ.map f)) (p : ℝ) :
    eOrliczPsiNorm p g (μ.map f) = eOrliczPsiNorm p (fun ω ↦ g (f ω)) μ := by
  have hm : ∀ c : ℝ≥0,
      AEMeasurable (fun y ↦ ENNReal.ofReal (psiOrlicz p (|g y| / (c : ℝ)))) (μ.map f) := fun c ↦ by
    simp_rw [psiOrlicz_def]
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((((continuous_abs.measurable.comp_aemeasurable hg).div_const
        (c : ℝ)).pow_const p).exp.sub_const 1)
  rw [eOrliczPsiNorm_def, eOrliczPsiNorm_def]
  congr 1; funext c
  rw [lintegral_map' (hm c) hf]

/-- Exact $\psi_1$-norm of `id` under `expMeasure 1`: `psiOrliczNorm 1 id (expMeasure 1) = 2`. -/
theorem psiOrliczNorm_one_id_expMeasure_one :
    MemOrliczPsi 1 (id : ℝ → ℝ) (expMeasure 1) ∧
      psiOrliczNorm 1 (id : ℝ → ℝ) (expMeasure 1) = 2 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have he : eOrliczPsiNorm 1 (id : ℝ → ℝ) (expMeasure 1) = ENNReal.ofReal 2 := by
    refine eOrliczPsiNorm_eq_ofReal_of_iff (two_pos) fun K hK ↦ ?_
    rw [eOrliczPsiNorm_le_coe_iff_integral_exp_le_two aestronglyMeasurable_id zero_lt_one hK]
    have hae : (fun x : ℝ ↦ Real.exp (|id x / K| ^ (1 : ℝ))) =ᵐ[expMeasure 1]
        fun x : ℝ ↦ Real.exp (K⁻¹ * x) := by
      filter_upwards [ae_pos_expMeasure 1] with x hx
      rw [id_eq, Real.rpow_one, abs_of_nonneg (div_nonneg hx.le hK.le), div_eq_inv_mul]
    rw [integrable_congr hae, integrable_exp_mul_expMeasure_iff zero_lt_one]
    refine ⟨fun ⟨hKinv, hint⟩ ↦ ?_, fun h2K ↦ ?_⟩
    · have h1K : 1 < K := (inv_lt_one_iff₀.mp hKinv).resolve_left (not_le_of_gt hK)
      have hmgf : ∫ x, Real.exp (|id x / K| ^ (1 : ℝ)) ∂expMeasure 1 = 1 / (1 - K⁻¹) := by
        rw [integral_congr_ae hae]
        exact mgf_id_expMeasure zero_lt_one hKinv
      rw [hmgf, div_le_iff₀ (sub_pos.mpr hKinv)] at hint
      have hK_inv : K⁻¹ ≤ 1 / 2 := by linarith
      rw [one_div] at hK_inv
      exact (inv_le_inv₀ hK zero_lt_two).mp hK_inv
    · have hKinv : K⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      refine ⟨hKinv, ?_⟩
      rw [integral_congr_ae hae]
      change mgf id (expMeasure 1) K⁻¹ ≤ 2
      rw [mgf_id_expMeasure zero_lt_one hKinv, div_le_iff₀ (sub_pos.mpr hKinv)]
      have hK_inv : K⁻¹ ≤ 1 / 2 := by rw [one_div]; exact (inv_le_inv₀ hK zero_lt_two).mpr h2K
      linarith
  exact ⟨by rw [memOrliczPsi_iff, he]; exact ENNReal.ofReal_ne_top,
    by rw [psiOrliczNorm_def, he, ENNReal.toReal_ofReal zero_le_two]⟩

/-- Exact $\psi_p$-norm of the scaled Weibull power `x ↦ θ * x ^ (1 / p)` under `expMeasure 1`
for `p, θ > 0`: equals `θ * 2 ^ (1 / p)`. -/
theorem psiOrliczNorm_mul_rpow_expMeasure_one {p θ : ℝ} (hp : 0 < p) (hθ : 0 < θ) :
    MemOrliczPsi p (fun x : ℝ ↦ θ * x ^ (1 / p)) (expMeasure 1) ∧
      psiOrliczNorm p (fun x : ℝ ↦ θ * x ^ (1 / p)) (expMeasure 1) = θ * (2 : ℝ) ^ (1 / p) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  obtain ⟨hmem1, hnorm1⟩ := psiOrliczNorm_one_id_expMeasure_one
  have hp1 : (1 / p) * p = 1 := one_div_mul_cancel hp.ne'
  have heq : (fun x : ℝ ↦ θ * x ^ (1 / p)) =ᵐ[expMeasure 1]
      fun x : ℝ ↦ θ * |(id : ℝ → ℝ) x| ^ (1 / p) := by
    filter_upwards [ae_pos_expMeasure 1] with x hx
    rw [id_eq, abs_of_pos hx]
  have hrpow_mem : MemOrliczPsi p (fun x : ℝ ↦ |(id : ℝ → ℝ) x| ^ (1 / p)) (expMeasure 1) :=
    (memOrliczPsi_rpow_abs_iff aestronglyMeasurable_id (one_div_pos.mpr hp) hp).mpr
      (by rwa [hp1])
  have hmem_mul : MemOrliczPsi p (fun x : ℝ ↦ θ * |(id : ℝ → ℝ) x| ^ (1 / p)) (expMeasure 1) := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const_mul hp]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrpow_mem
  have hmem : MemOrliczPsi p (fun x : ℝ ↦ θ * x ^ (1 / p)) (expMeasure 1) := by
    rwa [memOrliczPsi_iff, eOrliczPsiNorm_congr_ae heq, ← memOrliczPsi_iff]
  have hnorm : psiOrliczNorm p (fun x : ℝ ↦ θ * x ^ (1 / p)) (expMeasure 1) =
      θ * (2 : ℝ) ^ (1 / p) := by
    rw [psiOrliczNorm_congr_ae heq, psiOrliczNorm_const_mul hp, abs_of_pos hθ,
      psiOrliczNorm_rpow_abs aestronglyMeasurable_id (one_div_pos.mpr hp) hp]
    simp only [hp1, hnorm1]
  exact ⟨hmem, hnorm⟩

/-- Exact $\psi_p$-norm of `weibullMeasure p θ` for `p, θ > 0`: equals `θ * 2 ^ (1 / p)`. -/
theorem psiOrliczNorm_id_weibullMeasure {p θ : ℝ} (hp : 0 < p) (hθ : 0 < θ) :
    MemOrliczPsi p (id : ℝ → ℝ) (weibullMeasure p θ) ∧
      psiOrliczNorm p (id : ℝ → ℝ) (weibullMeasure p θ) = θ * (2 : ℝ) ^ (1 / p) := by
  obtain ⟨hmem, hnorm⟩ := psiOrliczNorm_mul_rpow_expMeasure_one hp hθ
  have hmeas : AEMeasurable (fun x : ℝ ↦ θ * x ^ (1 / p)) (expMeasure 1) := by fun_prop
  have he : eOrliczPsiNorm p (id : ℝ → ℝ) (weibullMeasure p θ) =
      eOrliczPsiNorm p (fun x : ℝ ↦ θ * x ^ (1 / p)) (expMeasure 1) := by
    rw [← map_mul_rpow_expMeasure_one hp hθ, eOrliczPsiNorm_map hmeas aemeasurable_id p]
    rfl
  exact ⟨by rwa [memOrliczPsi_iff, he, ← memOrliczPsi_iff],
    by rwa [psiOrliczNorm_def, he, ← psiOrliczNorm_def]⟩

/-- Exact $\psi_1$-norm of the standard normal square `x ↦ x ^ 2`: equals `8 / 3`. -/
theorem psiOrliczNorm_one_sq_gaussianReal :
    MemOrliczPsi 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) ∧
      psiOrliczNorm 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) = 8 / 3 := by
  have he : eOrliczPsiNorm 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) = ENNReal.ofReal (8 / 3) := by
    refine eOrliczPsiNorm_eq_ofReal_of_iff (by norm_num) fun K hK ↦ ?_
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by fun_prop
    rw [eOrliczPsiNorm_le_coe_iff_integral_exp_le_two hm zero_lt_one hK]
    have hfun : (fun x : ℝ ↦ Real.exp (|(x ^ 2) / K| ^ (1 : ℝ))) =
        fun x : ℝ ↦ Real.exp (1 * (K⁻¹ * x ^ 2)) := by
      ext x
      rw [Real.rpow_one, abs_of_nonneg (div_nonneg (sq_nonneg x) hK.le), one_mul, div_eq_inv_mul]
    simp_rw [hfun]
    have hint_iff : Integrable (fun x : ℝ ↦ Real.exp (1 * (K⁻¹ * x ^ 2))) (gaussianReal 0 1) ↔
        2 * K⁻¹ < 1 := by
      simpa [integrableExpSet, mul_one] using
        mem_integrableExpSet_mul_sq_gaussianReal_iff K⁻¹ 1
    have hmgf : 2 * K⁻¹ < 1 →
        ∫ x : ℝ, Real.exp (1 * (K⁻¹ * x ^ 2)) ∂gaussianReal 0 1 =
          1 / √(1 - 2 * K⁻¹) := fun hlt ↦ by
      have h := mgf_mul_sq_gaussianReal (w := K⁻¹) (t := 1) (by linarith)
      rw [mul_one, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by linarith),
        inv_eq_one_div, ← Real.sqrt_eq_rpow] at h
      simpa [mgf, one_div] using h
    rw [hint_iff]
    refine ⟨fun ⟨h2K, hint⟩ ↦ ?_, fun h83 ↦ ?_⟩
    · rw [hmgf h2K, div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))] at hint
      have hsq : 1 ≤ 4 * (1 - 2 * K⁻¹) := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 - 2 * K⁻¹ by linarith),
          Real.sqrt_nonneg (1 - 2 * K⁻¹)]
      have hK_inv : K⁻¹ ≤ 3 / 8 := by linarith
      have h83' : (8 / 3 : ℝ)⁻¹ = 3 / 8 := by norm_num
      exact (inv_le_inv₀ hK (by norm_num)).mp (hK_inv.trans_eq h83'.symm)
    · have h83' : (8 / 3 : ℝ)⁻¹ = 3 / 8 := by norm_num
      have hK_inv : K⁻¹ ≤ 3 / 8 := ((inv_le_inv₀ hK (by norm_num)).mpr h83).trans_eq h83'
      have h2K : 2 * K⁻¹ < 1 := by linarith
      refine ⟨h2K, ?_⟩
      rw [hmgf h2K, div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      have hs : (1 / 2 : ℝ) ≤ √(1 - 2 * K⁻¹) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
  exact ⟨by rw [memOrliczPsi_iff, he]; exact ENNReal.ofReal_ne_top,
    by rw [psiOrliczNorm_def, he, ENNReal.toReal_ofReal (by norm_num)]⟩

/-- Exact $\psi_2$-norm of `id` under `gaussianReal 0 1`: equals `√(8 / 3)`. -/
theorem psiOrliczNorm_two_id_gaussianReal :
    MemOrliczPsi 2 (id : ℝ → ℝ) (gaussianReal 0 1) ∧
      psiOrliczNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) = √(8 / 3) := by
  obtain ⟨hmem_sq, hnorm_sq⟩ := psiOrliczNorm_one_sq_gaussianReal
  have heq : (fun x : ℝ ↦ |(id : ℝ → ℝ) x| ^ (2 : ℝ)) = fun x : ℝ ↦ x ^ 2 := by
    ext x; rw [id_eq, Real.rpow_two, sq_abs]
  have hr := psiOrliczNorm_rpow_abs (μ := gaussianReal 0 1) aestronglyMeasurable_id
    zero_lt_two zero_lt_one
  rw [heq, mul_one (2 : ℝ), hnorm_sq] at hr
  have hmem : MemOrliczPsi 2 (id : ℝ → ℝ) (gaussianReal 0 1) := by
    rw [← mul_one (2 : ℝ)]
    exact (memOrliczPsi_rpow_abs_iff aestronglyMeasurable_id zero_lt_two zero_lt_one).mp
      (by rwa [heq])
  have hsq : psiOrliczNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) ^ 2 = 8 / 3 := by
    simpa [Real.rpow_two] using hr.symm
  exact ⟨hmem, (Real.sqrt_sq (psiOrliczNorm_nonneg _ _ _)).symm.trans (congrArg Real.sqrt hsq)⟩

/-- Exact $\psi_p$-norm of the standard $p$-normal distribution `pNormalMeasure p` (`p > 0`):
equals `(8 / 3) ^ (1 / p)`. -/
theorem psiOrliczNorm_pNormalMeasure {p : ℝ} (hp : 0 < p) :
    MemOrliczPsi p (id : ℝ → ℝ) (pNormalMeasure p) ∧
      psiOrliczNorm p (id : ℝ → ℝ) (pNormalMeasure p) = (8 / 3 : ℝ) ^ (1 / p) := by
  have _ : IsProbabilityMeasure (pNormalMeasure p) := isProbabilityMeasure_pNormalMeasure hp
  have hmap_meas : AEMeasurable (fun x : ℝ ↦ Real.sign x * |x| ^ (2 / p)) (gaussianReal 0 1) :=
    ((Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)).mul
      (continuous_abs.measurable.pow_const _)).aemeasurable
  have heq : eOrliczPsiNorm p (id : ℝ → ℝ) (pNormalMeasure p) =
      eOrliczPsiNorm p (fun x : ℝ ↦ |x| ^ (2 / p)) (gaussianReal 0 1) := by
    rw [← map_sign_mul_abs_rpow_gaussianReal_eq_pNormalMeasure hp,
      eOrliczPsiNorm_map hmap_meas aemeasurable_id p, ← eOrliczPsiNorm_abs,
      ← eOrliczPsiNorm_abs (α := p) (X := fun x : ℝ ↦ |x| ^ (2 / p))]
    congr 1; funext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Real.zero_rpow (div_pos two_pos hp).ne']
    · have hsign : |Real.sign x| = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]
      simp [abs_mul, hsign, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  have hp2 : (2 / p) * p = 2 := by field_simp [hp.ne']
  obtain ⟨hmem2, hnorm2⟩ := psiOrliczNorm_two_id_gaussianReal
  have hmem_p : MemOrliczPsi p (fun x : ℝ ↦ |(id : ℝ → ℝ) x| ^ (2 / p)) (gaussianReal 0 1) :=
    (memOrliczPsi_rpow_abs_iff aestronglyMeasurable_id (div_pos two_pos hp) hp).mpr
      (by simpa [hp2] using hmem2)
  have hnorm_p : psiOrliczNorm p (fun x : ℝ ↦ |(id : ℝ → ℝ) x| ^ (2 / p)) (gaussianReal 0 1) =
      (8 / 3 : ℝ) ^ (1 / p) := by
    rw [psiOrliczNorm_rpow_abs aestronglyMeasurable_id (div_pos two_pos hp) hp, hp2, hnorm2,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
      show (1 / 2 : ℝ) * (2 / p) = 1 / p by ring]
  exact ⟨by rwa [memOrliczPsi_iff, heq, ← memOrliczPsi_iff],
    by rwa [psiOrliczNorm_def, heq, ← psiOrliczNorm_def]⟩

end Examples

/-! ### Centering, Pythagoras, and $L^1$-norm concentration -/

section CenteringAndL1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Constant-expectation contraction for `p ≥ 1`: on a probability space,
`psiOrliczNorm p (fun _ ↦ ∫ ω, X ω ∂μ) μ ≤ psiOrliczNorm p X μ`. -/
theorem psiOrliczNorm_const_integral_le {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ}
    (hp : 1 ≤ p) {X : Ω → ℝ} (hmem : MemOrliczPsi p X μ) :
    psiOrliczNorm p (fun _ : Ω ↦ ∫ ω, X ω ∂μ) μ ≤ psiOrliczNorm p X μ := by
  have hce : (fun _ : Ω ↦ ∫ ω, X ω ∂μ) = μ[X | ⊥] := by rw [condExp_bot]
  rw [hce]
  exact psiOrliczNorm_condExp_le bot_le hp hmem

/-- Centering contraction for `p ≥ 1`: on a probability space,
`psiOrliczNorm p (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) μ ≤ 2 * psiOrliczNorm p X μ`. -/
theorem psiOrliczNorm_sub_integral_le {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ}
    (hp : 1 ≤ p) {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi p X μ) :
    MemOrliczPsi p (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) μ ∧
      psiOrliczNorm p (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) μ ≤ 2 * psiOrliczNorm p X μ :=
  psiOrliczNorm_sub_integral_le_two_mul hp hX hmem

/-- **Approximate rotation invariance** for independent sub-exponential variables:
`(τ_{φ_1}(∑ i, (X_i - E X_i)))^2 ≤ ∑ i, (τ_{φ_1}(X_i - E X_i))^2`. -/
theorem tauPhiOneNorm_sum_sub_integral_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hmem : ∀ i, MemOrliczPsi 1 (X i) μ) :
    MemTauPhiOne (fun ω ↦ ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂μ)) μ ∧
      tauPhiOneNorm (fun ω ↦ ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂μ)) μ ^ 2 ≤
        ∑ i : Fin n, tauPhiOneNorm (fun ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ ^ 2 := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
  have hY_indep : iIndepFun Y μ :=
    hindep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂μ) fun _ ↦ measurable_id.sub_const _
  have hY_mem : ∀ i : Fin n, MemTauPhiOne (Y i) μ := fun i ↦ by
    obtain ⟨hYm, _⟩ := psiOrliczNorm_sub_integral_le_two_mul le_rfl (hX i) (hmem i)
    have hXi_int : Integrable (X i) μ := (hmem i).integrable zero_lt_one (hX i)
    have hY_mean : ∫ ω, Y i ω ∂μ = 0 := by
      dsimp only [Y]
      rw [integral_sub hXi_int (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self]
    exact (tauPhiOneNorm_le_mul_psiOrliczNorm ((hX i).sub aestronglyMeasurable_const)
      hYm hY_mean).1
  exact tauPhiOneNorm_sum_sq_le hY_indep Finset.univ fun i _ ↦ hY_mem i

private lemma vecLpNorm_one_sub_eq_sum {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hmem : ∀ i, MemOrliczPsi 1 (X i) μ) :
    (fun ω ↦ vecLpNorm 1 X ω - lpNormRV 1 (vecLpNorm 1 X) μ) =
      fun ω ↦ ∑ i : Fin n, (|X i ω| - ∫ ω', |X i ω'| ∂μ) := by
  have hint_abs : ∀ i : Fin n, Integrable (fun ω ↦ |X i ω|) μ := fun i ↦
    (by rw [memOrliczPsi_iff, eOrliczPsiNorm_abs, ← memOrliczPsi_iff]; exact hmem i :
        MemOrliczPsi 1 (fun ω ↦ |X i ω|) μ).integrable zero_lt_one
      (continuous_abs.comp_aestronglyMeasurable (hX i))
  have hnorm_eq : ∀ ω, vecLpNorm 1 X ω = ∑ i : Fin n, |X i ω| := fun ω ↦ by
    simp [vecLpNorm_eq_sum zero_lt_one]
  have hint_norm : Integrable (fun ω ↦ |vecLpNorm 1 X ω| ^ (1 : ℝ)) μ := by
    simp_rw [Real.rpow_one, abs_of_nonneg (vecLpNorm_nonneg 1 X _), hnorm_eq]
    exact integrable_finsetSum _ fun i _ ↦ hint_abs i
  have hlp_eq : lpNormRV 1 (vecLpNorm 1 X) μ = ∑ i : Fin n, ∫ ω', |X i ω'| ∂μ := by
    rw [lpNormRV_eq_rpow_integral_abs_rpow zero_lt_one
      (aestronglyMeasurable_vecLpNorm zero_lt_one hX) hint_norm]
    simp_rw [div_one, Real.rpow_one, abs_of_nonneg (vecLpNorm_nonneg 1 X _), hnorm_eq]
    exact integral_finsetSum _ fun i _ ↦ hint_abs i
  ext ω
  rw [hnorm_eq ω, hlp_eq, Finset.sum_sub_distrib]

/-- Equality of $\tau_{\varphi_1}$ norms between `∑ |X_i| - ∑ E|X_i|` and
`|X|_1 - ‖|X|_1‖_{L^1}`. -/
theorem tauPhiOneNorm_vecLpNorm_one_sub_eq {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hmem : ∀ i, MemOrliczPsi 1 (X i) μ) :
    tauPhiOneNorm (fun ω ↦ vecLpNorm 1 X ω - lpNormRV 1 (vecLpNorm 1 X) μ) μ =
      tauPhiOneNorm (fun ω ↦ ∑ i : Fin n, (|X i ω| - ∫ ω', |X i ω'| ∂μ)) μ := by
  rw [vecLpNorm_one_sub_eq_sum hX hmem]

/-- Dimension-dependent $\tau_{\varphi_1}$ concentration of `|X|_1` around `‖|X|_1‖_{L^1}`:
`tauPhiOneNorm (|X|_1 - ‖|X|_1‖_{L^1}) μ ≤ √n * max_i tauPhiOneNorm (|X_i| - E|X_i|) μ`. -/
theorem tauPhiOneNorm_vecLpNorm_one_sub_le {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hmem : ∀ i, MemOrliczPsi 1 (X i) μ) :
    MemTauPhiOne (fun ω ↦ vecLpNorm 1 X ω - lpNormRV 1 (vecLpNorm 1 X) μ) μ ∧
      tauPhiOneNorm (fun ω ↦ vecLpNorm 1 X ω - lpNormRV 1 (vecLpNorm 1 X) μ) μ ≤
        √(n : ℝ) * ((Finset.univ.sup (fun i : Fin n ↦
          (⟨tauPhiOneNorm (fun ω ↦ |X i ω| - ∫ ω', |X i ω'| ∂μ) μ,
            tauPhiOneNorm_nonneg _ _⟩ : ℝ≥0)) : ℝ≥0) : ℝ) := by
  have hind_abs : iIndepFun (fun i ω ↦ |X i ω|) μ :=
    hindep.comp (fun _ x ↦ |x|) fun _ ↦ continuous_abs.measurable
  have hX_abs : ∀ i, AEStronglyMeasurable (fun ω ↦ |X i ω|) μ := fun i ↦
    continuous_abs.comp_aestronglyMeasurable (hX i)
  have hmem_abs : ∀ i, MemOrliczPsi 1 (fun ω ↦ |X i ω|) μ := fun i ↦ by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_abs, ← memOrliczPsi_iff]
    exact hmem i
  obtain ⟨hτ_mem, hτ_sq⟩ := tauPhiOneNorm_sum_sub_integral_sq_le hind_abs hX_abs hmem_abs
  rw [vecLpNorm_one_sub_eq_sum hX hmem]
  set M : ℝ≥0 := Finset.univ.sup fun i : Fin n ↦
    (⟨tauPhiOneNorm (fun ω ↦ |X i ω| - ∫ ω', |X i ω'| ∂μ) μ, tauPhiOneNorm_nonneg _ _⟩ : ℝ≥0)
  have hsum_le : ∑ i : Fin n, tauPhiOneNorm (fun ω ↦ |X i ω| - ∫ ω', |X i ω'| ∂μ) μ ^ 2 ≤
      (n : ℝ) * (M : ℝ) ^ 2 := by
    calc ∑ i : Fin n, tauPhiOneNorm (fun ω ↦ |X i ω| - ∫ ω', |X i ω'| ∂μ) μ ^ 2
        ≤ ∑ _i : Fin n, (M : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : tauPhiOneNorm (fun ω ↦ |X i ω| - ∫ ω', |X i ω'| ∂μ) μ ≤ (M : ℝ) :=
            NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin n ↦
              (⟨tauPhiOneNorm (fun ω ↦ |X j ω| - ∫ ω', |X j ω'| ∂μ) μ,
                tauPhiOneNorm_nonneg _ _⟩ : ℝ≥0)) (Finset.mem_univ i))
          exact pow_le_pow_left₀ (tauPhiOneNorm_nonneg _ _) hi 2
      _ = (n : ℝ) * (M : ℝ) ^ 2 := by simp
  have hsq : tauPhiOneNorm (fun ω ↦ ∑ i : Fin n, (|X i ω| - ∫ ω', |X i ω'| ∂μ)) μ ^ 2 ≤
      (√(n : ℝ) * (M : ℝ)) ^ 2 := by
    refine hτ_sq.trans (hsum_le.trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact ⟨hτ_mem, (Real.le_sqrt_of_sq_le hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) M.coe_nonneg))⟩

/-- Explicit-constant $\psi_1$ concentration of `|X|_1` around `‖|X|_1‖_{L^1}`:
`psiOrliczNorm 1 (|X|_1 - ‖|X|_1‖_{L^1}) μ ≤ (10 * tauPhiOneConst) * √n * maxPsiOrliczNorm 1 X μ`.
-/
theorem psiOrliczNorm_vecLpNorm_one_sub_le {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hmem : ∀ i, MemOrliczPsi 1 (X i) μ) :
    MemOrliczPsi 1 (fun ω ↦ vecLpNorm 1 X ω - lpNormRV 1 (vecLpNorm 1 X) μ) μ ∧
      psiOrliczNorm 1 (fun ω ↦ vecLpNorm 1 X ω - lpNormRV 1 (vecLpNorm 1 X) μ) μ ≤
        (10 * tauPhiOneConst) * √(n : ℝ) * maxPsiOrliczNorm 1 X μ := by
  obtain ⟨hτ_mem, hτ_le⟩ := tauPhiOneNorm_vecLpNorm_one_sub_le hindep hX hmem
  refine ⟨memOrliczPsi_one_of_memTauPhiOne hτ_mem, ?_⟩
  have h5 := psiOrliczNorm_one_le_five_mul_tauPhiOneNorm hτ_mem
  have hsup_le : (Finset.univ.sup fun i : Fin n ↦
      (⟨tauPhiOneNorm (fun ω ↦ |X i ω| - ∫ ω', |X i ω'| ∂μ) μ, tauPhiOneNorm_nonneg _ _⟩ : ℝ≥0)) ≤
      ⟨2 * tauPhiOneConst * maxPsiOrliczNorm 1 X μ,
        mul_nonneg (mul_nonneg zero_le_two tauPhiOneConst_pos.le)
          (maxPsiOrliczNorm_nonneg 1 X μ)⟩ := by
    refine Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp ?_
    have hXi_abs : AEStronglyMeasurable (fun ω ↦ |X i ω|) μ :=
      continuous_abs.comp_aestronglyMeasurable (hX i)
    have hmem_abs : MemOrliczPsi 1 (fun ω ↦ |X i ω|) μ := by
      rw [memOrliczPsi_iff, eOrliczPsiNorm_abs, ← memOrliczPsi_iff]; exact hmem i
    obtain ⟨hmi, hni⟩ := psiOrliczNorm_sub_integral_le_two_mul le_rfl hXi_abs hmem_abs
    have hint0 : ∫ ω, (|X i ω| - ∫ ω', |X i ω'| ∂μ) ∂μ = 0 := by
      rw [integral_sub (hmem_abs.integrable zero_lt_one hXi_abs) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self]
    have hti := (tauPhiOneNorm_le_mul_psiOrliczNorm (hXi_abs.sub aestronglyMeasurable_const)
      hmi hint0).2
    rw [psiOrliczNorm_abs] at hni
    calc tauPhiOneNorm (fun ω ↦ |X i ω| - ∫ ω', |X i ω'| ∂μ) μ
        ≤ tauPhiOneConst * psiOrliczNorm 1 (fun ω ↦ |X i ω| - ∫ ω', |X i ω'| ∂μ) μ := hti
      _ ≤ tauPhiOneConst * (2 * psiOrliczNorm 1 (X i) μ) :=
          mul_le_mul_of_nonneg_left hni tauPhiOneConst_pos.le
      _ ≤ 2 * tauPhiOneConst * maxPsiOrliczNorm 1 X μ := by
          linarith [mul_le_mul_of_nonneg_left (psiOrliczNorm_le_maxPsiOrliczNorm 1 X μ i)
            (mul_nonneg zero_le_two tauPhiOneConst_pos.le)]
  calc psiOrliczNorm 1 (fun ω ↦ vecLpNorm 1 X ω - lpNormRV 1 (vecLpNorm 1 X) μ) μ
      ≤ 5 * tauPhiOneNorm (fun ω ↦ vecLpNorm 1 X ω - lpNormRV 1 (vecLpNorm 1 X) μ) μ := h5
    _ ≤ 5 * (√(n : ℝ) * (2 * tauPhiOneConst * maxPsiOrliczNorm 1 X μ)) :=
        mul_le_mul_of_nonneg_left (hτ_le.trans (mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.mpr hsup_le) (Real.sqrt_nonneg _))) (by norm_num)
    _ = (10 * tauPhiOneConst) * √(n : ℝ) * maxPsiOrliczNorm 1 X μ := by ring

/-- Existential-constant $\psi_1$ concentration of `|X|_1` around `‖|X|_1‖_{L^1}`: there exists
a universal `C > 0` such that `psiOrliczNorm 1 (|X|_1 - ‖|X|_1‖_{L^1}) μ ≤ C * √n *
maxPsiOrliczNorm 1 X μ`. -/
theorem exists_psiOrliczNorm_vecLpNorm_one_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ} {X : Fin n → Ω → ℝ}, iIndepFun X μ → (∀ i, AEStronglyMeasurable (X i) μ) →
      (∀ i, MemOrliczPsi 1 (X i) μ) →
      MemOrliczPsi 1 (fun ω ↦ vecLpNorm 1 X ω - lpNormRV 1 (vecLpNorm 1 X) μ) μ ∧
        psiOrliczNorm 1 (fun ω ↦ vecLpNorm 1 X ω - lpNormRV 1 (vecLpNorm 1 X) μ) μ ≤
          C * √(n : ℝ) * maxPsiOrliczNorm 1 X μ :=
  ⟨10 * tauPhiOneConst, by positivity [tauPhiOneConst_pos], fun hindep hX hmem ↦
    psiOrliczNorm_vecLpNorm_one_sub_le hindep hX hmem⟩

end CenteringAndL1

/-! ### Formalization Notes 2, 3, and 4: Counterexamples and Amended Bounds -/

section FormalizationNotesAndBernstein

private lemma mgf_sub_const {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω)
    (c t : ℝ) : mgf (fun ω ↦ X ω - c) μ t = mgf X μ t * Real.exp (-(t * c)) := by
  simpa [sub_eq_add_neg, mul_neg] using mgf_add_const (-c) (X := X) (μ := μ) (t := t)

private lemma seven_sixths_gt_log_three : Real.log 3 < 7 / 6 := by
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h6 : (3 : ℝ) ^ 6 < (Real.exp (7 / 6)) ^ 6 :=
    ((by norm_num : (3 : ℝ) ^ 6 < (2.7 : ℝ) ^ 7).trans
      (pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num))).trans_eq
      (by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num)
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr <| by
    by_contra! hle
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hle 6).not_gt h6

private lemma neg_sub_log_one_sub_le_nine_eighths_sq {t : ℝ} (ht_lo : -(2 / 3) ≤ t)
    (ht_hi : t ≤ 2 / 3) : -t - Real.log (1 - t) ≤ (9 / 8) * t ^ 2 := by
  let g : ℝ → ℝ := fun u ↦ (9 / 8) * u ^ 2 + u + Real.log (1 - u)
  have hg_cont : ContinuousOn g (Set.Ico (-2 / 3) 1) := by
    refine ((continuousOn_const.mul (continuousOn_pow 2)).add continuousOn_id).add ?_
    exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun u hu ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [(Set.mem_Ico.mp hu).2]
  have hg_deriv : ∀ u < 1, HasDerivAt g (u * (5 - 9 * u) / (4 * (1 - u))) u := fun u hu ↦ by
    have h1 := ((hasDerivAt_pow 2 u).const_mul (9 / 8 : ℝ)).fun_add (hasDerivAt_id u)
    have hlog := ((hasDerivAt_const u 1).fun_sub (hasDerivAt_id u)).log
      (by dsimp only [id_eq]; linarith)
    refine (h1.fun_add hlog).congr_deriv ?_
    have h1u : 1 - u ≠ 0 := by linarith
    dsimp only [id_eq]; field_simp [h1u]; ring
  have hg0 : g 0 = 0 := by simp [g]
  have hnonneg : ∀ u, -(2 / 3) ≤ u → u ≤ 2 / 3 → 0 ≤ g u := fun u hu_lo hu_hi ↦ by
    rcases le_total u 0 with hu0 | hu0
    · have hant : AntitoneOn g (Set.Icc (-2 / 3) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-2 / 3) 0)
          (hg_cont.mono fun x hx ↦ ⟨(Set.mem_Icc.mp hx).1,
            (Set.mem_Icc.mp hx).2.trans_lt zero_lt_one⟩)
          (fun x hx ↦ (hg_deriv x ((Set.mem_Icc.mp (interior_subset hx)).2.trans_lt
            zero_lt_one)).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        have hx' := Set.mem_Icc.mp (interior_subset hx)
        rw [(hg_deriv x (hx'.2.trans_lt zero_lt_one)).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hx'.2 (by linarith [hx'.1])) (by linarith [hx'.2])
      exact hg0.symm.trans_le (hant ⟨by linarith, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0)
    · rcases le_total u (5 / 9) with hu59 | hu59
      · have hmon : MonotoneOn g (Set.Icc 0 (5 / 9)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (5 / 9))
            (hg_cont.mono fun x hx ↦ ⟨by linarith [(Set.mem_Icc.mp hx).1],
              by linarith [(Set.mem_Icc.mp hx).2]⟩)
            (fun x hx ↦ (hg_deriv x (by linarith [(Set.mem_Icc.mp (interior_subset hx)).2]))
              |>.differentiableAt.differentiableWithinAt)
            fun x hx ↦ ?_
          have hx' := Set.mem_Icc.mp (interior_subset hx)
          rw [(hg_deriv x (by linarith [hx'.2])).deriv]
          exact div_nonneg (mul_nonneg hx'.1 (by linarith [hx'.2])) (by linarith [hx'.2])
        exact hg0.symm.trans_le (hmon ⟨le_rfl, by norm_num⟩ ⟨hu0, hu59⟩ hu0)
      · have hant : AntitoneOn g (Set.Icc (5 / 9) (2 / 3)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc (5 / 9) (2 / 3))
            (hg_cont.mono fun x hx ↦ ⟨by linarith [(Set.mem_Icc.mp hx).1],
              by linarith [(Set.mem_Icc.mp hx).2]⟩)
            (fun x hx ↦ (hg_deriv x (by linarith [(Set.mem_Icc.mp (interior_subset hx)).2]))
              |>.differentiableAt.differentiableWithinAt)
            fun x hx ↦ ?_
          have hx' := Set.mem_Icc.mp (interior_subset hx)
          rw [(hg_deriv x (by linarith [hx'.2])).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
            (by linarith [hx'.1]) (by linarith [hx'.1])) (by linarith [hx'.2])
        have hg23 : 0 ≤ g (2 / 3) := by
          dsimp [g]
          rw [show (1 : ℝ) - 2 / 3 = (3 : ℝ)⁻¹ by norm_num, Real.log_inv]
          linarith [seven_sixths_gt_log_three]
        exact hg23.trans (hant ⟨hu59, hu_hi⟩ ⟨by norm_num, le_rfl⟩ hu_hi)
  have ht0 := hnonneg t ht_lo ht_hi
  dsimp [g] at ht0
  linarith

private lemma neg_sub_log_one_sub_le_half_sq_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    -t - Real.log (1 - t) ≤ t ^ 2 / 2 := by
  let h : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - u + Real.log (1 + u)
  have hh_cont : ContinuousOn h (Set.Ici 0) := by
    refine (((continuousOn_pow 2).div_const 2).sub continuousOn_id).add ?_
    exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun u hu ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [Set.mem_Ici.mp hu]
  have hh_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivAt h (u ^ 2 / (1 + u)) u := fun u hu ↦ by
    have h1 := ((hasDerivAt_pow 2 u).div_const 2).fun_sub (hasDerivAt_id u)
    have hlog := ((hasDerivAt_const u 1).fun_add (hasDerivAt_id u)).log
      (by dsimp only [id_eq]; linarith)
    refine (h1.fun_add hlog).congr_deriv ?_
    have h1u : 1 + u ≠ 0 := by linarith
    dsimp only [id_eq]; field_simp [h1u]; ring
  have hh_mono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hh_cont
      (fun u hu ↦ (hh_deriv u (Set.mem_Ici.mp (interior_subset hu))).differentiableAt
        |>.differentiableWithinAt)
      fun u hu ↦ ?_
    have hu' := Set.mem_Ici.mp (interior_subset hu)
    rw [(hh_deriv u hu').deriv]
    exact div_nonneg (sq_nonneg u) (by linarith)
  have hh_ge : 0 ≤ h (-t) := by
    have h0 : h 0 = 0 := by simp [h]
    exact h0.symm.trans_le (hh_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
      (Set.mem_Ici.mpr (neg_nonneg.mpr ht)) (neg_nonneg.mpr ht))
  dsimp [h] at hh_ge
  rw [← sub_eq_add_neg 1 t] at hh_ge
  linarith

private lemma neg_sub_log_one_sub_le_div_of_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    -t - Real.log (1 - t) ≤ t ^ 2 / (2 * (1 - t)) := by
  let f : ℝ → ℝ := fun u ↦ u ^ 2 / (2 * (1 - u)) + u + Real.log (1 - u)
  have hf_cont : ContinuousOn f (Set.Ico 0 1) := by
    refine ((ContinuousOn.div (continuousOn_pow 2)
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        fun u hu ↦ by
          change 2 * (1 - u) ≠ 0
          linarith [(Set.mem_Ico.mp hu).2]).add continuousOn_id).add ?_
    exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun u hu ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [(Set.mem_Ico.mp hu).2]
  have hf_deriv : ∀ u < 1, HasDerivAt f (u ^ 2 / (2 * (1 - u) ^ 2)) u := fun u hu ↦ by
    have hden : 2 * (1 - u) ≠ 0 := by linarith
    have hquot := (hasDerivAt_pow 2 u).fun_div
      (((hasDerivAt_const u 1).fun_sub (hasDerivAt_id u)).const_mul 2) hden
    have hlog := ((hasDerivAt_const u 1).fun_sub (hasDerivAt_id u)).log
      (by dsimp only [id_eq]; linarith)
    refine ((hquot.fun_add (hasDerivAt_id u)).fun_add hlog).congr_deriv ?_
    have h1u : 1 - u ≠ 0 := by linarith
    dsimp only [id_eq]; field_simp [h1u]; ring
  have hf_mono : MonotoneOn f (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hf_cont
      (fun u hu ↦ (hf_deriv u (Set.mem_Ico.mp (interior_subset hu)).2).differentiableAt
        |>.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [(hf_deriv u (Set.mem_Ico.mp (interior_subset hu)).2).deriv]
    positivity
  have hf_ge : 0 ≤ f t := by
    have h0 : f 0 = 0 := by simp [f]
    exact h0.symm.trans_le (hf_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0)
  dsimp [f] at hf_ge
  linarith

private lemma hasTauPhiOne_sub_one_expMeasure_one :
    HasTauPhiOne (fun x : ℝ ↦ x - 1) (3 / 2) (expMeasure 1) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  refine ⟨by norm_num, fun t ht ↦ ?_⟩
  have htabs : |t| ≤ 2 / 3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at ht
    linarith
  obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp htabs
  have ht1 : t < 1 := by linarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * (x - 1))) (expMeasure 1) := by
    have hfun : (fun x : ℝ ↦ Real.exp (t * (x - 1))) =
        fun x : ℝ ↦ Real.exp (-t) * Real.exp (t * x) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [hfun]
    exact ((integrable_exp_mul_expMeasure_iff zero_lt_one).mpr ht1).const_mul _
  refine ⟨hint, ?_⟩
  have hmgf : mgf (fun x : ℝ ↦ x - 1) (expMeasure 1) t = Real.exp (-t - Real.log (1 - t)) := by
    rw [mgf_sub_const, show (fun x : ℝ ↦ x) = id from rfl, mgf_id_expMeasure zero_lt_one ht1,
      mul_one, Real.exp_sub, Real.exp_neg, Real.exp_log h1t]
    ring
  rw [hmgf]
  refine Real.exp_le_exp.mpr ?_
  calc -t - Real.log (1 - t) ≤ (9 / 8) * t ^ 2 := neg_sub_log_one_sub_le_nine_eighths_sq ht_lo ht_hi
    _ = ((3 / 2 : ℝ) * t) ^ 2 / 2 := by ring

/-- **Note 2 (Example 2.5, membership)**: `x - 1` under `expMeasure 1` belongs to `MemTauPhiOne`. -/
theorem memTauPhiOne_sub_one_expMeasure_one :
    MemTauPhiOne (fun x : ℝ ↦ x - 1) (expMeasure 1) :=
  memTauPhiOne_iff_lt_top.mpr
    ((eTauPhiOneNorm_le_of_hasTauPhiOne (K := (3 / 2 : ℝ≥0))
      hasTauPhiOne_sub_one_expMeasure_one).trans_lt ENNReal.coe_lt_top)

/-- **Note 2 (Example 2.5, sharpened bounds)**: for `X ∼ Exp(1)`,
`1 ≤ τ_{φ_1}(X - 1) ≤ 3 / 2` (sharpening the upper bound `2` from the Taylor remainder). -/
theorem tauPhiOneNorm_sub_one_expMeasure_one_bounds :
    1 ≤ tauPhiOneNorm (fun x : ℝ ↦ x - 1) (expMeasure 1) ∧
      tauPhiOneNorm (fun x : ℝ ↦ x - 1) (expMeasure 1) ≤ 3 / 2 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let K : ℝ≥0 := ⟨3 / 2, by norm_num⟩
  have hle : eTauPhiOneNorm (fun x : ℝ ↦ x - 1) (expMeasure 1) ≤ ENNReal.ofReal (3 / 2) :=
    (eTauPhiOneNorm_le_of_hasTauPhiOne (K := K) hasTauPhiOne_sub_one_expMeasure_one).trans_eq
      ENNReal.ofReal_coe_nnreal.symm
  have hup : tauPhiOneNorm (fun x : ℝ ↦ x - 1) (expMeasure 1) ≤ 3 / 2 := by
    rw [tauPhiOneNorm_def]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hle
  have hvar : (1 : ℝ) ≤ tauPhiOneNorm (fun x : ℝ ↦ x - 1) (expMeasure 1) ^ 2 := by
    have hsq := integral_sq_le_sq_tauPhiOneNorm memTauPhiOne_sub_one_expMeasure_one
    have hid : ∫ x : ℝ, (x - 1) ^ 2 ∂expMeasure 1 = 1 := by
      have hv := variance_id_expMeasure zero_lt_one
      rw [variance_eq_integral aemeasurable_id] at hv
      simpa [integral_id_expMeasure zero_lt_one] using hv
    linarith
  have hlo : 1 ≤ tauPhiOneNorm (fun x : ℝ ↦ x - 1) (expMeasure 1) := by
    nlinarith [tauPhiOneNorm_nonneg (fun x : ℝ ↦ x - 1) (expMeasure 1)]
  exact ⟨hlo, hup⟩

/-- **Note 2 (Example 2.5, counterexample to exact equality)**: `τ_{φ_1}(X - 1) ≠ 2` for
`X ∼ Exp(1)`. -/
theorem tauPhiOneNorm_sub_one_expMeasure_one_ne_two :
    tauPhiOneNorm (fun x : ℝ ↦ x - 1) (expMeasure 1) ≠ 2 := by
  linarith [tauPhiOneNorm_sub_one_expMeasure_one_bounds.2]

private lemma hasTauPhiOne_sum_sub_one_expMeasure_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X μ) (hlaw : ∀ i : Fin n, HasLaw (X i) (expMeasure 1) μ) :
    HasTauPhiOne (fun ω ↦ ∑ i : Fin n, X i ω - (n : ℝ)) (√(n : ℝ) + 3 / 4) μ := by
  set K : ℝ := √(n : ℝ) + 3 / 4
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn1 : (1 : ℝ) ≤ √(n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  have hK1 : 1 < K := by dsimp [K]; linarith
  have hK0 : 0 < K := zero_lt_one.trans hK1
  refine ⟨hK0, fun t ht ↦ ?_⟩
  have htabs : |t| ≤ 1 / K := by
    rw [abs_mul, abs_of_pos hK0] at ht
    exact (le_div_iff₀' hK0).mpr ht
  obtain ⟨_, ht_hi⟩ := abs_le.mp htabs
  have ht1 : t < 1 := ht_hi.trans_lt (div_lt_one hK0 |>.mpr hK1)
  have hint_exp1 : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (expMeasure 1) :=
    (integrable_exp_mul_expMeasure_iff zero_lt_one).mpr ht1
  have hint_X : ∀ i : Fin n, Integrable (fun ω ↦ Real.exp (t * X i ω)) μ := fun i ↦ by
    have hm_map : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (μ.map (X i)) := by
      rw [(hlaw i).map_eq]; exact hint_exp1
    exact (integrable_map_measure hm_map.aestronglyMeasurable (hlaw i).aemeasurable).mp hm_map
  have hint_sum : Integrable (fun ω ↦ Real.exp (t * (∑ i : Fin n, X i ω - (n : ℝ)))) μ := by
    have hfun : (fun ω ↦ Real.exp (t * (∑ i : Fin n, X i ω - (n : ℝ)))) =
        fun ω ↦ Real.exp (-((n : ℝ) * t)) * Real.exp (t * ∑ i : Fin n, X i ω) := by
      ext ω; rw [← Real.exp_add]; congr 1; ring
    have hX_meas : ∀ i : Fin n, AEMeasurable (X i) μ := fun i ↦ (hlaw i).aemeasurable
    have hind_mk : iIndepFun (fun i ↦ (hX_meas i).mk (X i)) μ :=
      hindep.congr fun i ↦ (hX_meas i).ae_eq_mk
    have hint_mk : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun ω ↦ Real.exp (t * (hX_meas i).mk (X i) ω)) μ := fun i _ ↦
      (hint_X i).congr ((hX_meas i).ae_eq_mk.mono fun ω hω ↦ by simp [hω])
    have hsum_mk := hind_mk.integrable_exp_mul_sum (fun i ↦ (hX_meas i).measurable_mk)
      (s := Finset.univ) (t := t) hint_mk
    have hae_sum : (fun ω ↦ Real.exp (t * (∑ i : Fin n, (hX_meas i).mk (X i)) ω)) =ᵐ[μ]
        fun ω ↦ Real.exp (t * ∑ i : Fin n, X i ω) := by
      have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, (hX_meas i).mk (X i) ω = X i ω :=
        ae_all_iff.mpr fun i ↦ (hX_meas i).ae_eq_mk.symm
      filter_upwards [hall] with ω hω
      simp only [Finset.sum_apply]
      congr 2
      exact Finset.sum_congr rfl fun i _ ↦ hω i
    rw [hfun]
    exact (hsum_mk.congr hae_sum).const_mul _
  refine ⟨hint_sum, ?_⟩
  have hmgf_sum : mgf (fun ω ↦ ∑ i : Fin n, X i ω - (n : ℝ)) μ t =
      Real.exp ((n : ℝ) * (-t - Real.log (1 - t))) := by
    have hsum_fun : (fun ω ↦ ∑ i : Fin n, X i ω) = ∑ i : Fin n, X i := by ext ω; simp
    rw [mgf_sub_const, hsum_fun, hindep.mgf_sum₀ (fun i ↦ (hlaw i).aemeasurable) Finset.univ]
    have heach : ∀ i : Fin n, mgf (X i) μ t = Real.exp (-Real.log (1 - t)) := fun i ↦ by
      rw [← mgf_id_map (hlaw i).aemeasurable, (hlaw i).map_eq, mgf_id_expMeasure zero_lt_one ht1,
        Real.exp_neg, Real.exp_log (sub_pos.mpr ht1), one_div]
    have hprod : ∏ i : Fin n, mgf (X i) μ t = Real.exp ((n : ℝ) * (-Real.log (1 - t))) := by
      simp_rw [heach, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    rw [hprod, ← Real.exp_add]
    congr 1; ring
  rw [hmgf_sum]
  refine Real.exp_le_exp.mpr ?_
  rcases le_total t 0 with ht0 | ht0
  · have hn_le : (n : ℝ) ≤ K ^ 2 := by
      have hsq : √(n : ℝ) ≤ K := by dsimp [K]; linarith
      calc (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
        _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    calc (n : ℝ) * (-t - Real.log (1 - t))
        ≤ (n : ℝ) * (t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (neg_sub_log_one_sub_le_half_sq_of_nonpos ht0)
            (Nat.cast_nonneg n)
      _ ≤ K ^ 2 * (t ^ 2 / 2) := mul_le_mul_of_nonneg_right hn_le (by positivity)
      _ = (K * t) ^ 2 / 2 := by ring
  · have h1t_ge : (K - 1) / K ≤ 1 - t := by
      have h1K : 1 - t ≥ 1 - 1 / K := by linarith
      exact h1K.trans_eq' (by field_simp [hK0.ne'])
    have hK_quad : (n : ℝ) ≤ K * (K - 1) := by
      have hdiff : K * (K - 1) - (n : ℝ) = (1 / 2) * √(n : ℝ) - 3 / 16 := by
        dsimp [K]
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
      linarith
    have hn_ratio : (n : ℝ) / (1 - t) ≤ K ^ 2 := by
      rw [div_le_iff₀ (sub_pos.mpr ht1)]
      calc (n : ℝ) ≤ K * (K - 1) := hK_quad
        _ = K ^ 2 * ((K - 1) / K) := by field_simp [hK0.ne']
        _ ≤ K ^ 2 * (1 - t) := mul_le_mul_of_nonneg_left h1t_ge (sq_nonneg K)
    calc (n : ℝ) * (-t - Real.log (1 - t))
        ≤ (n : ℝ) * (t ^ 2 / (2 * (1 - t))) :=
          mul_le_mul_of_nonneg_left (neg_sub_log_one_sub_le_div_of_nonneg ht0 ht1)
            (Nat.cast_nonneg n)
      _ = ((n : ℝ) / (1 - t)) * (t ^ 2 / 2) := by
          field_simp [sub_ne_zero.mpr ht1.ne']
      _ ≤ K ^ 2 * (t ^ 2 / 2) := mul_le_mul_of_nonneg_right hn_ratio (by positivity)
      _ = (K * t) ^ 2 / 2 := by ring

/-- **Note 3 (Example 2.8, sharpened bounds)**: for `n > 0` independent `X_i ∼ Exp(1)`,
`MemTauPhiOne (∑ X_i - n) μ` and `√n ≤ τ_{φ_1}(∑ X_i - n) ≤ √n + 3 / 4 < √n + 1`. -/
theorem tauPhiOneNorm_sum_sub_one_expMeasure_one_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X μ) (hlaw : ∀ i : Fin n, HasLaw (X i) (expMeasure 1) μ) :
    MemTauPhiOne (fun ω ↦ ∑ i : Fin n, X i ω - (n : ℝ)) μ ∧
      √(n : ℝ) ≤ tauPhiOneNorm (fun ω ↦ ∑ i : Fin n, X i ω - (n : ℝ)) μ ∧
      tauPhiOneNorm (fun ω ↦ ∑ i : Fin n, X i ω - (n : ℝ)) μ ≤ √(n : ℝ) + 3 / 4 := by
  set S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, X i ω - (n : ℝ)
  set K : ℝ≥0 := ⟨√(n : ℝ) + 3 / 4, by positivity⟩
  have hhas : HasTauPhiOne S (K : ℝ) μ := hasTauPhiOne_sum_sub_one_expMeasure_one hn hindep hlaw
  have hle : eTauPhiOneNorm S μ ≤ ENNReal.ofReal (√(n : ℝ) + 3 / 4) :=
    (eTauPhiOneNorm_le_of_hasTauPhiOne hhas).trans_eq ENNReal.ofReal_coe_nnreal.symm
  have hmem : MemTauPhiOne S μ :=
    memTauPhiOne_iff_lt_top.mpr (hle.trans_lt ENNReal.ofReal_lt_top)
  have hup : tauPhiOneNorm S μ ≤ √(n : ℝ) + 3 / 4 := by
    rw [tauPhiOneNorm_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have hlo : √(n : ℝ) ≤ tauPhiOneNorm S μ := by
    have hsq := integral_sq_le_sq_tauPhiOneNorm hmem
    have hXi_lp : ∀ i : Fin n, MemLp (X i) 2 μ := fun i ↦
      (hlaw i).memLp (memLp_id_expMeasure zero_lt_one)
    have hvar_sum : Var[fun ω ↦ ∑ i : Fin n, X i ω; μ] = (n : ℝ) := by
      have hsum_fun : (fun ω ↦ ∑ i : Fin n, X i ω) = ∑ i : Fin n, X i := by ext ω; simp
      rw [hsum_fun, IndepFun.variance_sum (fun i _ ↦ hXi_lp i) (fun i _ j _ hij ↦
        hindep.indepFun hij)]
      have heach : ∀ i : Fin n, Var[X i; μ] = 1 := fun i ↦ by
        rw [(hlaw i).variance_eq, variance_id_expMeasure zero_lt_one]; norm_num
      simp [heach]
    have hmean_sum : ∫ ω, ∑ i : Fin n, X i ω ∂μ = (n : ℝ) := by
      rw [integral_finsetSum _ fun i _ ↦ (hXi_lp i).integrable one_le_two]
      have heach : ∀ i : Fin n, ∫ ω, X i ω ∂μ = 1 := fun i ↦ by
        rw [(hlaw i).integral_eq, integral_id_expMeasure zero_lt_one]; norm_num
      simp [heach]
    have hS_sq : ∫ ω, S ω ^ 2 ∂μ = (n : ℝ) := by
      have hmeas_sum : AEMeasurable (fun ω ↦ ∑ i : Fin n, X i ω) μ :=
        Finset.aemeasurable_fun_sum _ fun i _ ↦ (hlaw i).aemeasurable
      rw [← hvar_sum, variance_eq_integral hmeas_sum, hmean_sum]
    rw [hS_sq] at hsq
    nlinarith [tauPhiOneNorm_nonneg S μ, Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg n]
  exact ⟨hmem, hlo, hup⟩

/-- **Note 3 (Example 2.8, counterexample to exact equality)**: for every `n : ℕ` (including
`n = 0` and every `n ≥ 1`), independent `X_i ∼ Exp(1)` satisfy
`τ_{φ_1}(∑ X_i - n) ≠ √n + 1`. -/
theorem tauPhiOneNorm_sum_sub_one_expMeasure_one_ne {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (n : ℕ) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X μ) (hlaw : ∀ i : Fin n, HasLaw (X i) (expMeasure 1) μ) :
    tauPhiOneNorm (fun ω ↦ ∑ i : Fin n, X i ω - (n : ℝ)) μ ≠ √(n : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (fun ω : Ω ↦ ∑ i : Fin 0, X i ω - ((0 : ℕ) : ℝ)) = 0 := by
      ext ω; simp
    rw [hzero, tauPhiOneNorm_zero]
    simp
  · linarith [(tauPhiOneNorm_sum_sub_one_expMeasure_one_bounds hn hindep hlaw).2.2]

/-- Concrete product-measure realization `(Fin n → ℝ, Measure.pi (fun _ ↦ expMeasure 1))`
for the repaired `Exp(1)` centered sum bounds (for every `n > 0`). -/
theorem exists_pi_expMeasure_one_sum_sub_bounds {n : ℕ} (hn : 0 < n) :
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
    let X : Fin n → (Fin n → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, HasLaw (X i) (expMeasure 1) μ) ∧
      √(n : ℝ) ≤ tauPhiOneNorm (fun ω ↦ ∑ i : Fin n, X i ω - (n : ℝ)) μ ∧
      tauPhiOneNorm (fun ω ↦ ∑ i : Fin n, X i ω - (n : ℝ)) μ ≤ √(n : ℝ) + 3 / 4 ∧
      tauPhiOneNorm (fun ω ↦ ∑ i : Fin n, X i ω - (n : ℝ)) μ ≠ √(n : ℝ) + 1 := by
  intro μ X
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hindep : iIndepFun X μ := iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin n, HasLaw (X i) (expMeasure 1) μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  obtain ⟨_, hlo, hup⟩ := tauPhiOneNorm_sum_sub_one_expMeasure_one_bounds hn hindep hlaw
  exact ⟨hprob, hindep, hlaw, hlo, hup, tauPhiOneNorm_sum_sub_one_expMeasure_one_ne n hindep hlaw⟩

/-- **Note 4 (Proposition 2.9, necessity of `0 ≤ t`)**: the sub-exponential Bernstein average
inequality without `0 ≤ t` fails for every universal constant `C₁ > 0` (witnessed at `n = 1` with a
Rademacher variable). -/
theorem not_prop_bernstein_without_nonneg (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (n : ℕ) (_ : 0 < n) (X : Fin n → Ω → ℝ) (t : ℝ),
      iIndepFun X μ ∧ (∀ i, AEStronglyMeasurable (X i) μ) ∧ (∀ i, MemOrliczPsi 1 (X i) μ) ∧
        ¬ (μ.real {ω | t ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤
          2 * Real.exp (-(n : ℝ) * phiOne (t / (2 * C₁ * maxPsiOrliczNorm 1 X μ)))) := by
  set μ : Measure ℝ := rademacherMeasure
  let X : Fin 1 → ℝ → ℝ := fun _ x ↦ x
  have hX_meas : ∀ i, AEStronglyMeasurable (X i) μ := fun _ ↦ aestronglyMeasurable_id
  obtain ⟨hmem_rad, hnorm_rad⟩ := memOrliczPsi_id_rademacherMeasure zero_lt_one
  have hmax_eq : maxPsiOrliczNorm 1 X μ = (Real.log 2)⁻¹ := by
    have hnn : 0 ≤ (Real.log 2)⁻¹ := (inv_pos.mpr (Real.log_pos one_lt_two)).le
    have hnorm' : psiOrliczNorm 1 (id : ℝ → ℝ) μ = (Real.log 2)⁻¹ := by simpa using hnorm_rad
    exact maxPsiOrliczNorm_eq_const_of_forall_eq 1 zero_lt_one X μ hnn fun _ ↦ hnorm'
  set K : ℝ := maxPsiOrliczNorm 1 X μ
  have hKpos : 0 < K := hmax_eq ▸ inv_pos.mpr (Real.log_pos one_lt_two)
  set t : ℝ := -4 * C₁ * K
  refine ⟨ℝ, inferInstance, μ, inferInstance, 1, zero_lt_one, X, t,
    iIndepFun.of_subsingleton, hX_meas, fun _ ↦ hmem_rad, fun hle ↦ ?_⟩
  have ht_neg : t < 0 := by dsimp [t]; nlinarith
  have hset : {ω | t ≤ |(1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, (X i ω - ∫ ω', X i ω' ∂μ)|} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ht_neg.le.trans (abs_nonneg _)
  have harg : t / (2 * C₁ * K) = -2 := by
    dsimp [t]; field_simp [hC₁.ne', hKpos.ne']; norm_num
  have hphi : phiOne (-2) = 3 / 2 := by
    rw [phiOne_of_one_lt_abs (by norm_num : (1 : ℝ) < |-2|)]
    norm_num
  rw [hset, probReal_univ, harg, hphi] at hle
  simp only [Nat.cast_one] at hle
  have h2_lt : (2 : ℝ) < Real.exp (3 / 2) := by
    have hexp : (4 : ℝ) < Real.exp 3 :=
      (by norm_num : (4 : ℝ) < (2.7 : ℝ) ^ 3).trans
        ((pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) < Real.exp 1)
          (by norm_num) (by norm_num)).trans_eq (by rw [← Real.exp_nat_mul]; norm_num))
    by_contra! hle2
    have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hle2 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq; linarith
  have hrhs_lt : 2 * Real.exp (-(1 : ℝ) * (3 / 2)) < 1 := by
    rw [show -(1 : ℝ) * (3 / 2) = -(3 / 2) by ring, Real.exp_neg,
      mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
    exact h2_lt
  linarith

/-- Sub-exponential Bernstein average inequality in `phiOne` form (`hn : 0 < n`, `ht : 0 ≤ t`),
with universal constant `C₁ = tauPhiOneConst = √2` and `K = maxPsiOrliczNorm 1 X μ`. -/
theorem measureReal_abs_mean_sub_ge_le_phiOne {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hmem : ∀ i, MemOrliczPsi 1 (X i) μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤
      2 * Real.exp (-(n : ℝ) *
        phiOne (t / (2 * tauPhiOneConst * maxPsiOrliczNorm 1 X μ))) :=
  hindep.measureReal_abs_mean_sub_ge_le_phiOne hn hX hmem
    (fun i ↦ psiOrliczNorm_le_maxPsiOrliczNorm 1 X μ i) ht

/-- Sub-exponential Bernstein `min`-form tail bound for averages (`hn : 0 < n`, `ht : 0 ≤ t`). -/
theorem measureReal_abs_mean_sub_ge_le_min {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hmem : ∀ i, MemOrliczPsi 1 (X i) μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤
      2 * Real.exp (-(n : ℝ) / 2 *
        min ((t / (2 * tauPhiOneConst * maxPsiOrliczNorm 1 X μ)) ^ 2)
          (t / (2 * tauPhiOneConst * maxPsiOrliczNorm 1 X μ))) :=
  hindep.measureReal_abs_mean_sub_ge_le_min hn hX hmem
    (fun i ↦ psiOrliczNorm_le_maxPsiOrliczNorm 1 X μ i) ht

end FormalizationNotesAndBernstein

end Papers.arxiv_1909_06776

end
