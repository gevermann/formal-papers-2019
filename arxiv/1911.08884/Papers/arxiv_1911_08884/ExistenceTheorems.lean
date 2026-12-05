module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saleh S. Redhwan, Sadikali L. Shaikh,
   Mohammed S. Abdo, "Theory of Nonlinear Caputo-Katugampola Fractional Differential Equations",
   arXiv:1911.08884 (v1), https://arxiv.org/abs/1911.08884. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_08884.LinearBVP
public import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Existence Theorems via Leray–Schauder and Krasnoselskii Fixed Point Theory

This module formalizes the remaining main results of Section 3 of
Saleh S. Redhwan, Sadikali L. Shaikh, and Mohammed S. Abdo, *Theory of Nonlinear
Caputo-Katugampola Fractional Differential Equations*, `arXiv:1911.08884v1`:

1. **Equicontinuity and Compactness of the Caputo–Katugampola Integral Operator**:
   * `abs_katugampolaFracIntegral_sub_le_of_bound`: for $0 < \alpha \le 1$, $\rho > 0$,
     $0 < a \le t_1 \le t_2 \le b$, and $|g(s)| \le M$ on $[a, b]$,
     $$|I_{a^+}^{\alpha; \rho} g(t_1) - I_{a^+}^{\alpha; \rho} g(t_2)|
       \le \frac{2 \rho^{-\alpha} M}{\Gamma(\alpha + 1)} (t_2^\rho - t_1^\rho)^\alpha.$$
   * Splitting $T = T_1 + T_2$ (`antiPeriodicCKOperatorPart1`, `antiPeriodicCKOperatorPart2`,
     `antiPeriodicCKOperator_eq_part1_add_part2`), continuity of $T_1, T_2, T$, and relative
     compactness of $T_2(\mathcal{B}_r)$ and $T(\mathcal{B}_r)$ in $\mathcal{C}([a, b], \mathbb{R})$
     via the Arzelà–Ascoli theorem.
2. **Theorem 3.5 (`\label{Th2}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:700-875`)**:
   * `norm_antiPeriodicCKOperator_le_of_growth`, `abs_antiPeriodicCKOperator_sub_le_of_growth`,
     `isCompact_closure_image_antiPeriodicCKOperator_closedBall`,
     `norm_ne_of_eq_smul_antiPeriodicCKOperator` (Equations (3.8)–(3.9)), and
     `exists_antiPeriodicCKSolution_of_leraySchauder`.
3. **Theorem 3.6 (`\label{Th3}`, Equations `\label{w}` and `\label{q1}`,
   `Theory_of_Nonlinear_Caputo-Katugampola.tex:881-1059`)**:
   * `ckKrasnoselskiiConst` ($\Lambda$), Step 1 (`norm_antiPeriodicCKOperatorPart1_add_part2_le`,
     Eq. (3.11)), Step 2 (`norm_antiPeriodicCKOperatorPart1_sub_le`,
     `lipschitzOnWith_antiPeriodicCKOperatorPart1`), Step 3
     (`norm_antiPeriodicCKOperatorPart2_le`, `abs_antiPeriodicCKOperatorPart2_sub_le`,
     `isCompact_closure_image_antiPeriodicCKOperatorPart2_closedBall`), and
     `exists_antiPeriodicCKSolution_of_krasnoselskii`.
4. **Non-Vacuity Witnesses**:
   * `theorem3_4_nonvacuity_witness`, `theorem3_5_nonvacuity_witness`, and
     `theorem3_6_nonvacuity_witness` on $[a, b] = [1, 2]$ with $\alpha = 1/2$, $\rho = 1$
     (Theorems 3.4–3.5) and $\rho = 2$ (Theorem 3.6), and concrete nonlinearities $f(t, y)$.
-/

public section

namespace Papers.arxiv_1911_08884

open scoped Topology NNReal ENNReal
open MeasureTheory PaperLib.MeasureTheory Set Filter Metric Function

/-! ### 1. Hölder Equicontinuity Estimate for the Katugampola Fractional Integral -/

private lemma katugampolaKernel_nonneg_of_pos {α ρ a t x : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a)
    (hx : x ∈ Ioo a t) :
    0 ≤ (t ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1) := by
  have hx0 : 0 ≤ x := le_trans ha hx.1.le
  have hsub : 0 ≤ t ^ ρ - x ^ ρ := sub_nonneg.mpr (Real.rpow_le_rpow hx0 hx.2.le hρ.le)
  exact mul_nonneg (Real.rpow_nonneg hsub _) (Real.rpow_nonneg hx0 _)

private lemma katugampolaKernel_integrableOn {α ρ a t : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (ha : 0 ≤ a) (hat : a ≤ t) :
    IntegrableOn (fun x ↦ (t ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) (Ioo a t) := by
  have hρ' : -1 < ρ - 1 := by linarith
  simpa [sub_add_cancel] using integrableOn_katugampolaKernel hρ' hα ha hat

private lemma katugampolaKernel_integral_eq {α ρ a t : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (ha : 0 ≤ a) (hat : a ≤ t) :
    ∫ x in Ioo a t, (t ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1) =
      (t ^ ρ - a ^ ρ) ^ α / (ρ * α) := by
  have hρ' : -1 < ρ - 1 := by linarith
  simpa [sub_add_cancel] using katugampolaIntegral_kernel_eq hρ' hα ha hat

/-- **Hölder Equicontinuity Estimate for `katugampolaFracIntegral`
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:792-815,1031-1045`)**:
For $0 < \alpha \le 1$, $\rho > 0$, $0 < a \le t_1 \le t_2 \le b$, and
$g : \mathbb{R} \to \mathbb{R}$ continuous on $[a, b]$ with $|g(s)| \le M$ on $(a, t_2)$
($M \ge 0$),
$$\left|I_{a^+}^{\alpha; \rho} g(t_1) - I_{a^+}^{\alpha; \rho} g(t_2)\right|
  \le \frac{2 \rho^{-\alpha} M}{\Gamma(\alpha + 1)} (t_2^\rho - t_1^\rho)^\alpha.$$ -/
theorem abs_katugampolaFracIntegral_sub_le_of_bound {α ρ a b t₁ t₂ M : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ) (ha : 0 < a)
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (ht₁₂ : t₁ ≤ t₂)
    (hg : ContinuousOn g (Icc a b)) (hM_nn : 0 ≤ M) (hM : ∀ s ∈ Ioo a t₂, |g s| ≤ M) :
    |katugampolaFracIntegral α ρ a g t₁ - katugampolaFracIntegral α ρ a g t₂| ≤
      2 * ρ ^ (-α) * M / Real.Gamma (α + 1) * (t₂ ^ ρ - t₁ ^ ρ) ^ α := by
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · simp [Real.zero_rpow hα0.ne']
  have hρ' : -1 < ρ - 1 := by linarith
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hat₁ : a ≤ t₁ := ht₁.1
  have hat₂ : a ≤ t₂ := ht₂.1
  have hsub_ioo : Ioo a t₁ ⊆ Ioo a t₂ := Ioo_subset_Ioo_right ht₁₂
  have hg_meas_t₂ : AEStronglyMeasurable g (volume.restrict (Ioo a t₂)) :=
    (hg.mono (Icc_subset_Icc_right ht₂.2)).aestronglyMeasurable measurableSet_Icc
      |>.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hg_meas_t₁ : AEStronglyMeasurable g (volume.restrict (Ioo a t₁)) :=
    hg_meas_t₂.mono_measure (Measure.restrict_mono hsub_ioo le_rfl)
  have hM_ae_t₂ : ∀ᵐ x ∂volume.restrict (Ioo a t₂), ‖g x‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]
    exact hM x hx
  have hM_ae_t₁ : ∀ᵐ x ∂volume.restrict (Ioo a t₁), ‖g x‖ ≤ M :=
    ae_restrict_of_ae_restrict_of_subset hsub_ioo hM_ae_t₂
  have hint_t₂ : IntegrableOn
      (fun x ↦ ((t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * g x) (Ioo a t₂) := by
    simpa [sub_add_cancel, smul_eq_mul] using
      hg_meas_t₂.katugampolaIntegrable_of_bound hρ' hα0 ha.le hat₂ hM_ae_t₂
  have hint_t₁ : IntegrableOn
      (fun x ↦ ((t₁ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * g x) (Ioo a t₁) := by
    simpa [sub_add_cancel, smul_eq_mul] using
      hg_meas_t₁.katugampolaIntegrable_of_bound hρ' hα0 ha.le hat₁ hM_ae_t₁
  have hint_t₂₁ : IntegrableOn
      (fun x ↦ ((t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * g x) (Ioo a t₁) :=
    hint_t₂.mono_set hsub_ioo
  have hint_t₁₂ : IntegrableOn
      (fun x ↦ ((t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * g x) (Ioo t₁ t₂) :=
    hint_t₂.mono_set (Ioo_subset_Ioo_left hat₁)
  have hsplit : ∫ x in Ioo a t₂, ((t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * g x =
      (∫ x in Ioo a t₁, ((t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * g x) +
        ∫ x in Ioo t₁ t₂, ((t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * g x := by
    let φg : ℝ → ℝ := fun x ↦ ((t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * g x
    have hiv₁ : IntervalIntegrable φg volume a t₁ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hat₁).mpr hint_t₂₁
    have hiv₂ : IntervalIntegrable φg volume t₁ t₂ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁₂).mpr hint_t₁₂
    have hadj := intervalIntegral.integral_add_adjacent_intervals hiv₁ hiv₂
    rw [intervalIntegral.integral_of_le hat₂, intervalIntegral.integral_of_le hat₁,
      intervalIntegral.integral_of_le ht₁₂,
      integral_Ioc_eq_integral_Ioo (μ := volume),
      integral_Ioc_eq_integral_Ioo (μ := volume),
      integral_Ioc_eq_integral_Ioo (μ := volume)] at hadj
    exact hadj.symm
  rw [katugampolaFracIntegral_eq_katugampolaIntegral hρ ha.le,
    katugampolaFracIntegral_eq_katugampolaIntegral hρ ha.le,
    katugampolaIntegral_def, katugampolaIntegral_def]
  simp only [sub_add_cancel, smul_eq_mul]
  rw [← mul_sub, abs_mul,
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg hρ.le _) hΓ.le),
    hsplit, sub_add_eq_sub_sub, ← integral_sub hint_t₁ hint_t₂₁]
  have hnorm1 : |∫ x in Ioo a t₁, (((t₁ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * g x -
      ((t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * g x)| ≤
      ∫ x in Ioo a t₁, ((t₁ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1) -
        (t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * M := by
    have hk_sub : IntegrableOn (fun x ↦ ((t₁ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1) -
        (t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * M) (Ioo a t₁) :=
      ((katugampolaKernel_integrableOn hα0 hρ ha.le hat₁).sub
        ((katugampolaKernel_integrableOn hα0 hρ ha.le hat₂).mono_set hsub_ioo)).mul_const M
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hk_sub ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    have hx_pos : 0 < x := lt_trans ha hx.1
    have hsub1 : 0 < t₁ ^ ρ - x ^ ρ := sub_pos.mpr (Real.rpow_lt_rpow hx_pos.le hx.2 hρ)
    have hsub_le : t₁ ^ ρ - x ^ ρ ≤ t₂ ^ ρ - x ^ ρ :=
      sub_le_sub_right (Real.rpow_le_rpow (le_trans ha.le hat₁) ht₁₂ hρ.le) _
    have hdiff_k : 0 ≤ (t₁ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1) -
        (t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1) := by
      rw [← sub_mul]
      refine mul_nonneg (sub_nonneg.mpr ?_) (Real.rpow_nonneg hx_pos.le _)
      exact Real.rpow_le_rpow_of_nonpos hsub1 hsub_le (by linarith)
    rw [abs_of_nonneg hdiff_k]
    exact mul_le_mul_of_nonneg_left (hM x (hsub_ioo hx)) hdiff_k
  have hnorm2 : |∫ x in Ioo t₁ t₂, ((t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * g x| ≤
      ∫ x in Ioo t₁ t₂, ((t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * M := by
    have hk_st := ((katugampolaKernel_integrableOn hα0 hρ ha.le hat₂).mono_set
      (Ioo_subset_Ioo_left hat₁)).mul_const M
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hk_st ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_at₂ : x ∈ Ioo a t₂ := ⟨lt_of_le_of_lt hat₁ hx.1, hx.2⟩
    have hk_nn := katugampolaKernel_nonneg_of_pos (α := α) hρ ha.le hx_at₂
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
    exact mul_le_mul_of_nonneg_left (hM x hx_at₂) hk_nn
  have hsplit_k : ∫ x in Ioo a t₁, (t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1) =
      (t₂ ^ ρ - a ^ ρ) ^ α / (ρ * α) - (t₂ ^ ρ - t₁ ^ ρ) ^ α / (ρ * α) := by
    have hk_all := katugampolaKernel_integral_eq hα0 hρ ha.le hat₂
    have hk_t₂ := katugampolaKernel_integrableOn hα0 hρ ha.le hat₂
    have hs_eq := katugampolaKernel_integral_eq hα0 hρ (le_trans ha.le hat₁) ht₁₂
    let φk : ℝ → ℝ := fun x ↦ (t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)
    have hiv₁ : IntervalIntegrable φk volume a t₁ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hat₁).mpr (hk_t₂.mono_set hsub_ioo)
    have hiv₂ : IntervalIntegrable φk volume t₁ t₂ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁₂).mpr
        (hk_t₂.mono_set (Ioo_subset_Ioo_left hat₁))
    have hunion : ∫ x in Ioo a t₂, φk x = (∫ x in Ioo a t₁, φk x) + ∫ x in Ioo t₁ t₂, φk x := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals hiv₁ hiv₂
      rw [intervalIntegral.integral_of_le hat₂, intervalIntegral.integral_of_le hat₁,
        intervalIntegral.integral_of_le ht₁₂,
        integral_Ioc_eq_integral_Ioo (μ := volume),
        integral_Ioc_eq_integral_Ioo (μ := volume),
        integral_Ioc_eq_integral_Ioo (μ := volume)] at hadj
      exact hadj.symm
    linarith
  have h1_eval : ∫ x in Ioo a t₁, ((t₁ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1) -
      (t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * M =
      ((t₁ ^ ρ - a ^ ρ) ^ α - (t₂ ^ ρ - a ^ ρ) ^ α + (t₂ ^ ρ - t₁ ^ ρ) ^ α) / (ρ * α) * M := by
    rw [integral_mul_const, integral_sub
      (katugampolaKernel_integrableOn hα0 hρ ha.le hat₁)
      ((katugampolaKernel_integrableOn hα0 hρ ha.le hat₂).mono_set hsub_ioo),
      hsplit_k, katugampolaKernel_integral_eq hα0 hρ ha.le hat₁]
    ring
  have h2_eval : ∫ x in Ioo t₁ t₂, ((t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * M =
      (t₂ ^ ρ - t₁ ^ ρ) ^ α / (ρ * α) * M := by
    rw [integral_mul_const, katugampolaKernel_integral_eq hα0 hρ (le_trans ha.le hat₁) ht₁₂]
  have hmono_a : (t₁ ^ ρ - a ^ ρ) ^ α ≤ (t₂ ^ ρ - a ^ ρ) ^ α :=
    Real.rpow_le_rpow (sub_nonneg.mpr (Real.rpow_le_rpow ha.le hat₁ hρ.le))
      (sub_le_sub_right (Real.rpow_le_rpow (le_trans ha.le hat₁) ht₁₂ hρ.le) _) hα0.le
  have htri : |(∫ x in Ioo a t₁, (((t₁ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * g x -
      ((t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * g x)) -
      ∫ x in Ioo t₁ t₂, ((t₂ ^ ρ - x ^ ρ) ^ (α - 1) * x ^ (ρ - 1)) * g x| ≤
      2 * (t₂ ^ ρ - t₁ ^ ρ) ^ α / (ρ * α) * M := by
    calc
      |_ - _| ≤ |∫ x in Ioo a t₁, _| + |∫ x in Ioo t₁ t₂, _| := abs_sub _ _
      _ ≤ _ + _ := add_le_add hnorm1 hnorm2
      _ = (2 * (t₂ ^ ρ - t₁ ^ ρ) ^ α - ((t₂ ^ ρ - a ^ ρ) ^ α - (t₁ ^ ρ - a ^ ρ) ^ α)) /
            (ρ * α) * M := by
          rw [h1_eval, h2_eval]
          ring
      _ ≤ 2 * (t₂ ^ ρ - t₁ ^ ρ) ^ α / (ρ * α) * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM_nn
          refine div_le_div_of_nonneg_right ?_ (mul_pos hρ hα0).le
          linarith
  calc
    ρ ^ (1 - α) / Real.Gamma α * |_ - _|
      ≤ ρ ^ (1 - α) / Real.Gamma α * (2 * (t₂ ^ ρ - t₁ ^ ρ) ^ α / (ρ * α) * M) :=
        mul_le_mul_of_nonneg_left htri (div_nonneg (Real.rpow_nonneg hρ.le _) hΓ.le)
    _ = 2 * ρ ^ (-α) * M / Real.Gamma (α + 1) * (t₂ ^ ρ - t₁ ^ ρ) ^ α := by
        have hrpow : ρ ^ (1 - α) = ρ * ρ ^ (-α) := by
          rw [sub_eq_add_neg, Real.rpow_add hρ, Real.rpow_one]
        rw [Real.Gamma_add_one hα0.ne', hrpow]
        have hne1 : ρ ≠ 0 := hρ.ne'
        have hne2 : α ≠ 0 := hα0.ne'
        have hne3 : Real.Gamma α ≠ 0 := hΓ.ne'
        field_simp [hne1, hne2, hne3]

/-- Symmetric form of `abs_katugampolaFracIntegral_sub_le_of_bound` for arbitrary
$t_1, t_2 \in [a, b]$. -/
theorem abs_katugampolaFracIntegral_sub_le_abs_rpow_of_bound {α ρ a b t₁ t₂ M : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ) (ha : 0 < a)
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b)
    (hg : ContinuousOn g (Icc a b)) (hM_nn : 0 ≤ M) (hM : ∀ s ∈ Ioo a b, |g s| ≤ M) :
    |katugampolaFracIntegral α ρ a g t₁ - katugampolaFracIntegral α ρ a g t₂| ≤
      2 * ρ ^ (-α) * M / Real.Gamma (α + 1) * |t₂ ^ ρ - t₁ ^ ρ| ^ α := by
  rcases le_total t₁ t₂ with h12 | h21
  · have hsub : 0 ≤ t₂ ^ ρ - t₁ ^ ρ :=
      sub_nonneg.mpr (Real.rpow_le_rpow (le_trans ha.le ht₁.1) h12 hρ.le)
    rw [abs_of_nonneg hsub]
    exact abs_katugampolaFracIntegral_sub_le_of_bound hα0 hα1 hρ ha ht₁ ht₂ h12 hg hM_nn
      (fun s hs ↦ hM s ⟨hs.1, hs.2.trans_le ht₂.2⟩)
  · have hsub : 0 ≤ t₁ ^ ρ - t₂ ^ ρ :=
      sub_nonneg.mpr (Real.rpow_le_rpow (le_trans ha.le ht₂.1) h21 hρ.le)
    rw [abs_sub_comm (katugampolaFracIntegral α ρ a g t₁),
      abs_sub_comm (t₂ ^ ρ), abs_of_nonneg hsub]
    exact abs_katugampolaFracIntegral_sub_le_of_bound hα0 hα1 hρ ha ht₂ ht₁ h21 hg hM_nn
      (fun s hs ↦ hM s ⟨hs.1, hs.2.trans_le ht₁.2⟩)

/-! ### 2. Splitting $T = T_1 + T_2$, Operator Continuity, and Arzelà–Ascoli Compactness -/

/-- The integral part $T_2 : \mathcal{C}([a, b], \mathbb{R}) \to \mathcal{C}([a, b], \mathbb{R})$
of the fixed-point operator $T$, defined by
$$T_2 y(t) = I_{a^+}^{\alpha; \rho} (f(\cdot, y(\cdot)))(t)
  = \frac{\rho^{1-\alpha}}{\Gamma(\alpha)} \int_a^t s^{\rho-1}(t^\rho - s^\rho)^{\alpha-1}
    f(s, y(s))\,ds$$
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:958-961`). -/
noncomputable def antiPeriodicCKOperatorPart2 (α ρ a b : ℝ)
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (y : C(Icc a b, ℝ)) : C(Icc a b, ℝ) :=
  ⟨(Icc a b).domRestrict
      (katugampolaFracIntegral α ρ a (fun s ↦ f s (extendIcc y s))),
    by
      have hψ : IsIncreasingC1On a b (katugampolaScale ρ a) :=
        isIncreasingC1On_katugampolaScale hρ ha hab
      have hfy_cont : ContinuousOn (fun s ↦ f s (extendIcc y s)) (Icc a b) :=
        hf.comp (continuousOn_id.prodMk (continuousOn_extendIcc y))
          (fun s hs ↦ ⟨hs, mem_univ _⟩)
      have hI_cont : ContinuousOn
          (katugampolaFracIntegral α ρ a (fun s ↦ f s (extendIcc y s))) (Icc a b) :=
        (continuousOn_psiRiemannLiouvilleIntegral hα hψ hfy_cont).congr fun s _ ↦
          katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha _
      exact continuousOn_iff_continuous_domRestrict.mp hI_cont⟩

/-- Pointwise evaluation of `antiPeriodicCKOperatorPart2`. -/
@[simp]
lemma antiPeriodicCKOperatorPart2_apply {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (y : C(Icc a b, ℝ)) (t : Icc a b) :
    antiPeriodicCKOperatorPart2 α ρ a b hα hρ ha hab f hf y t =
      katugampolaFracIntegral α ρ a (fun s ↦ f s (extendIcc y s)) t := by
  rfl

/-- The constant boundary-value part
$T_1 : \mathcal{C}([a, b], \mathbb{R}) \to \mathcal{C}([a, b], \mathbb{R})$ of the fixed-point
operator $T$, defined by
$$T_1 y(t) = -\frac{1}{2} I_{a^+}^{\alpha; \rho} (f(\cdot, y(\cdot)))(b)
  = -\frac{1}{2} \frac{\rho^{1-\alpha}}{\Gamma(\alpha)}
    \int_a^b s^{\rho-1}(b^\rho - s^\rho)^{\alpha-1} f(s, y(s))\,ds$$
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:953-956`). -/
noncomputable def antiPeriodicCKOperatorPart1 (α ρ a b : ℝ)
    (_hα : 0 < α) (_hρ : 0 < ρ) (_ha : 0 < a) (_hab : a < b)
    (f : ℝ → ℝ → ℝ) (_hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (y : C(Icc a b, ℝ)) : C(Icc a b, ℝ) :=
  ContinuousMap.const (Icc a b)
    (-(1 / 2) * katugampolaFracIntegral α ρ a (fun s ↦ f s (extendIcc y s)) b)

/-- Pointwise evaluation of `antiPeriodicCKOperatorPart1`. -/
@[simp]
lemma antiPeriodicCKOperatorPart1_apply {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (y : C(Icc a b, ℝ)) (t : Icc a b) :
    antiPeriodicCKOperatorPart1 α ρ a b hα hρ ha hab f hf y t =
      -(1 / 2) * katugampolaFracIntegral α ρ a (fun s ↦ f s (extendIcc y s)) b := by
  rfl

/-- Decomposition $T y = T_1 y + T_2 y$ of the nonlinear anti-periodic Caputo–Katugampola operator
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:950-961`). -/
theorem antiPeriodicCKOperator_eq_part1_add_part2 {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (y : C(Icc a b, ℝ)) :
    antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y =
      antiPeriodicCKOperatorPart1 α ρ a b hα hρ ha hab f hf y +
        antiPeriodicCKOperatorPart2 α ρ a b hα hρ ha hab f hf y := by
  ext t
  rw [ContinuousMap.add_apply, antiPeriodicCKOperator_apply,
    antiPeriodicCKOperatorPart1_apply, antiPeriodicCKOperatorPart2_apply,
    linearAntiPeriodicCKSolution_def]

/-- Pointwise difference identity $(T y)(t_1) - (T y)(t_2) = (T_2 y)(t_1) - (T_2 y)(t_2)$. -/
theorem antiPeriodicCKOperator_sub_apply_eq_part2 {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (y : C(Icc a b, ℝ)) (t₁ t₂ : Icc a b) :
    antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y t₁ -
      antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y t₂ =
      katugampolaFracIntegral α ρ a (fun s ↦ f s (extendIcc y s)) t₁ -
        katugampolaFracIntegral α ρ a (fun s ↦ f s (extendIcc y s)) t₂ := by
  rw [antiPeriodicCKOperator_eq_part1_add_part2, ContinuousMap.add_apply, ContinuousMap.add_apply,
    antiPeriodicCKOperatorPart1_apply, antiPeriodicCKOperatorPart1_apply,
    antiPeriodicCKOperatorPart2_apply, antiPeriodicCKOperatorPart2_apply]
  ring

/-- Uniform continuity of the Nemytskii composition $y \mapsto f(\cdot, y(\cdot))$ leads to
continuity of the integral operator $T_2 : \mathcal{C}([a, b], \mathbb{R}) \to
\mathcal{C}([a, b], \mathbb{R})$. -/
theorem continuous_antiPeriodicCKOperatorPart2 {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    Continuous (antiPeriodicCKOperatorPart2 α ρ a b hα hρ ha hab f hf) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  let C : ℝ := ((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)
  have hsub : 0 < b ^ ρ - a ^ ρ := sub_pos.mpr (Real.rpow_lt_rpow ha.le hab hρ)
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hC_pos : 0 < C := div_pos (Real.rpow_pos_of_pos (div_pos hsub hρ) _) hG
  let R : ℝ := ‖y₀‖ + 1
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-R) R
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Icc a b ×ˢ univ := prod_mono Subset.rfl (subset_univ _)
  have hf_uc : UniformContinuousOn (Function.uncurry f) K :=
    IsCompact.uniformContinuousOn_of_continuous hK_comp (hf.mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at hf_uc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hf_uc (ε / (2 * C)) (div_pos hε (by linarith))
  refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀_pos, fun y hy ↦ ?_⟩
  have hy_lt1 : dist y y₀ < 1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hy_ltδ : dist y y₀ < δ₀ := lt_of_lt_of_le hy (min_le_right _ _)
  have hy_norm : ‖y‖ ≤ R := by
    have h1 : ‖y‖ ≤ ‖y₀‖ + dist y y₀ := by
      rw [dist_eq_norm]
      simpa using norm_add_le y₀ (y - y₀)
    linarith
  have hψ : IsIncreasingC1On a b (katugampolaScale ρ a) :=
    isIncreasingC1On_katugampolaScale hρ ha hab
  let g : ℝ → ℝ := fun s ↦ f s (extendIcc y s)
  let g₀ : ℝ → ℝ := fun s ↦ f s (extendIcc y₀ s)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hf.comp (continuousOn_id.prodMk (continuousOn_extendIcc y)) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hg₀_cont : ContinuousOn g₀ (Icc a b) :=
    hf.comp (continuousOn_id.prodMk (continuousOn_extendIcc y₀)) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hdiff_le : ∀ s ∈ Icc a b, |g s - g₀ s| ≤ ε / (2 * C) := by
    intro s hs
    have hys : (s, extendIcc y s) ∈ K := by
      refine ⟨hs, abs_le.mp ?_⟩
      rw [extendIcc_of_mem y hs]
      exact (ContinuousMap.norm_coe_le_norm y ⟨s, hs⟩).trans hy_norm
    have hy₀s : (s, extendIcc y₀ s) ∈ K := by
      refine ⟨hs, abs_le.mp ?_⟩
      rw [extendIcc_of_mem y₀ hs]
      exact (ContinuousMap.norm_coe_le_norm y₀ ⟨s, hs⟩).trans (by dsimp [R]; linarith)
    have hdist_pt : dist (s, extendIcc y s) (s, extendIcc y₀ s) < δ₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg),
        extendIcc_of_mem y hs, extendIcc_of_mem y₀ hs, Real.dist_eq,
        ← ContinuousMap.sub_apply]
      exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (y - y₀) ⟨s, hs⟩)
        (by rwa [← dist_eq_norm])
    exact (hδ₀ (s, extendIcc y s) hys (s, extendIcc y₀ s) hy₀s hdist_pt).le
  have hnorm_le :
      ‖antiPeriodicCKOperatorPart2 α ρ a b hα hρ ha hab f hf y -
        antiPeriodicCKOperatorPart2 α ρ a b hα hρ ha hab f hf y₀‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (by linarith)]
    intro t
    rw [ContinuousMap.sub_apply, antiPeriodicCKOperatorPart2_apply,
      antiPeriodicCKOperatorPart2_apply, Real.norm_eq_abs]
    have hI_sub :
        katugampolaFracIntegral α ρ a g t - katugampolaFracIntegral α ρ a g₀ t =
          katugampolaFracIntegral α ρ a (fun s ↦ g s - g₀ s) t := by
      rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
        katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
        katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha]
      exact (psiRiemannLiouvilleIntegral_sub
        (ContinuousOn.psiRiemannLiouvilleIntegrable hα hψ hg_cont t.2)
        (ContinuousOn.psiRiemannLiouvilleIntegrable hα hψ hg₀_cont t.2)).symm
    rw [hI_sub]
    have hEst := abs_katugampolaFracIntegral_le_of_bound hα hρ ha hab t.2
      (div_nonneg hε.le (by linarith))
      (fun s hs ↦ hdiff_le s ⟨hs.1.le, hs.2.le.trans t.2.2⟩)
    calc
      |katugampolaFracIntegral α ρ a (fun s ↦ g s - g₀ s) t|
        ≤ ε / (2 * C) * C := hEst
      _ = ε / 2 := by
          have hC_ne : C ≠ 0 := hC_pos.ne'
          field_simp [hC_ne]
  rw [dist_eq_norm]
  linarith

/-- Continuity of the boundary-term operator $T_1 : \mathcal{C}([a, b], \mathbb{R}) \to
\mathcal{C}([a, b], \mathbb{R})$. -/
theorem continuous_antiPeriodicCKOperatorPart1 {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    Continuous (antiPeriodicCKOperatorPart1 α ρ a b hα hρ ha hab f hf) := by
  have hconst_cont : Continuous (ContinuousMap.const (Icc a b) : ℝ → C(Icc a b, ℝ)) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun c₁ c₂ ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq,
      ContinuousMap.norm_le _ (abs_nonneg _)]
    intro t
    exact le_rfl
  have h1 : antiPeriodicCKOperatorPart1 α ρ a b hα hρ ha hab f hf =
      fun y ↦ ContinuousMap.const (Icc a b)
        (-(1 / 2) * antiPeriodicCKOperatorPart2 α ρ a b hα hρ ha hab f hf y
          ⟨b, ⟨hab.le, le_rfl⟩⟩) := by
    ext y t
    rfl
  rw [h1]
  refine hconst_cont.comp (continuous_const.mul ?_)
  exact (continuous_eval_const ⟨b, ⟨hab.le, le_rfl⟩⟩).comp
    (continuous_antiPeriodicCKOperatorPart2 hα hρ ha hab f hf)

/-- Continuity of the full fixed-point operator $T : \mathcal{C}([a, b], \mathbb{R}) \to
\mathcal{C}([a, b], \mathbb{R})$. -/
theorem continuous_antiPeriodicCKOperator {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    Continuous (antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf) := by
  have h1 : antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf =
      fun y ↦ antiPeriodicCKOperatorPart1 α ρ a b hα hρ ha hab f hf y +
        antiPeriodicCKOperatorPart2 α ρ a b hα hρ ha hab f hf y := by
    ext y t
    rw [antiPeriodicCKOperator_eq_part1_add_part2]
  rw [h1]
  exact (continuous_antiPeriodicCKOperatorPart1 hα hρ ha hab f hf).add
    (continuous_antiPeriodicCKOperatorPart2 hα hρ ha hab f hf)

/-- General Arzelà–Ascoli compactness criterion on $\mathcal{C}([a, b], \mathbb{R})$ for families
with a uniform $L^\infty$ bound and a uniform $(t_2^\rho - t_1^\rho)^\alpha$ Hölder modulus. -/
private lemma isCompact_closure_image_of_holder_scale {α a b B C : ℝ} (ρ : ℝ)
    (hα : 0 < α) (ha : 0 < a)
    {S : Set C(Icc a b, ℝ)} {F : C(Icc a b, ℝ) → C(Icc a b, ℝ)}
    (hnorm : ∀ y ∈ S, ‖F y‖ ≤ B)
    (hmod : ∀ y ∈ S, ∀ t₁ t₂ : Icc a b,
      |F y t₁ - F y t₂| ≤ C * |(t₂ : ℝ) ^ ρ - (t₁ : ℝ) ^ ρ| ^ α) :
    IsCompact (closure (F '' S)) := by
  rw [image_eq_range]
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous ?_ ?_
  · intro t₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    let φ : Icc a b → ℝ := fun t ↦ C * |(t : ℝ) ^ ρ - (t₀ : ℝ) ^ ρ| ^ α
    have hφ_cont : Continuous φ := by
      refine continuous_const.mul (Continuous.rpow_const (Continuous.abs (Continuous.sub ?_
        continuous_const)) (fun _ ↦ Or.inr hα.le))
      exact Continuous.rpow_const continuous_subtype_val
        (fun t ↦ Or.inl (lt_of_lt_of_le ha t.2.1).ne')
    have hφ_zero : φ t₀ = 0 := by
      dsimp [φ]
      rw [sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero]
    have hφ_tend : Tendsto φ (𝓝 t₀) (𝓝 0) := by
      rw [← hφ_zero]
      exact hφ_cont.continuousAt
    filter_upwards [hφ_tend.eventually (gt_mem_nhds hε)] with t ht y
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hmod y.1 y.2 t₀ t) ht
  · intro t
    refine ⟨Icc (-B) B, isCompact_Icc, fun y ↦ abs_le.mp ?_⟩
    exact (ContinuousMap.norm_coe_le_norm (F y.1) t).trans (hnorm y.1 y.2)

/-! ### 3. Theorem 3.5: Existence via Leray–Schauder Nonlinear Alternative -/

/-- **Theorem 3.5, Step 1 (Uniform Bound on Bounded Balls,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:750-781`)**:
Under hypothesis $(H_2)$, where $\psi : \mathbb{R} \to \mathbb{R}$ is nondecreasing and
continuous on $[0, \infty)$ with $\psi \ge 0$ on $[0, \infty)$ and
$\eta \in \mathcal{C}([a, b], \mathbb{R})$ with $\eta \ge 0$ satisfies
$|f(t, x)| \le \eta(t) \psi(|x|)$ for all $t \in [a, b]$ and $x \in \mathbb{R}$, every
$y \in \mathcal{B}_r$ ($r \ge 0$) satisfies
$$\|T y\| \le \mathcal{N} \|\eta\| \psi(\|y\|) \le \mathcal{N} \|\eta\| \psi(r).$$ -/
theorem norm_antiPeriodicCKOperator_le_of_growth {α ρ a b r : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (ψ : ℝ → ℝ) (hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x) (hψ_mono : MonotoneOn ψ (Ici 0))
    (hψ_cont : ContinuousOn ψ (Ici 0))
    (η : C(Icc a b, ℝ)) (hη_nn : ∀ t, 0 ≤ η t)
    (hgrowth : ∀ t : Icc a b, ∀ x : ℝ, |f t x| ≤ η t * ψ |x|)
    (hr : 0 ≤ r) {y : C(Icc a b, ℝ)} (hy : y ∈ closedBall (0 : C(Icc a b, ℝ)) r) :
    ‖antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y‖ ≤
      ckBoundConst α ρ a b * ‖η‖ * ψ ‖y‖ ∧
    ckBoundConst α ρ a b * ‖η‖ * ψ ‖y‖ ≤
      ckBoundConst α ρ a b * ‖η‖ * ψ r := by
  rw [mem_closedBall_zero_iff] at hy
  have hN_pos : 0 < ckBoundConst α ρ a b := ckBoundConst_pos hα hρ ha.le hab
  have hψy_nn : 0 ≤ ψ ‖y‖ := hψ_nn ‖y‖ (norm_nonneg y)
  let dom : C(Icc a b, ℝ) :=
    ⟨fun t ↦ η t * ψ |y t|,
      η.continuous.mul
        (hψ_cont.comp_continuous (continuous_abs.comp y.continuous) fun _ ↦ abs_nonneg _)⟩
  have hdom_norm : ‖dom‖ ≤ ‖η‖ * ψ ‖y‖ := by
    rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg η) hψy_nn)]
    intro t
    have hdom_nn : 0 ≤ η t * ψ |y t| :=
      mul_nonneg (hη_nn t) (hψ_nn |y t| (abs_nonneg _))
    rw [Real.norm_eq_abs]
    change |η t * ψ (|y t|)| ≤ ‖η‖ * ψ ‖y‖
    rw [abs_of_nonneg hdom_nn]
    exact mul_le_mul
      ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm η t))
      (hψ_mono (abs_nonneg _) (norm_nonneg y) (ContinuousMap.norm_coe_le_norm y t))
      (hψ_nn |y t| (abs_nonneg _)) (norm_nonneg η)
  have h1 : ‖antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y‖ ≤
      ckBoundConst α ρ a b * ‖η‖ * ψ ‖y‖ := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    rw [Real.norm_eq_abs, antiPeriodicCKOperator_apply, mul_assoc]
    refine abs_linearAntiPeriodicCKSolution_le hα hρ ha hab t.2 (by positivity) fun s hs ↦ ?_
    have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs
    calc
      |f s (extendIcc y s)|
        ≤ η ⟨s, hs_cc⟩ * ψ |extendIcc y s| := hgrowth ⟨s, hs_cc⟩ (extendIcc y s)
      _ = dom ⟨s, hs_cc⟩ := by
          dsimp [dom]
          rw [extendIcc_of_mem y hs_cc]
      _ ≤ ‖dom‖ := (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm dom ⟨s, hs_cc⟩)
      _ ≤ ‖η‖ * ψ ‖y‖ := hdom_norm
  refine ⟨h1, ?_⟩
  exact mul_le_mul_of_nonneg_left (hψ_mono (norm_nonneg y) hr hy)
    (mul_nonneg hN_pos.le (norm_nonneg η))

/-- **Theorem 3.5, Step 2 (Equicontinuity Estimate on $\mathcal{B}_r$,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:783-826`)**:
Under hypothesis $(H_2)$, for any $r \ge 0$, $y \in \mathcal{B}_r$, and $t_1, t_2 \in [a, b]$ with
$t_1 \le t_2$,
$$|T y(t_1) - T y(t_2)|
  \le \frac{2 \rho^{-\alpha} \|\eta\| \psi(r)}{\Gamma(\alpha + 1)}
  (t_2^\rho - t_1^\rho)^\alpha.$$ -/
theorem abs_antiPeriodicCKOperator_sub_le_of_growth {α ρ a b r : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (ψ : ℝ → ℝ) (hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x) (hψ_mono : MonotoneOn ψ (Ici 0))
    (η : C(Icc a b, ℝ)) (hη_nn : ∀ t, 0 ≤ η t)
    (hgrowth : ∀ t : Icc a b, ∀ x : ℝ, |f t x| ≤ η t * ψ |x|)
    (hr : 0 ≤ r) {y : C(Icc a b, ℝ)} (hy : y ∈ closedBall (0 : C(Icc a b, ℝ)) r)
    {t₁ t₂ : Icc a b} (ht₁₂ : (t₁ : ℝ) ≤ t₂) :
    |antiPeriodicCKOperator α ρ a b hα0 hρ ha hab f hf y t₁ -
      antiPeriodicCKOperator α ρ a b hα0 hρ ha hab f hf y t₂| ≤
      2 * ρ ^ (-α) * (‖η‖ * ψ r) / Real.Gamma (α + 1) *
        ((t₂ : ℝ) ^ ρ - (t₁ : ℝ) ^ ρ) ^ α := by
  rw [mem_closedBall_zero_iff] at hy
  rw [antiPeriodicCKOperator_sub_apply_eq_part2]
  have hfy_cont : ContinuousOn (fun s ↦ f s (extendIcc y s)) (Icc a b) :=
    hf.comp (continuousOn_id.prodMk (continuousOn_extendIcc y)) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hψr_nn : 0 ≤ ψ r := hψ_nn r hr
  refine abs_katugampolaFracIntegral_sub_le_of_bound hα0 hα1 hρ ha t₁.2 t₂.2 ht₁₂ hfy_cont
    (mul_nonneg (norm_nonneg η) hψr_nn) fun s hs ↦ ?_
  have hs_cc : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans t₂.2.2⟩
  have hys_le : |extendIcc y s| ≤ r := by
    rw [extendIcc_of_mem y hs_cc]
    exact (ContinuousMap.norm_coe_le_norm y ⟨s, hs_cc⟩).trans hy
  have hψ_le : ψ |extendIcc y s| ≤ ψ r := hψ_mono (abs_nonneg _) hr hys_le
  have hη_le : η ⟨s, hs_cc⟩ ≤ ‖η‖ :=
    (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm η ⟨s, hs_cc⟩)
  calc
    |f s (extendIcc y s)|
      ≤ η ⟨s, hs_cc⟩ * ψ |extendIcc y s| := hgrowth ⟨s, hs_cc⟩ (extendIcc y s)
    _ ≤ η ⟨s, hs_cc⟩ * ψ r := mul_le_mul_of_nonneg_left hψ_le (hη_nn ⟨s, hs_cc⟩)
    _ ≤ ‖η‖ * ψ r := mul_le_mul_of_nonneg_right hη_le hψr_nn

/-- Relative compactness of $T(\mathcal{B}_r)$ in $\mathcal{C}([a, b], \mathbb{R})$ via the
Arzelà–Ascoli theorem under hypothesis $(H_2)$
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:825-826`). -/
theorem isCompact_closure_image_antiPeriodicCKOperator_closedBall {α ρ a b r : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (ψ : ℝ → ℝ) (hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x) (hψ_mono : MonotoneOn ψ (Ici 0))
    (hψ_cont : ContinuousOn ψ (Ici 0))
    (η : C(Icc a b, ℝ)) (hη_nn : ∀ t, 0 ≤ η t)
    (hgrowth : ∀ t : Icc a b, ∀ x : ℝ, |f t x| ≤ η t * ψ |x|)
    (hr : 0 ≤ r) :
    IsCompact (closure
      (antiPeriodicCKOperator α ρ a b hα0 hρ ha hab f hf ''
        closedBall (0 : C(Icc a b, ℝ)) r)) := by
  refine isCompact_closure_image_of_holder_scale ρ hα0 ha
    (B := ckBoundConst α ρ a b * ‖η‖ * ψ r)
    (C := 2 * ρ ^ (-α) * (‖η‖ * ψ r) / Real.Gamma (α + 1))
    (fun y hy ↦
      (norm_antiPeriodicCKOperator_le_of_growth hα0 hρ ha hab f hf ψ hψ_nn hψ_mono hψ_cont
        η hη_nn hgrowth hr hy).1.trans
      (norm_antiPeriodicCKOperator_le_of_growth hα0 hρ ha hab f hf ψ hψ_nn hψ_mono hψ_cont
        η hη_nn hgrowth hr hy).2)
    fun y hy t₁ t₂ ↦ ?_
  rcases le_total (t₁ : ℝ) t₂ with h12 | h21
  · have hsub : 0 ≤ (t₂ : ℝ) ^ ρ - (t₁ : ℝ) ^ ρ :=
      sub_nonneg.mpr (Real.rpow_le_rpow (le_trans ha.le t₁.2.1) h12 hρ.le)
    rw [abs_of_nonneg hsub]
    exact abs_antiPeriodicCKOperator_sub_le_of_growth hα0 hα1 hρ ha hab f hf ψ hψ_nn hψ_mono
      η hη_nn hgrowth hr hy h12
  · have hsub : 0 ≤ (t₁ : ℝ) ^ ρ - (t₂ : ℝ) ^ ρ :=
      sub_nonneg.mpr (Real.rpow_le_rpow (le_trans ha.le t₂.2.1) h21 hρ.le)
    rw [abs_sub_comm (antiPeriodicCKOperator α ρ a b hα0 hρ ha hab f hf y t₁),
      abs_sub_comm ((t₂ : ℝ) ^ ρ), abs_of_nonneg hsub]
    exact abs_antiPeriodicCKOperator_sub_le_of_growth hα0 hα1 hρ ha hab f hf ψ hψ_nn hψ_mono
      η hη_nn hgrowth hr hy h21

/-- **Theorem 3.5, Step 3 (A Priori Boundary Estimate for $y = \lambda T y$,
Equations `\label{E3'}` and `\label{E1'}`,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:828-871`)**:
Under hypotheses $(H_2)$ and $(H_3)$ ($\frac{\mathcal{N} \|\eta\| \psi(M)}{M} < 1$ with $M > 0$),
any $y \in \mathcal{C}([a, b], \mathbb{R})$ satisfying $y = \lambda T y$ for some
$\lambda \in (0, 1)$ satisfies $\|y\| \ne M$. -/
theorem norm_ne_of_eq_smul_antiPeriodicCKOperator {α ρ a b M : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (ψ : ℝ → ℝ) (hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x) (hψ_mono : MonotoneOn ψ (Ici 0))
    (hψ_cont : ContinuousOn ψ (Ici 0))
    (η : C(Icc a b, ℝ)) (hη_nn : ∀ t, 0 ≤ η t)
    (hgrowth : ∀ t : Icc a b, ∀ x : ℝ, |f t x| ≤ η t * ψ |x|)
    (hM_pos : 0 < M) (hM_bound : ckBoundConst α ρ a b * ‖η‖ * ψ M / M < 1)
    {y : C(Icc a b, ℝ)} {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hy : y = lam • antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y) :
    ‖y‖ ≠ M := by
  intro hyM
  have hy_ball : y ∈ closedBall (0 : C(Icc a b, ℝ)) M := by
    rw [mem_closedBall_zero_iff, hyM]
  have hTy_le : ‖antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y‖ ≤
      ckBoundConst α ρ a b * ‖η‖ * ψ M := by
    have h1 := (norm_antiPeriodicCKOperator_le_of_growth hα hρ ha hab f hf ψ hψ_nn hψ_mono
      hψ_cont η hη_nn hgrowth hM_pos.le hy_ball).1
    rwa [hyM] at h1
  have hy_norm : ‖y‖ = lam * ‖antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y‖ := by
    nth_rw 1 [hy]
    rw [norm_smul, Real.norm_of_nonneg hlam.1.le]
  have hy_le : ‖y‖ ≤ ckBoundConst α ρ a b * ‖η‖ * ψ M := by
    calc
      ‖y‖ = lam * ‖antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y‖ := hy_norm
      _ ≤ 1 * ‖antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y‖ :=
          mul_le_mul_of_nonneg_right hlam.2.le (norm_nonneg _)
      _ = ‖antiPeriodicCKOperator α ρ a b hα hρ ha hab f hf y‖ := one_mul _
      _ ≤ ckBoundConst α ρ a b * ‖η‖ * ψ M := hTy_le
  have hltM : ckBoundConst α ρ a b * ‖η‖ * ψ M < M := by
    rwa [div_lt_one hM_pos] at hM_bound
  linarith

/-- **Theorem 3.5 (`\label{Th2}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:700-875`)**:
Assume that $f : [a, b] \times \mathbb{R} \to \mathbb{R}$ is continuous and satisfies:
* $(H_2)$: There exist a nondecreasing continuous function $\psi : [0, \infty) \to [0, \infty)$
  and a continuous function $\eta : [a, b] \to [0, \infty)$ such that
  $$|f(t, x)| \le \eta(t) \psi(|x|) \quad \forall t \in [a, b],\; x \in \mathbb{R}.$$
* $(H_3)$: There exists a constant $M > 0$ such that
  $$\frac{\mathcal{N} \|\eta\| \psi(M)}{M} < 1,$$
  where
  $\mathcal{N} = \frac{3}{2}\frac{\rho^{-\alpha}}{\Gamma(\alpha + 1)}(b^\rho - a^\rho)^\alpha$.

Then the nonlinear anti-periodic Caputo–Katugampola boundary value problem (1.1)–(1.2) has at least
one solution $y \in \mathcal{C}([a, b], \mathbb{R})$ with $\|y\| \le M$. -/
theorem exists_antiPeriodicCKSolution_of_leraySchauder {α ρ a b M : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (ψ : ℝ → ℝ) (hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x) (hψ_mono : MonotoneOn ψ (Ici 0))
    (hψ_cont : ContinuousOn ψ (Ici 0))
    (η : C(Icc a b, ℝ)) (hη_nn : ∀ t, 0 ≤ η t)
    (hgrowth : ∀ t : Icc a b, ∀ x : ℝ, |f t x| ≤ η t * ψ |x|)
    (hM_pos : 0 < M) (hM_bound : ckBoundConst α ρ a b * ‖η‖ * ψ M / M < 1) :
    ∃ y : C(Icc a b, ℝ), ‖y‖ ≤ M ∧ IsAntiPeriodicCKSolution α ρ a b f y := by
  have halt := leraySchauder_nonlinear_alternative_closedBall hM_pos
    (T := antiPeriodicCKOperator α ρ a b hα0 hρ ha hab f hf)
    (continuous_antiPeriodicCKOperator hα0 hρ ha hab f hf).continuousOn
    (isCompact_closure_image_antiPeriodicCKOperator_closedBall hα0 hα1.le hρ ha hab f hf
      ψ hψ_nn hψ_mono hψ_cont η hη_nn hgrowth hM_pos.le)
  rcases halt with ⟨y, hy_ball, hy_fix⟩ | ⟨y, hyM, lam, hlam, hyeq⟩
  · rw [mem_closedBall_zero_iff] at hy_ball
    exact ⟨y, hy_ball,
      (isAntiPeriodicCKSolution_iff_isFixedPt hα0 hα1 hρ ha hab f hf y).mpr hy_fix⟩
  · exfalso
    exact norm_ne_of_eq_smul_antiPeriodicCKOperator hα0 hρ ha hab f hf ψ hψ_nn hψ_mono
      hψ_cont η hη_nn hgrowth hM_pos hM_bound hlam hyeq hyM

/-! ### 4. Theorem 3.6: Existence via Krasnoselskii Fixed Point Theorem -/

/-- The contraction constant
$\Lambda := \frac{1}{2}\frac{\rho^{-\alpha} \|\delta\|}{\Gamma(\alpha + 1)}(b^\rho - a^\rho)^\alpha$
from Equation (\ref{w}) of Theorem 3.6
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:920-921`). -/
noncomputable def ckKrasnoselskiiConst (α ρ a b : ℝ) (δ : C(Icc a b, ℝ)) : ℝ :=
  (1 / 2) * (ρ ^ (-α) * ‖δ‖ / Real.Gamma (α + 1)) * (b ^ ρ - a ^ ρ) ^ α

/-- Unfolding lemma for `ckKrasnoselskiiConst`. -/
lemma ckKrasnoselskiiConst_def (α ρ a b : ℝ) (δ : C(Icc a b, ℝ)) :
    ckKrasnoselskiiConst α ρ a b δ =
      (1 / 2) * (ρ ^ (-α) * ‖δ‖ / Real.Gamma (α + 1)) * (b ^ ρ - a ^ ρ) ^ α := by
  rfl

/-- Algebraic relationship $\Lambda = \frac{1}{3} \mathcal{N} \|\delta\|$. -/
theorem ckKrasnoselskiiConst_eq_one_third_mul_ckBoundConst (α ρ a b : ℝ) (δ : C(Icc a b, ℝ)) :
    ckKrasnoselskiiConst α ρ a b δ = (1 / 3) * ckBoundConst α ρ a b * ‖δ‖ := by
  rw [ckKrasnoselskiiConst_def, ckBoundConst_def]
  ring

/-- Nonnegativity of $\Lambda$ for $\alpha > 0$, $\rho > 0$, and $0 \le a \le b$. -/
theorem ckKrasnoselskiiConst_nonneg {α ρ a b : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (ha : 0 ≤ a) (hab : a ≤ b) (δ : C(Icc a b, ℝ)) :
    0 ≤ ckKrasnoselskiiConst α ρ a b δ := by
  rw [ckKrasnoselskiiConst_def]
  have hsub : 0 ≤ b ^ ρ - a ^ ρ := sub_nonneg.mpr (Real.rpow_le_rpow ha hab hρ.le)
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- **Theorem 3.6, Step 1 (Combined Ball Invariance $T_1 y_1 + T_2 y_2 \in \mathcal{B}_{r_0}$,
Eq. `\label{q1}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:965-987`)**:
Under hypothesis $(H_4)$ ($|f(t, x)| \le q(t)$ for $q \in \mathcal{C}([a, b], \mathbb{R})$), for
all $y_1, y_2 \in \mathcal{C}([a, b], \mathbb{R})$,
$$\|T_1 y_1 + T_2 y_2\| \le \mathcal{N} \|q\|.$$
In particular, if $r_0 \ge \mathcal{N} \|q\|$, then $T_1 y_1 + T_2 y_2 \in \mathcal{B}_{r_0}$. -/
theorem norm_antiPeriodicCKOperatorPart1_add_part2_le {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (q : C(Icc a b, ℝ)) (hq : ∀ t : Icc a b, ∀ x : ℝ, |f t x| ≤ q t)
    (y₁ y₂ : C(Icc a b, ℝ)) :
    ‖antiPeriodicCKOperatorPart1 α ρ a b hα hρ ha hab f hf y₁ +
      antiPeriodicCKOperatorPart2 α ρ a b hα hρ ha hab f hf y₂‖ ≤
      ckBoundConst α ρ a b * ‖q‖ := by
  have hN_pos : 0 < ckBoundConst α ρ a b := ckBoundConst_pos hα hρ ha.le hab
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [ContinuousMap.add_apply, antiPeriodicCKOperatorPart1_apply,
    antiPeriodicCKOperatorPart2_apply, Real.norm_eq_abs,
    ckBoundConst_eq_three_halves_mul_scale_rpow hρ ha.le hab.le]
  have hbound : ∀ y : C(Icc a b, ℝ), ∀ s ∈ Ioo a b, |f s (extendIcc y s)| ≤ ‖q‖ := by
    intro y s hs
    have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs
    exact (hq ⟨s, hs_cc⟩ (extendIcc y s)).trans
      ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm q ⟨s, hs_cc⟩))
  have hb := abs_katugampolaFracIntegral_le_of_bound hα hρ ha hab ⟨hab.le, le_rfl⟩
    (norm_nonneg q) (hbound y₁)
  have ht := abs_katugampolaFracIntegral_le_of_bound hα hρ ha hab t.2
    (norm_nonneg q) (fun s hs ↦ hbound y₂ s ⟨hs.1, hs.2.trans_le t.2.2⟩)
  calc
    |-(1 / 2) * katugampolaFracIntegral α ρ a (fun s ↦ f s (extendIcc y₁ s)) b +
        katugampolaFracIntegral α ρ a (fun s ↦ f s (extendIcc y₂ s)) t|
      ≤ |-(1 / 2) * katugampolaFracIntegral α ρ a (fun s ↦ f s (extendIcc y₁ s)) b| +
          |katugampolaFracIntegral α ρ a (fun s ↦ f s (extendIcc y₂ s)) t| := abs_add_le _ _
    _ = (1 / 2) * |katugampolaFracIntegral α ρ a (fun s ↦ f s (extendIcc y₁ s)) b| +
          |katugampolaFracIntegral α ρ a (fun s ↦ f s (extendIcc y₂ s)) t| := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2) * (‖q‖ * (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1))) +
          ‖q‖ * (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)) := by linarith
    _ = (3 / 2) * (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)) * ‖q‖ := by ring

/-- **Theorem 3.6, Step 2 (Contraction Estimate for $T_1$,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:989-1011`)**:
Under hypothesis $(H_5)$ ($|f(t, x) - f(t, y)| \le \delta(t) |x - y|$ for
$\delta \in \mathcal{C}([a, b], \mathbb{R})$), for all
$y_1, y_2 \in \mathcal{C}([a, b], \mathbb{R})$,
$$\|T_1 y_1 - T_1 y_2\| \le \Lambda \|y_1 - y_2\|.$$ -/
theorem norm_antiPeriodicCKOperatorPart1_sub_le {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (δ : C(Icc a b, ℝ)) (hLip : ∀ t : Icc a b, ∀ x y : ℝ, |f t x - f t y| ≤ δ t * |x - y|)
    (y₁ y₂ : C(Icc a b, ℝ)) :
    ‖antiPeriodicCKOperatorPart1 α ρ a b hα hρ ha hab f hf y₁ -
      antiPeriodicCKOperatorPart1 α ρ a b hα hρ ha hab f hf y₂‖ ≤
      ckKrasnoselskiiConst α ρ a b δ * ‖y₁ - y₂‖ := by
  have hΛ_nn : 0 ≤ ckKrasnoselskiiConst α ρ a b δ :=
    ckKrasnoselskiiConst_nonneg hα hρ ha.le hab.le δ
  have hψ : IsIncreasingC1On a b (katugampolaScale ρ a) :=
    isIncreasingC1On_katugampolaScale hρ ha hab
  let g₁ : ℝ → ℝ := fun s ↦ f s (extendIcc y₁ s)
  let g₂ : ℝ → ℝ := fun s ↦ f s (extendIcc y₂ s)
  have hg₁_cont : ContinuousOn g₁ (Icc a b) :=
    hf.comp (continuousOn_id.prodMk (continuousOn_extendIcc y₁)) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hg₂_cont : ContinuousOn g₂ (Icc a b) :=
    hf.comp (continuousOn_id.prodMk (continuousOn_extendIcc y₂)) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hI_sub :
      katugampolaFracIntegral α ρ a g₁ b - katugampolaFracIntegral α ρ a g₂ b =
        katugampolaFracIntegral α ρ a (fun s ↦ g₁ s - g₂ s) b := by
    rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
      katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
      katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha]
    exact (psiRiemannLiouvilleIntegral_sub
      (ContinuousOn.psiRiemannLiouvilleIntegrable hα hψ hg₁_cont ⟨hab.le, le_rfl⟩)
      (ContinuousOn.psiRiemannLiouvilleIntegrable hα hψ hg₂_cont ⟨hab.le, le_rfl⟩)).symm
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [ContinuousMap.sub_apply, antiPeriodicCKOperatorPart1_apply,
    antiPeriodicCKOperatorPart1_apply, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hI_sub]
  have hEst := abs_katugampolaFracIntegral_le_of_bound hα hρ ha hab ⟨hab.le, le_rfl⟩
    (mul_nonneg (norm_nonneg δ) (norm_nonneg (y₁ - y₂)))
    (g := fun s ↦ g₁ s - g₂ s) fun s hs ↦ by
      have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs
      have hδ_le : δ ⟨s, hs_cc⟩ ≤ ‖δ‖ :=
        (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm δ ⟨s, hs_cc⟩)
      have hδ_nn : 0 ≤ δ ⟨s, hs_cc⟩ := by
        have h0 := hLip ⟨s, hs_cc⟩ 1 0
        have h1 : 0 ≤ |f s 1 - f s 0| := abs_nonneg _
        rw [sub_zero, abs_one, mul_one] at h0
        exact h1.trans h0
      dsimp [g₁, g₂]
      calc
        |f s (extendIcc y₁ s) - f s (extendIcc y₂ s)|
          ≤ δ ⟨s, hs_cc⟩ * |extendIcc y₁ s - extendIcc y₂ s| := hLip ⟨s, hs_cc⟩ _ _
        _ = δ ⟨s, hs_cc⟩ * |(y₁ - y₂) ⟨s, hs_cc⟩| := by
            rw [extendIcc_of_mem y₁ hs_cc, extendIcc_of_mem y₂ hs_cc,
              ContinuousMap.sub_apply]
        _ ≤ δ ⟨s, hs_cc⟩ * ‖y₁ - y₂‖ :=
            mul_le_mul_of_nonneg_left
              (ContinuousMap.norm_coe_le_norm (y₁ - y₂) ⟨s, hs_cc⟩) hδ_nn
        _ ≤ ‖δ‖ * ‖y₁ - y₂‖ :=
            mul_le_mul_of_nonneg_right hδ_le (norm_nonneg (y₁ - y₂))
  have hΛ_eq :
      ckKrasnoselskiiConst α ρ a b δ =
        (1 / 2) * (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)) * ‖δ‖ := by
    rw [ckKrasnoselskiiConst_eq_one_third_mul_ckBoundConst,
      ckBoundConst_eq_three_halves_mul_scale_rpow hρ ha.le hab.le]
    ring
  rw [hΛ_eq]
  linarith

/-- `LipschitzOnWith` formulation of Step 2 of Theorem 3.6 on any set
$\Omega \subseteq \mathcal{C}([a, b], \mathbb{R})$. -/
theorem lipschitzOnWith_antiPeriodicCKOperatorPart1 {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (δ : C(Icc a b, ℝ)) (hLip : ∀ t : Icc a b, ∀ x y : ℝ, |f t x - f t y| ≤ δ t * |x - y|)
    (Ω : Set C(Icc a b, ℝ)) :
    LipschitzOnWith (Real.toNNReal (ckKrasnoselskiiConst α ρ a b δ))
      (antiPeriodicCKOperatorPart1 α ρ a b hα hρ ha hab f hf) Ω := by
  refine LipschitzOnWith.of_dist_le_mul fun y₁ _ y₂ _ ↦ ?_
  rw [Real.coe_toNNReal _ (ckKrasnoselskiiConst_nonneg hα hρ ha.le hab.le δ),
    dist_eq_norm, dist_eq_norm]
  exact norm_antiPeriodicCKOperatorPart1_sub_le hα hρ ha hab f hf δ hLip y₁ y₂

/-- **Theorem 3.6, Step 3a (Uniform Bound on $T_2$,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:1018-1025`)**:
Under hypothesis $(H_4)$ ($|f(t, x)| \le q(t)$), for every $y \in \mathcal{C}([a, b], \mathbb{R})$,
$$\|T_2 y\| \le \frac{\rho^{-\alpha} \|q\|}{\Gamma(\alpha + 1)}(b^\rho - a^\rho)^\alpha
  = \frac{2}{3} \mathcal{N} \|q\|.$$ -/
theorem norm_antiPeriodicCKOperatorPart2_le {α ρ a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (q : C(Icc a b, ℝ)) (hq : ∀ t : Icc a b, ∀ x : ℝ, |f t x| ≤ q t)
    (y : C(Icc a b, ℝ)) :
    ‖antiPeriodicCKOperatorPart2 α ρ a b hα hρ ha hab f hf y‖ ≤
      (2 / 3) * ckBoundConst α ρ a b * ‖q‖ := by
  have hN_pos : 0 < ckBoundConst α ρ a b := ckBoundConst_pos hα hρ ha.le hab
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [antiPeriodicCKOperatorPart2_apply, Real.norm_eq_abs,
    ckBoundConst_eq_three_halves_mul_scale_rpow hρ ha.le hab.le]
  have ht := abs_katugampolaFracIntegral_le_of_bound hα hρ ha hab t.2
    (norm_nonneg q) (g := fun s ↦ f s (extendIcc y s)) fun s hs ↦ by
      have hs_cc : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      exact (hq ⟨s, hs_cc⟩ (extendIcc y s)).trans
        ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm q ⟨s, hs_cc⟩))
  linarith

/-- **Theorem 3.6, Step 3b (Equicontinuity of $T_2$,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:1027-1054`)**:
Under hypothesis $(H_4)$ ($|f(t, x)| \le q(t)$), for every $y \in \mathcal{C}([a, b], \mathbb{R})$
and $t_1, t_2 \in [a, b]$ with $t_1 \le t_2$,
$$|T_2 y(t_1) - T_2 y(t_2)|
  \le \frac{2 \rho^{-\alpha} \|q\|}{\Gamma(\alpha + 1)} (t_2^\rho - t_1^\rho)^\alpha.$$ -/
theorem abs_antiPeriodicCKOperatorPart2_sub_le {α ρ a b : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (q : C(Icc a b, ℝ)) (hq : ∀ t : Icc a b, ∀ x : ℝ, |f t x| ≤ q t)
    (y : C(Icc a b, ℝ)) {t₁ t₂ : Icc a b} (ht₁₂ : (t₁ : ℝ) ≤ t₂) :
    |antiPeriodicCKOperatorPart2 α ρ a b hα0 hρ ha hab f hf y t₁ -
      antiPeriodicCKOperatorPart2 α ρ a b hα0 hρ ha hab f hf y t₂| ≤
      2 * ρ ^ (-α) * ‖q‖ / Real.Gamma (α + 1) *
        ((t₂ : ℝ) ^ ρ - (t₁ : ℝ) ^ ρ) ^ α := by
  rw [antiPeriodicCKOperatorPart2_apply, antiPeriodicCKOperatorPart2_apply]
  have hfy_cont : ContinuousOn (fun s ↦ f s (extendIcc y s)) (Icc a b) :=
    hf.comp (continuousOn_id.prodMk (continuousOn_extendIcc y)) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  refine abs_katugampolaFracIntegral_sub_le_of_bound hα0 hα1 hρ ha t₁.2 t₂.2 ht₁₂ hfy_cont
    (norm_nonneg q) fun s hs ↦ ?_
  have hs_cc : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans t₂.2.2⟩
  exact (hq ⟨s, hs_cc⟩ (extendIcc y s)).trans
    ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm q ⟨s, hs_cc⟩))

/-- Relative compactness of $T_2(\mathcal{B}_{r_0})$ in $\mathcal{C}([a, b], \mathbb{R})$ via
Arzelà–Ascoli (`Theory_of_Nonlinear_Caputo-Katugampola.tex:1054-1056`). -/
theorem isCompact_closure_image_antiPeriodicCKOperatorPart2_closedBall {α ρ a b r₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (q : C(Icc a b, ℝ)) (hq : ∀ t : Icc a b, ∀ x : ℝ, |f t x| ≤ q t) :
    IsCompact (closure
      (antiPeriodicCKOperatorPart2 α ρ a b hα0 hρ ha hab f hf ''
        closedBall (0 : C(Icc a b, ℝ)) r₀)) := by
  refine isCompact_closure_image_of_holder_scale ρ hα0 ha
    (B := (2 / 3) * ckBoundConst α ρ a b * ‖q‖)
    (C := 2 * ρ ^ (-α) * ‖q‖ / Real.Gamma (α + 1))
    (fun y _ ↦ norm_antiPeriodicCKOperatorPart2_le hα0 hρ ha hab f hf q hq y)
    fun y _ t₁ t₂ ↦ ?_
  rcases le_total (t₁ : ℝ) t₂ with h12 | h21
  · have hsub : 0 ≤ (t₂ : ℝ) ^ ρ - (t₁ : ℝ) ^ ρ :=
      sub_nonneg.mpr (Real.rpow_le_rpow (le_trans ha.le t₁.2.1) h12 hρ.le)
    rw [abs_of_nonneg hsub]
    exact abs_antiPeriodicCKOperatorPart2_sub_le hα0 hα1 hρ ha hab f hf q hq y h12
  · have hsub : 0 ≤ (t₁ : ℝ) ^ ρ - (t₂ : ℝ) ^ ρ :=
      sub_nonneg.mpr (Real.rpow_le_rpow (le_trans ha.le t₂.2.1) h21 hρ.le)
    rw [abs_sub_comm (antiPeriodicCKOperatorPart2 α ρ a b hα0 hρ ha hab f hf y t₁),
      abs_sub_comm ((t₂ : ℝ) ^ ρ), abs_of_nonneg hsub]
    exact abs_antiPeriodicCKOperatorPart2_sub_le hα0 hα1 hρ ha hab f hf q hq y h21

/-- **Theorem 3.6 (`\label{Th3}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:881-1059`)**:
Assume that $f : [a, b] \times \mathbb{R} \to \mathbb{R}$ is continuous and satisfies:
* $(H_4)$: There exists $q \in \mathcal{C}([a, b], \mathbb{R})$ such that
  $$|f(t, x)| \le q(t) \quad \forall t \in [a, b],\; x \in \mathbb{R}.$$
* $(H_5)$: There exists $\delta \in \mathcal{C}([a, b], \mathbb{R})$ such that
  $$|f(t, x) - f(t, y)| \le \delta(t) |x - y| \quad \forall t \in [a, b],\; x, y \in \mathbb{R}.$$

If
$$\Lambda := \frac{1}{2}\frac{\rho^{-\alpha} \|\delta\|}{\Gamma(\alpha + 1)}
  (b^\rho - a^\rho)^\alpha < 1,$$
then the nonlinear anti-periodic Caputo–Katugampola boundary value problem (1.1)–(1.2) has at least
one solution $y \in \mathcal{C}([a, b], \mathbb{R})$. -/
theorem exists_antiPeriodicCKSolution_of_krasnoselskii {α ρ a b : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (f : ℝ → ℝ → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (q : C(Icc a b, ℝ)) (hq : ∀ t : Icc a b, ∀ x : ℝ, |f t x| ≤ q t)
    (δ : C(Icc a b, ℝ)) (hLip : ∀ t : Icc a b, ∀ x y : ℝ, |f t x - f t y| ≤ δ t * |x - y|)
    (hΛ : ckKrasnoselskiiConst α ρ a b δ < 1) :
    ∃ y : C(Icc a b, ℝ), IsAntiPeriodicCKSolution α ρ a b f y := by
  let r₀ : ℝ := ckBoundConst α ρ a b * ‖q‖ + 1
  have hN_pos : 0 < ckBoundConst α ρ a b := ckBoundConst_pos hα0 hρ ha.le hab
  have hr₀_pos : 0 < r₀ := by
    dsimp [r₀]
    positivity
  let Ω : Set C(Icc a b, ℝ) := closedBall 0 r₀
  let K : ℝ≥0 := Real.toNNReal (ckKrasnoselskiiConst α ρ a b δ)
  have hK_lt : K < 1 := by
    rw [← NNReal.coe_lt_one,
      Real.coe_toNNReal _ (ckKrasnoselskiiConst_nonneg hα0 hρ ha.le hab.le δ)]
    exact hΛ
  have hT₂_comp_ball :
      IsCompact (closure (antiPeriodicCKOperatorPart2 α ρ a b hα0 hρ ha hab f hf '' Ω)) :=
    isCompact_closure_image_antiPeriodicCKOperatorPart2_closedBall
      hα0 hα1.le hρ ha hab f hf q hq
  obtain ⟨y, _, hy_eq⟩ := krasnoselskii_fixedPoint
    (Ω := Ω) isClosed_closedBall (convex_closedBall 0 r₀)
    ⟨0, mem_closedBall_self hr₀_pos.le⟩ isBounded_closedBall hK_lt
    (lipschitzOnWith_antiPeriodicCKOperatorPart1 hα0 hρ ha hab f hf δ hLip Ω)
    (continuous_antiPeriodicCKOperatorPart2 hα0 hρ ha hab f hf).continuousOn
    (fun S hS _ ↦ hT₂_comp_ball.of_isClosed_subset isClosed_closure
      (closure_mono (image_mono hS)))
    (fun y₁ _ y₂ _ ↦ by
      rw [mem_closedBall_zero_iff]
      refine (norm_antiPeriodicCKOperatorPart1_add_part2_le hα0 hρ ha hab f hf q hq y₁ y₂).trans ?_
      dsimp [r₀]
      linarith)
  refine ⟨y, (isAntiPeriodicCKSolution_iff_isFixedPt hα0 hα1 hρ ha hab f hf y).mpr ?_⟩
  change antiPeriodicCKOperator α ρ a b hα0 hρ ha hab f hf y = y
  rw [antiPeriodicCKOperator_eq_part1_add_part2, hy_eq]

/-! ### 5. Non-Vacuity Witnesses for Theorems 3.4, 3.5, and 3.6 -/

private lemma ckBoundConst_witness_pos : 0 < ckBoundConst (1 / 2) 1 1 2 :=
  ckBoundConst_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma witness_linear_norm_le {c : ℝ} (hc_pos : 0 < c) :
    ‖(⟨fun t : Icc (1 : ℝ) 2 ↦ c * (t : ℝ),
        continuous_const.mul continuous_subtype_val⟩ : C(Icc (1 : ℝ) 2, ℝ))‖ ≤ 2 * c := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  have ht_nn : 0 ≤ c * (t : ℝ) := mul_nonneg hc_pos.le (by linarith [t.2.1])
  rw [Real.norm_eq_abs]
  change |c * (t : ℝ)| ≤ 2 * c
  rw [abs_of_nonneg ht_nn]
  nlinarith [t.2.2]

/-- Non-vacuity witness for **Theorem 3.4** (`existsUnique_antiPeriodicCKSolution_of_lipschitz`) on
$[a, b] = [1, 2]$ with fractional order $\alpha = 1 / 2 \in (0, 1)$, Katugampola parameter
$\rho = 1 > 0$, and the non-constant, genuinely nonlinear right-hand side
$f(t, y) = t + c \sin y$ where $c = \frac{1}{2(\mathcal{N} + 1)} > 0$. -/
theorem theorem3_4_nonvacuity_witness :
    let c : ℝ := 1 / (2 * (ckBoundConst (1 / 2) 1 1 2 + 1))
    ∃! y : C(Icc (1 : ℝ) 2, ℝ),
      IsAntiPeriodicCKSolution (1 / 2) 1 1 2 (fun t x ↦ t + c * Real.sin x) y := by
  intro c
  have hN_pos : 0 < ckBoundConst (1 / 2) 1 1 2 := ckBoundConst_witness_pos
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have hf_cont : ContinuousOn (Function.uncurry fun t x : ℝ ↦ t + c * Real.sin x)
      (Icc 1 2 ×ˢ univ) :=
    (continuous_fst.add
      (continuous_const.mul (Real.continuous_sin.comp continuous_snd))).continuousOn
  have hLip : ∀ t ∈ Icc (1 : ℝ) 2, ∀ x y : ℝ,
      |(t + c * Real.sin x) - (t + c * Real.sin y)| ≤ c * |x - y| := by
    intro t _ x y
    have h1 : (t + c * Real.sin x) - (t + c * Real.sin y) = c * (Real.sin x - Real.sin y) := by
      ring
    rw [h1, abs_mul, abs_of_pos hc_pos]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le x y) hc_pos.le
  have hLN : c * ckBoundConst (1 / 2) 1 1 2 < 1 := by
    dsimp [c]
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
    linarith
  exact existsUnique_antiPeriodicCKSolution_of_lipschitz
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t x ↦ t + c * Real.sin x) hf_cont hc_pos.le hLip hLN

/-- Non-vacuity witness for **Theorem 3.5** (`exists_antiPeriodicCKSolution_of_leraySchauder`) on
$[a, b] = [1, 2]$ with fractional order $\alpha = 1 / 2 \in (0, 1)$, Katugampola parameter
$\rho = 1 > 0$, $M = 1 > 0$, $\eta(t) = c t$, $\psi(r) = 1 + r$, and the nonlinear right-hand side
$f(t, y) = c t (1 + \sin y)$ where $c = \frac{1}{4(\mathcal{N} + 1)} > 0$. -/
theorem theorem3_5_nonvacuity_witness :
    let c : ℝ := 1 / (4 * (ckBoundConst (1 / 2) 1 1 2 + 1))
    ∃ y : C(Icc (1 : ℝ) 2, ℝ),
      ‖y‖ ≤ 1 ∧
        IsAntiPeriodicCKSolution (1 / 2) 1 1 2 (fun t x ↦ c * t * (1 + Real.sin x)) y := by
  intro c
  have hN_pos : 0 < ckBoundConst (1 / 2) 1 1 2 := ckBoundConst_witness_pos
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  let η : C(Icc (1 : ℝ) 2, ℝ) :=
    ⟨fun t ↦ c * (t : ℝ), continuous_const.mul continuous_subtype_val⟩
  let ψ : ℝ → ℝ := fun r ↦ 1 + r
  have hη_nn : ∀ t : Icc (1 : ℝ) 2, 0 ≤ η t :=
    fun t ↦ mul_nonneg hc_pos.le (by linarith [t.2.1])
  have hη_norm : ‖η‖ ≤ 2 * c := witness_linear_norm_le hc_pos
  have hf_cont : ContinuousOn (Function.uncurry fun t x : ℝ ↦ c * t * (1 + Real.sin x))
      (Icc 1 2 ×ˢ univ) :=
    ((continuous_const.mul continuous_fst).mul
      (continuous_const.add (Real.continuous_sin.comp continuous_snd))).continuousOn
  have hgrowth :
      ∀ t : Icc (1 : ℝ) 2, ∀ x : ℝ, |c * (t : ℝ) * (1 + Real.sin x)| ≤ η t * ψ |x| := by
    intro t x
    have ht_nn : 0 ≤ c * (t : ℝ) := hη_nn t
    rw [abs_mul, abs_of_nonneg ht_nn]
    refine mul_le_mul_of_nonneg_left ?_ ht_nn
    calc
      |1 + Real.sin x| ≤ |1| + |Real.sin x| := abs_add_le 1 (Real.sin x)
      _ ≤ 1 + |x| := by
          rw [abs_one]
          exact add_le_add_right Real.abs_sin_le_abs 1
  have hM_bound : ckBoundConst (1 / 2) 1 1 2 * ‖η‖ * ψ 1 / 1 < 1 := by
    rw [div_one]
    have hψ1 : ψ 1 = 2 := by norm_num [ψ]
    rw [hψ1]
    have h1 : ckBoundConst (1 / 2) 1 1 2 * ‖η‖ * 2 ≤
        ckBoundConst (1 / 2) 1 1 2 * (2 * c) * 2 := by
      nlinarith
    have h2 : ckBoundConst (1 / 2) 1 1 2 * (2 * c) * 2 < 1 := by
      dsimp [c]
      rw [show ckBoundConst (1 / 2) 1 1 2 *
          (2 * (1 / (4 * (ckBoundConst (1 / 2) 1 1 2 + 1)))) * 2 =
        (4 * ckBoundConst (1 / 2) 1 1 2) / (4 * (ckBoundConst (1 / 2) 1 1 2 + 1)) by ring]
      rw [div_lt_one (by linarith)]
      linarith
    exact lt_of_le_of_lt h1 h2
  exact exists_antiPeriodicCKSolution_of_leraySchauder
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t x ↦ c * t * (1 + Real.sin x)) hf_cont ψ (fun r hr ↦ by dsimp [ψ]; linarith)
    (fun r₁ _ r₂ _ h12 ↦ by dsimp [ψ]; linarith)
    (continuous_const.add continuous_id).continuousOn
    η hη_nn hgrowth zero_lt_one hM_bound

/-- Non-vacuity witness for **Theorem 3.6** (`exists_antiPeriodicCKSolution_of_krasnoselskii`) on
$[a, b] = [1, 2]$ with fractional order $\alpha = 1 / 2 \in (0, 1)$, non-Caputo Katugampola
parameter $\rho = 2 > 0$, $q(t) = c t + t^2$, $\delta(t) = c t$, and the nonlinear right-hand side
$f(t, y) = c t \sin y + t^2$ where $c = \frac{1}{4(\mathcal{N} + 1)} > 0$. -/
theorem theorem3_6_nonvacuity_witness :
    let c : ℝ := 1 / (4 * (ckBoundConst (1 / 2) 2 1 2 + 1))
    ∃ y : C(Icc (1 : ℝ) 2, ℝ),
      IsAntiPeriodicCKSolution (1 / 2) 2 1 2 (fun t x ↦ c * t * Real.sin x + t ^ 2) y := by
  intro c
  have hN_pos : 0 < ckBoundConst (1 / 2) 2 1 2 :=
    ckBoundConst_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  let q : C(Icc (1 : ℝ) 2, ℝ) :=
    ⟨fun t ↦ c * (t : ℝ) + (t : ℝ) ^ 2,
      (continuous_const.mul continuous_subtype_val).add (continuous_subtype_val.pow 2)⟩
  let δ : C(Icc (1 : ℝ) 2, ℝ) :=
    ⟨fun t ↦ c * (t : ℝ), continuous_const.mul continuous_subtype_val⟩
  have hδ_nn : ∀ t : Icc (1 : ℝ) 2, 0 ≤ δ t :=
    fun t ↦ mul_nonneg hc_pos.le (by linarith [t.2.1])
  have hδ_norm : ‖δ‖ ≤ 2 * c := witness_linear_norm_le hc_pos
  have hf_cont : ContinuousOn (Function.uncurry fun t x : ℝ ↦ c * t * Real.sin x + t ^ 2)
      (Icc 1 2 ×ˢ univ) :=
    (((continuous_const.mul continuous_fst).mul (Real.continuous_sin.comp continuous_snd)).add
      (continuous_fst.pow 2)).continuousOn
  have hq :
      ∀ t : Icc (1 : ℝ) 2, ∀ x : ℝ, |c * (t : ℝ) * Real.sin x + (t : ℝ) ^ 2| ≤ q t := by
    intro t x
    have ht_nn : 0 ≤ c * (t : ℝ) := hδ_nn t
    calc
      |c * (t : ℝ) * Real.sin x + (t : ℝ) ^ 2|
        ≤ |c * (t : ℝ) * Real.sin x| + |(t : ℝ) ^ 2| := abs_add_le _ _
      _ = c * (t : ℝ) * |Real.sin x| + (t : ℝ) ^ 2 := by
          rw [abs_mul, abs_of_nonneg ht_nn, abs_of_nonneg (sq_nonneg (t : ℝ))]
      _ ≤ c * (t : ℝ) * 1 + (t : ℝ) ^ 2 :=
          add_le_add_left (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) ht_nn) _
      _ = q t := by
          change c * (t : ℝ) * 1 + (t : ℝ) ^ 2 = c * (t : ℝ) + (t : ℝ) ^ 2
          ring
  have hLip : ∀ t : Icc (1 : ℝ) 2, ∀ x y : ℝ,
      |(c * (t : ℝ) * Real.sin x + (t : ℝ) ^ 2) -
        (c * (t : ℝ) * Real.sin y + (t : ℝ) ^ 2)| ≤ δ t * |x - y| := by
    intro t x y
    have ht_nn : 0 ≤ c * (t : ℝ) := hδ_nn t
    have h1 : (c * (t : ℝ) * Real.sin x + (t : ℝ) ^ 2) -
        (c * (t : ℝ) * Real.sin y + (t : ℝ) ^ 2) = c * (t : ℝ) * (Real.sin x - Real.sin y) := by
      ring
    rw [h1, abs_mul, abs_of_nonneg ht_nn]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le x y) ht_nn
  have hΛ : ckKrasnoselskiiConst (1 / 2) 2 1 2 δ < 1 := by
    rw [ckKrasnoselskiiConst_eq_one_third_mul_ckBoundConst]
    have h1 : (1 / 3) * ckBoundConst (1 / 2) 2 1 2 * ‖δ‖ ≤
        (1 / 3) * ckBoundConst (1 / 2) 2 1 2 * (2 * c) := by
      nlinarith
    have h2 : (1 / 3) * ckBoundConst (1 / 2) 2 1 2 * (2 * c) < 1 := by
      have h3 : (1 / 3) * ckBoundConst (1 / 2) 2 1 2 * (2 * c) ≤
          ckBoundConst (1 / 2) 2 1 2 * (4 * c) := by
        nlinarith
      have h4 : ckBoundConst (1 / 2) 2 1 2 * (4 * c) < 1 := by
        dsimp [c]
        rw [show ckBoundConst (1 / 2) 2 1 2 *
            (4 * (1 / (4 * (ckBoundConst (1 / 2) 2 1 2 + 1)))) =
          (4 * ckBoundConst (1 / 2) 2 1 2) / (4 * (ckBoundConst (1 / 2) 2 1 2 + 1)) by ring]
        rw [div_lt_one (by linarith)]
        linarith
      exact lt_of_le_of_lt h3 h4
    exact lt_of_le_of_lt h1 h2
  exact exists_antiPeriodicCKSolution_of_krasnoselskii
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t x ↦ c * t * Real.sin x + t ^ 2) hf_cont q hq δ hLip hΛ

end Papers.arxiv_1911_08884
