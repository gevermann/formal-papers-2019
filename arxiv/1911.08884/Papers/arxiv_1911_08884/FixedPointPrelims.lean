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

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_1911_08884.Operators
public import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Preliminaries Part 2: $X_c^p$ Boundedness, Semigroup/Left-Inverse Laws, and Fixed Point Theorems

Formalizes the second half of Section 2 ("Preliminaries",
`Theory_of_Nonlinear_Caputo-Katugampola.tex:348-418`) of Redhwan, Shaikh, and Abdo
(`arXiv:1911.08884v1`):

- **Lemma 2.4 (`Theory_of_Nonlinear_Caputo-Katugampola.tex:348-351`)**: Boundedness of the
  left-sided Katugampola fractional integral $I_{a^+}^{\alpha; \rho}$ on $X_c^p(a, b)$ for both
  $1 \le p < \infty$ (`MemKatugampolaLp.katugampolaFracIntegral_mem`,
  `katugampolaLpNorm_katugampolaFracIntegral_le`,
  `exists_katugampolaLpNorm_katugampolaFracIntegral_le`) and $p = \infty$
  (`MemKatugampolaLpInfty.katugampolaFracIntegral_mem_and_norm_le`,
  `exists_katugampolaLpInftyNorm_katugampolaFracIntegral_le`).
- **Lemma 2.5 (`\label{L2}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:353-366`)**: Semigroup law
  $I_{a^+}^{\alpha; \rho} I_{a^+}^{\beta; \rho} h = I_{a^+}^{\alpha + \beta; \rho} h$ (a.e. on
  $(a, b)$ for $h \in X_c^p(a, b)$ with $1 \le p < \infty$ and arbitrary $c \in \mathbb{R}$ on
  $0 < a < b$, generalizing $\rho \ge c$, and pointwise on $[a, b]$ for continuous $h$), the
  general-order left-inverse identity ${}^c D_{a^+}^{\alpha; \rho} I_{a^+}^{\alpha; \rho} h(t) =
  h(t)$ on $\mathcal{C}([a, b], \mathbb{R})$
  (`caputoKatugampolaDeriv_katugampolaFracIntegral_of_pos`,
  `caputoKatugampolaDeriv_katugampolaFracIntegral_of_continuousOn`), and the $X_c^p(a, b)$
  counterexample (`caputoKatugampolaDeriv_katugampolaFracIntegral_counterexample_memKatugampolaLp`)
  logged under `## Formalization Notes` in `Papers/arxiv_1911_08884/README.md`.
- **Theorem 2.7 (`Theory_of_Nonlinear_Caputo-Katugampola.tex:391-395`)**: Banach fixed point
  theorem (`banach_fixedPoint`, `banach_existsUnique_fixedPoint`).
- **Theorem 2.8 (`Theory_of_Nonlinear_Caputo-Katugampola.tex:397-404`)**: Krasnoselskii's fixed
  point theorem (`krasnoselskii_fixedPoint`).
- **Theorem 2.9 (`Theory_of_Nonlinear_Caputo-Katugampola.tex:406-418`)**: Leray–Schauder Nonlinear
  Alternative on a closed convex subset $\Omega$ of a Banach space
  (`leraySchauder_nonlinear_alternative`, `leraySchauder_nonlinear_alternative_closedBall`).
-/

public section

namespace Papers.arxiv_1911_08884

open Filter Function MeasureTheory Metric PaperLib.MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Lemma 2.4: Boundedness of $I_{a^+}^{\alpha; \rho}$ on $X_c^p(a, b)$ -/

private lemma rpow_le_max_of_mem_Ioo {a b q t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo a b) :
    t ^ q ≤ max (a ^ q) (b ^ q) := by
  have ht0 : 0 < t := lt_trans ha ht.1
  rcases le_or_gt 0 q with hq | hq
  · exact (Real.rpow_le_rpow ht0.le ht.2.le hq).trans (le_max_right _ _)
  · have hnq : 0 ≤ -q := by linarith
    have h1 : a ^ (-q) ≤ t ^ (-q) := Real.rpow_le_rpow ha.le ht.1.le hnq
    have h2 : (t ^ (-q))⁻¹ ≤ (a ^ (-q))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos ha (-q)) h1
    rw [← Real.rpow_neg ht0.le, ← Real.rpow_neg ha.le, neg_neg] at h2
    exact h2.trans (le_max_left _ _)

private lemma katugampolaScale_image_Ioo {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) :
    katugampolaScale ρ a '' Ioo a b = Ioo 0 (katugampolaScale ρ a b) := by
  have hψ : IsIncreasingC1On a b (katugampolaScale ρ a) :=
    isIncreasingC1On_katugampolaScale hρ ha hab
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [← katugampolaScale_self ρ a]
    exact ⟨hψ.strictMonoOn ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self ht) ht.1,
      hψ.strictMonoOn (Ioo_subset_Icc_self ht) ⟨hab.le, le_rfl⟩ ht.2⟩
  · intro hu
    rw [← katugampolaScale_self ρ a] at hu
    have himg := hψ.continuousOn.image_Icc_of_monotoneOn hab.le hψ.strictMonoOn.monotoneOn
    obtain ⟨t, ht, rfl⟩ : u ∈ katugampolaScale ρ a '' Icc a b :=
      himg ▸ Ioo_subset_Icc_self hu
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun h ↦ hu.1.ne (h ▸ rfl),
      lt_of_le_of_ne ht.2 fun h ↦ hu.2.ne (h ▸ rfl)⟩, rfl⟩

private lemma leftInvOn_invFunOn_katugampolaScale {ρ a b : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) :
    LeftInvOn (Function.invFunOn (katugampolaScale ρ a) (Icc a b))
      (katugampolaScale ρ a) (Icc a b) :=
  ((isIncreasingC1On_katugampolaScale hρ ha hab).strictMonoOn.injOn.bijOn_image).invOn_invFunOn.1

private lemma integrableOn_rpow_abs_pow_of_memKatugampolaLp {c p ρ a b : ℝ} {h : ℝ → ℝ}
    (hp : 0 < p) (ha : 0 < a) (hh : MemKatugampolaLp c p a b h) :
    IntegrableOn (fun t ↦ t ^ (ρ - 1) * |h t| ^ p) (Ioo a b) ∧
      ∫ t in Ioo a b, t ^ (ρ - 1) * |h t| ^ p ≤
        max (a ^ (ρ - c * p)) (b ^ (ρ - c * p)) *
          ∫ t in Ioo a b, |t ^ c * h t| ^ p / t := by
  obtain ⟨hh_meas, hh_int⟩ := memKatugampolaLp_iff.mp hh
  let M := max (a ^ (ρ - c * p)) (b ^ (ρ - c * p))
  have hpoint : ∀ t ∈ Ioo a b,
      t ^ (ρ - 1) * |h t| ^ p = t ^ (ρ - c * p) * (|t ^ c * h t| ^ p / t) := by
    intro t ht
    have ht0 : 0 < t := lt_trans ha ht.1
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 c),
      Real.mul_rpow (Real.rpow_nonneg ht0.le c) (abs_nonneg _),
      ← Real.rpow_mul ht0.le]
    have hpow : t ^ (ρ - 1) = t ^ (ρ - c * p) * (t ^ (c * p) / t) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1
      ring
    rw [hpow]
    ring
  have hmeas : AEStronglyMeasurable (fun t ↦ t ^ (ρ - 1) * |h t| ^ p)
      (volume.restrict (Ioo a b)) :=
    ((continuousOn_id.rpow_const fun t (ht : t ∈ Ioo a b) ↦
      Or.inl (lt_trans ha ht.1).ne').aestronglyMeasurable measurableSet_Ioo).mul
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable hh_meas.norm)
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖t ^ (ρ - 1) * |h t| ^ p‖ ≤ M * (|t ^ c * h t| ^ p / t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := lt_trans ha ht.1
    have hnn : 0 ≤ t ^ (ρ - 1) * |h t| ^ p :=
      mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_of_nonneg hnn, hpoint t ht]
    refine mul_le_mul_of_nonneg_right (rpow_le_max_of_mem_Ioo ha ht) ?_
    exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ht0.le
  have hint : IntegrableOn (fun t ↦ t ^ (ρ - 1) * |h t| ^ p) (Ioo a b) :=
    (hh_int.const_mul M).mono' hmeas hbound
  refine ⟨hint, ?_⟩
  rw [← integral_const_mul]
  refine setIntegral_mono_on hint (hh_int.const_mul M) measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : 0 < t := lt_trans ha ht.1
  rw [hpoint t ht]
  exact mul_le_mul_of_nonneg_right (rpow_le_max_of_mem_Ioo ha ht)
    (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ht0.le)

private lemma memLp_comp_invFunOn_of_memKatugampolaLp {c p ρ a b : ℝ} {h : ℝ → ℝ}
    (hp : 1 ≤ p) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) (hh : MemKatugampolaLp c p a b h) :
    IntegrableOn (h ∘ Function.invFunOn (katugampolaScale ρ a) (Icc a b))
        (Ioo 0 (katugampolaScale ρ a b)) ∧
      MemLp (h ∘ Function.invFunOn (katugampolaScale ρ a) (Icc a b))
        (ENNReal.ofReal p) (volume.restrict (Ioo 0 (katugampolaScale ρ a b))) ∧
      ∫ u in Ioo 0 (katugampolaScale ρ a b),
          |(h ∘ Function.invFunOn (katugampolaScale ρ a) (Icc a b)) u| ^ p ≤
        max (a ^ (ρ - c * p)) (b ^ (ρ - c * p)) *
          ∫ t in Ioo a b, |t ^ c * h t| ^ p / t := by
  obtain ⟨hh_meas, _⟩ := memKatugampolaLp_iff.mp hh
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨hint_p, hle_p⟩ := integrableOn_rpow_abs_pow_of_memKatugampolaLp hp0 ha hh
  have hψ : IsIncreasingC1On a b (katugampolaScale ρ a) :=
    isIncreasingC1On_katugampolaScale hρ ha hab
  let ψInv := Function.invFunOn (katugampolaScale ρ a) (Icc a b)
  have hInv : LeftInvOn ψInv (katugampolaScale ρ a) (Icc a b) :=
    leftInvOn_invFunOn_katugampolaScale hρ ha hab
  have himg : katugampolaScale ρ a '' Ioo a b = Ioo 0 (katugampolaScale ρ a b) :=
    katugampolaScale_image_Ioo hρ ha hab
  have hint_1_ab : IntegrableOn (fun t ↦ t ^ (ρ - 1) * h t) (Ioo a b) := by
    have hrpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (ρ - 1)) (Icc a b) :=
      continuousOn_id.rpow_const fun t (ht : t ∈ Icc a b) ↦ Or.inl (lt_of_lt_of_le ha ht.1).ne'
    have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (ρ - 1)) (Ioo a b) :=
      hrpow_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hmeas : AEStronglyMeasurable (fun t ↦ t ^ (ρ - 1) * h t) (volume.restrict (Ioo a b)) :=
      (hrpow_cont.mono Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo).mul hh_meas
    refine (hrpow_int.add hint_p).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := lt_trans ha ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _), Pi.add_apply]
    have habs_le : |h t| ≤ 1 + |h t| ^ p := by
      rcases le_or_gt |h t| 1 with hle1 | hgt1
      · exact le_add_of_le_of_nonneg hle1 (Real.rpow_nonneg (abs_nonneg (h t)) p)
      · have h1 : |h t| ^ (1 : ℝ) ≤ |h t| ^ p :=
          Real.rpow_le_rpow_of_exponent_le hgt1.le hp
        rw [Real.rpow_one] at h1
        exact le_add_of_nonneg_of_le zero_le_one h1
    calc
      t ^ (ρ - 1) * |h t| ≤ t ^ (ρ - 1) * (1 + |h t| ^ p) :=
        mul_le_mul_of_nonneg_left habs_le (Real.rpow_nonneg ht0.le _)
      _ = t ^ (ρ - 1) + t ^ (ρ - 1) * |h t| ^ p := by ring
  have hcov_1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_katugampolaScale hρ.ne' (lt_trans ha ht.1)).hasDerivWithinAt)
    (hψ.strictMonoOn.injOn.mono Ioo_subset_Icc_self) (h ∘ ψInv)
  rw [himg] at hcov_1
  have hint_g : IntegrableOn (h ∘ ψInv) (Ioo 0 (katugampolaScale ρ a b)) := by
    rw [hcov_1]
    refine hint_1_ab.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only [Function.comp_apply]
    rw [abs_of_pos (Real.rpow_pos_of_pos (lt_trans ha ht.1) _),
      hInv (Ioo_subset_Icc_self ht), smul_eq_mul]
  have hcov_p := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_katugampolaScale hρ.ne' (lt_trans ha ht.1)).hasDerivWithinAt)
    (hψ.strictMonoOn.injOn.mono Ioo_subset_Icc_self) (fun u ↦ |(h ∘ ψInv) u| ^ p)
  rw [himg] at hcov_p
  have hint_gp : IntegrableOn (fun u ↦ |(h ∘ ψInv) u| ^ p) (Ioo 0 (katugampolaScale ρ a b)) := by
    rw [hcov_p]
    refine hint_p.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only [Function.comp_apply]
    rw [abs_of_pos (Real.rpow_pos_of_pos (lt_trans ha ht.1) _),
      hInv (Ioo_subset_Icc_self ht), smul_eq_mul]
  have heq_int := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_katugampolaScale hρ.ne' (lt_trans ha ht.1)).hasDerivWithinAt)
    (hψ.strictMonoOn.injOn.mono Ioo_subset_Icc_self) (fun u ↦ |(h ∘ ψInv) u| ^ p)
  rw [himg] at heq_int
  have hint_eq : ∫ u in Ioo 0 (katugampolaScale ρ a b), |(h ∘ ψInv) u| ^ p =
      ∫ t in Ioo a b, t ^ (ρ - 1) * |h t| ^ p := by
    rw [heq_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [Function.comp_apply]
    rw [abs_of_pos (Real.rpow_pos_of_pos (lt_trans ha ht.1) _),
      hInv (Ioo_subset_Icc_self ht), smul_eq_mul]
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hp0
  have hmemLp : MemLp (h ∘ ψInv) (ENNReal.ofReal p)
      (volume.restrict (Ioo 0 (katugampolaScale ρ a b))) := by
    rw [← integrable_norm_rpow_iff hint_g.aestronglyMeasurable hp_ne0 ENNReal.ofReal_ne_top]
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using hint_gp
  exact ⟨hint_g, hmemLp, hint_eq.le.trans hle_p⟩

/-- **Lemma 2.4, Part 1 (`Theory_of_Nonlinear_Caputo-Katugampola.tex:348-351`)**:
For $\alpha > 0$, $\rho > 0$, $1 \le p < \infty$, $c \in \mathbb{R}$, and $0 < a < b$, the
left-sided Katugampola fractional integral $I_{a^+}^{\alpha; \rho}$ maps $X_c^p(a, b)$ into
$X_c^p(a, b)$. -/
theorem MemKatugampolaLp.katugampolaFracIntegral_mem {α ρ c p a b : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hp : 1 ≤ p) (ha : 0 < a) (hab : a < b)
    (hh : MemKatugampolaLp c p a b h) :
    MemKatugampolaLp c p a b (katugampolaFracIntegral α ρ a h) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let ψInv := Function.invFunOn (katugampolaScale ρ a) (Icc a b)
  have hψ : IsIncreasingC1On a b (katugampolaScale ρ a) :=
    isIncreasingC1On_katugampolaScale hρ ha hab
  have himg : katugampolaScale ρ a '' Ioo a b = Ioo 0 (katugampolaScale ρ a b) :=
    katugampolaScale_image_Ioo hρ ha hab
  obtain ⟨hint_g, hmemLp_g, _⟩ := memLp_comp_invFunOn_of_memKatugampolaLp hp hρ ha hab hh
  let G := riemannLiouvilleIntegral α 0 (h ∘ ψInv)
  have hG_eq : EqOn (katugampolaFracIntegral α ρ a h) (G ∘ katugampolaScale ρ a) (Ioo a b) := by
    intro t ht
    rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hψ (Ioo_subset_Icc_self ht),
      katugampolaScale_self]
    rfl
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hT : 0 < katugampolaScale ρ a b := by
    rw [katugampolaScale_apply]
    exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow ha.le hab hρ)) hρ
  have hk_int : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) / Real.Gamma α)
      (Ioo 0 (katugampolaScale ρ a b)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const (Real.Gamma α)
  have hG_int1 : IntegrableOn G (Ioo 0 (katugampolaScale ρ a b)) :=
    IntegrableOn.riemannLiouvilleIntegral hα hint_g
  have hG_memLp : MemLp G (ENNReal.ofReal p)
      (volume.restrict (Ioo 0 (katugampolaScale ρ a b))) := by
    dsimp [G]
    rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
    exact MemLp.causalConv hp1 hk_int hmemLp_g
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hp0
  have hG_int_p : IntegrableOn (fun u ↦ |G u| ^ p) (Ioo 0 (katugampolaScale ρ a b)) := by
    have h1 := hG_memLp.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using h1
  have hcov_1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_katugampolaScale hρ.ne' (lt_trans ha ht.1)).hasDerivWithinAt)
    (hψ.strictMonoOn.injOn.mono Ioo_subset_Icc_self) G
  rw [himg] at hcov_1
  have hcomp_int1 : IntegrableOn (fun t ↦ t ^ (ρ - 1) * G (katugampolaScale ρ a t)) (Ioo a b) := by
    have h1 := hcov_1.mp hG_int1
    refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [abs_of_pos (Real.rpow_pos_of_pos (lt_trans ha ht.1) _), smul_eq_mul]
  have haesm_I : AEStronglyMeasurable (katugampolaFracIntegral α ρ a h)
      (volume.restrict (Ioo a b)) := by
    have haesm_Gψ : AEStronglyMeasurable (fun t ↦ G (katugampolaScale ρ a t))
        (volume.restrict (Ioo a b)) := by
      have hrp : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (1 - ρ)) (volume.restrict (Ioo a b)) :=
        (continuousOn_id.rpow_const fun t (ht : t ∈ Ioo a b) ↦
          Or.inl (lt_trans ha ht.1).ne').aestronglyMeasurable measurableSet_Ioo
      refine (hrp.mul hcomp_int1.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := lt_trans ha ht.1
      dsimp only [Pi.mul_apply]
      rw [← mul_assoc, ← Real.rpow_add ht0, show 1 - ρ + (ρ - 1) = 0 by ring,
        Real.rpow_zero, one_mul]
    refine haesm_Gψ.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hG_eq ht).symm
  have hcov_p := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_katugampolaScale hρ.ne' (lt_trans ha ht.1)).hasDerivWithinAt)
    (hψ.strictMonoOn.injOn.mono Ioo_subset_Icc_self) (fun u ↦ |G u| ^ p)
  rw [himg] at hcov_p
  have hcomp_int_p : IntegrableOn (fun t ↦ t ^ (ρ - 1) * |G (katugampolaScale ρ a t)| ^ p)
      (Ioo a b) := by
    have h1 := hcov_p.mp hG_int_p
    refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [abs_of_pos (Real.rpow_pos_of_pos (lt_trans ha ht.1) _), smul_eq_mul]
  rw [memKatugampolaLp_iff]
  refine ⟨haesm_I, ?_⟩
  let M' := max (a ^ (c * p - ρ)) (b ^ (c * p - ρ))
  have hmeas_w : AEStronglyMeasurable
      (fun t ↦ |t ^ c * katugampolaFracIntegral α ρ a h t| ^ p / t)
      (volume.restrict (Ioo a b)) := by
    have htc : AEStronglyMeasurable (fun t : ℝ ↦ t ^ c) (volume.restrict (Ioo a b)) :=
      (continuousOn_id.rpow_const fun t (ht : t ∈ Ioo a b) ↦
        Or.inl (lt_trans ha ht.1).ne').aestronglyMeasurable measurableSet_Ioo
    have hrpow_m : AEStronglyMeasurable
        (fun t ↦ |t ^ c * katugampolaFracIntegral α ρ a h t| ^ p)
        (volume.restrict (Ioo a b)) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
        (htc.mul haesm_I).norm
    exact (hrpow_m.mul measurable_inv.aestronglyMeasurable).congr
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  refine (hcomp_int_p.const_mul M').mono' hmeas_w ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := lt_trans ha ht.1
  have hnn : 0 ≤ |t ^ c * katugampolaFracIntegral α ρ a h t| ^ p / t :=
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ht0.le
  rw [Real.norm_of_nonneg hnn, hG_eq ht]
  dsimp only [Function.comp_apply]
  have hpoint :
      |t ^ c * G (katugampolaScale ρ a t)| ^ p / t =
        t ^ (c * p - ρ) * (t ^ (ρ - 1) * |G (katugampolaScale ρ a t)| ^ p) := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 c),
      Real.mul_rpow (Real.rpow_nonneg ht0.le c) (abs_nonneg _),
      ← Real.rpow_mul ht0.le, div_eq_mul_inv]
    have hpow : t ^ (c * p) * t⁻¹ = t ^ (c * p - ρ) * t ^ (ρ - 1) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1
      ring
    calc
      t ^ (c * p) * |G (katugampolaScale ρ a t)| ^ p * t⁻¹ =
          (t ^ (c * p) * t⁻¹) * |G (katugampolaScale ρ a t)| ^ p := by ring
      _ = t ^ (c * p - ρ) * (t ^ (ρ - 1) * |G (katugampolaScale ρ a t)| ^ p) := by
          rw [hpow]; ring
  rw [hpoint]
  exact mul_le_mul_of_nonneg_right (rpow_le_max_of_mem_Ioo ha ht)
    (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg (abs_nonneg _) _))

/-- **Lemma 2.4, Part 2 (`Theory_of_Nonlinear_Caputo-Katugampola.tex:348-351`)**:
Explicit $X_c^p(a, b)$ operator norm bound for $I_{a^+}^{\alpha; \rho}$ ($1 \le p < \infty$,
$\alpha > 0$, $\rho > 0$, $0 < a < b$):
$$\|I_{a^+}^{\alpha; \rho} h\|_{X_c^p(a, b)} \le
  \left(\max(a^{c p - \rho}, b^{c p - \rho})\,\max(a^{\rho - c p}, b^{\rho - c p})\right)^{1/p}
  \frac{((b^\rho - a^\rho)/\rho)^\alpha}{\Gamma(\alpha + 1)}\,\|h\|_{X_c^p(a, b)}.$$ -/
theorem katugampolaLpNorm_katugampolaFracIntegral_le {α ρ c p a b : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hp : 1 ≤ p) (ha : 0 < a) (hab : a < b)
    (hh : MemKatugampolaLp c p a b h) :
    katugampolaLpNorm c p a b (katugampolaFracIntegral α ρ a h) ≤
      (max (a ^ (c * p - ρ)) (b ^ (c * p - ρ)) *
          max (a ^ (ρ - c * p)) (b ^ (ρ - c * p))) ^ (1 / p) *
        (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)) *
        katugampolaLpNorm c p a b h := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let ψInv := Function.invFunOn (katugampolaScale ρ a) (Icc a b)
  have hT : 0 < katugampolaScale ρ a b := by
    rw [katugampolaScale_apply]
    exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow ha.le hab hρ)) hρ
  have hψ : IsIncreasingC1On a b (katugampolaScale ρ a) :=
    isIncreasingC1On_katugampolaScale hρ ha hab
  have himg : katugampolaScale ρ a '' Ioo a b = Ioo 0 (katugampolaScale ρ a b) :=
    katugampolaScale_image_Ioo hρ ha hab
  obtain ⟨hint_g, hmemLp_g, hle_g⟩ := memLp_comp_invFunOn_of_memKatugampolaLp hp hρ ha hab hh
  let G := riemannLiouvilleIntegral α 0 (h ∘ ψInv)
  have hG_eq : EqOn (katugampolaFracIntegral α ρ a h) (G ∘ katugampolaScale ρ a) (Ioo a b) := by
    intro t ht
    rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hψ (Ioo_subset_Icc_self ht),
      katugampolaScale_self]
    rfl
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  let kα : ℝ → ℝ := fun u ↦ u ^ (α - 1) / Real.Gamma α
  have hk_int : IntegrableOn kα (Ioo 0 (katugampolaScale ρ a b)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const (Real.Gamma α)
  have hk_norm : ∫ u in Ioo 0 (katugampolaScale ρ a b), |kα u| =
      (katugampolaScale ρ a b) ^ α / Real.Gamma (α + 1) := by
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hcongr : ∫ u in Ioo 0 (katugampolaScale ρ a b), |kα u| =
        (Real.Gamma α)⁻¹ * ∫ u in Ioo 0 (katugampolaScale ρ a b), u ^ (α - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      dsimp [kα]
      rw [abs_div, abs_of_nonneg (Real.rpow_nonneg hu.1.le _), abs_of_pos hGα]
      ring
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero,
      Real.Gamma_add_one hα.ne']
    field_simp [hα.ne', hGα.ne']
  have hG_memLp : MemLp G (ENNReal.ofReal p)
      (volume.restrict (Ioo 0 (katugampolaScale ρ a b))) := by
    dsimp [G]
    rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
    exact MemLp.causalConv hp1 hk_int hmemLp_g
  have hyoung := eLpNorm_causalConv_le hp1 hk_int hmemLp_g
  rw [causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral, hk_norm] at hyoung
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hp0
  have hG_int_p : IntegrableOn (fun u ↦ |G u| ^ p) (Ioo 0 (katugampolaScale ρ a b)) := by
    have h1 := hG_memLp.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using h1
  have hg_int_p : IntegrableOn (fun u ↦ |(h ∘ ψInv) u| ^ p) (Ioo 0 (katugampolaScale ρ a b)) := by
    have h1 := hmemLp_g.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using h1
  have heLp_eq : ∀ {f : ℝ → ℝ}
      (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo 0 (katugampolaScale ρ a b))))
      (hf_int : IntegrableOn (fun u ↦ |f u| ^ p) (Ioo 0 (katugampolaScale ρ a b))),
      (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo 0 (katugampolaScale ρ a b)))).toReal =
        (∫ u in Ioo 0 (katugampolaScale ρ a b), |f u| ^ p) ^ (1 / p) := by
    intro f hf hf_int
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow]
    congr 1
    have h2 : (∫ x in Ioo 0 (katugampolaScale ρ a b), |f x| ^ p) =
        (∫⁻ x in Ioo 0 (katugampolaScale ρ a b), ‖f x‖ₑ ^ p).toReal := by
      rw [← ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1
      refine (ofReal_integral_eq_lintegral_ofReal hf_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).trans ?_
      refine lintegral_congr_ae ?_
      filter_upwards with x
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.eNorm_eq_ofReal_abs]
    exact h2.symm
  have hyoung_real :
      (∫ u in Ioo 0 (katugampolaScale ρ a b), |G u| ^ p) ^ (1 / p) ≤
        ((katugampolaScale ρ a b) ^ α / Real.Gamma (α + 1)) *
          (∫ u in Ioo 0 (katugampolaScale ρ a b), |(h ∘ ψInv) u| ^ p) ^ (1 / p) := by
    have hfin : ENNReal.ofReal ((katugampolaScale ρ a b) ^ α / Real.Gamma (α + 1)) *
        eLpNorm (h ∘ ψInv) (ENNReal.ofReal p)
          (volume.restrict (Ioo 0 (katugampolaScale ρ a b))) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmemLp_g.eLpNorm_lt_top.ne
    have htr := ENNReal.toReal_mono hfin hyoung
    have hK_nn : 0 ≤ (katugampolaScale ρ a b) ^ α / Real.Gamma (α + 1) :=
      div_nonneg (Real.rpow_nonneg hT.le _) (Real.Gamma_pos_of_pos (by linarith)).le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK_nn, heLp_eq hG_memLp hG_int_p,
      heLp_eq hmemLp_g hg_int_p] at htr
    exact htr
  have heq_G := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_katugampolaScale hρ.ne' (lt_trans ha ht.1)).hasDerivWithinAt)
    (hψ.strictMonoOn.injOn.mono Ioo_subset_Icc_self) (fun u ↦ |G u| ^ p)
  rw [himg] at heq_G
  have hint_G_eq : ∫ t in Ioo a b, t ^ (ρ - 1) * |G (katugampolaScale ρ a t)| ^ p =
      ∫ u in Ioo 0 (katugampolaScale ρ a b), |G u| ^ p := by
    rw [heq_G]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [abs_of_pos (Real.rpow_pos_of_pos (lt_trans ha ht.1) _), smul_eq_mul]
  have hcov_Gp := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_katugampolaScale hρ.ne' (lt_trans ha ht.1)).hasDerivWithinAt)
    (hψ.strictMonoOn.injOn.mono Ioo_subset_Icc_self) (fun u ↦ |G u| ^ p)
  rw [himg] at hcov_Gp
  have hcomp_int_p : IntegrableOn (fun t ↦ t ^ (ρ - 1) * |G (katugampolaScale ρ a t)| ^ p)
      (Ioo a b) := by
    refine (hcov_Gp.mp hG_int_p).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [abs_of_pos (Real.rpow_pos_of_pos (lt_trans ha ht.1) _), smul_eq_mul]
  obtain ⟨_, hI_int⟩ :=
    memKatugampolaLp_iff.mp (hh.katugampolaFracIntegral_mem hα hρ hp ha hab)
  let M₁ := max (a ^ (c * p - ρ)) (b ^ (c * p - ρ))
  let M₂ := max (a ^ (ρ - c * p)) (b ^ (ρ - c * p))
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (Real.rpow_pos_of_pos ha _) (le_max_left _ _)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le (Real.rpow_pos_of_pos ha _) (le_max_left _ _)
  have hI_int_le :
      ∫ t in Ioo a b, |t ^ c * katugampolaFracIntegral α ρ a h t| ^ p / t ≤
        M₁ * ∫ u in Ioo 0 (katugampolaScale ρ a b), |G u| ^ p := by
    rw [← hint_G_eq, ← integral_const_mul]
    refine setIntegral_mono_on hI_int (hcomp_int_p.const_mul M₁) measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := lt_trans ha ht.1
    rw [hG_eq ht]
    dsimp only [Function.comp_apply]
    have hpoint :
        |t ^ c * G (katugampolaScale ρ a t)| ^ p / t =
          t ^ (c * p - ρ) * (t ^ (ρ - 1) * |G (katugampolaScale ρ a t)| ^ p) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 c),
        Real.mul_rpow (Real.rpow_nonneg ht0.le c) (abs_nonneg _),
        ← Real.rpow_mul ht0.le, div_eq_mul_inv]
      have hpow : t ^ (c * p) * t⁻¹ = t ^ (c * p - ρ) * t ^ (ρ - 1) := by
        rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
        congr 1
        ring
      calc
        t ^ (c * p) * |G (katugampolaScale ρ a t)| ^ p * t⁻¹ =
            (t ^ (c * p) * t⁻¹) * |G (katugampolaScale ρ a t)| ^ p := by ring
        _ = t ^ (c * p - ρ) * (t ^ (ρ - 1) * |G (katugampolaScale ρ a t)| ^ p) := by
            rw [hpow]; ring
    rw [hpoint]
    exact mul_le_mul_of_nonneg_right (rpow_le_max_of_mem_Ioo ha ht)
      (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg (abs_nonneg _) _))
  have h1p_nn : 0 ≤ 1 / p := div_nonneg zero_le_one hp0.le
  have hG_nn : 0 ≤ ∫ u in Ioo 0 (katugampolaScale ρ a b), |G u| ^ p :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hg_nn : 0 ≤ ∫ u in Ioo 0 (katugampolaScale ρ a b), |(h ∘ ψInv) u| ^ p :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hh_nn : 0 ≤ ∫ t in Ioo a b, |t ^ c * h t| ^ p / t :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (lt_trans ha ht.1).le
  have hI_nn : 0 ≤ ∫ t in Ioo a b, |t ^ c * katugampolaFracIntegral α ρ a h t| ^ p / t :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (lt_trans ha ht.1).le
  have hK_nn : 0 ≤ (katugampolaScale ρ a b) ^ α / Real.Gamma (α + 1) :=
    div_nonneg (Real.rpow_nonneg hT.le _) (Real.Gamma_pos_of_pos (by linarith)).le
  calc
    katugampolaLpNorm c p a b (katugampolaFracIntegral α ρ a h)
      = (∫ t in Ioo a b, |t ^ c * katugampolaFracIntegral α ρ a h t| ^ p / t) ^ (1 / p) := by
        rw [katugampolaLpNorm_def]
    _ ≤ (M₁ * ∫ u in Ioo 0 (katugampolaScale ρ a b), |G u| ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hI_nn hI_int_le h1p_nn
    _ = M₁ ^ (1 / p) * (∫ u in Ioo 0 (katugampolaScale ρ a b), |G u| ^ p) ^ (1 / p) :=
        Real.mul_rpow hM₁_pos.le hG_nn
    _ ≤ M₁ ^ (1 / p) *
          (((katugampolaScale ρ a b) ^ α / Real.Gamma (α + 1)) *
            (∫ u in Ioo 0 (katugampolaScale ρ a b), |(h ∘ ψInv) u| ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hyoung_real (Real.rpow_nonneg hM₁_pos.le _)
    _ ≤ M₁ ^ (1 / p) *
          (((katugampolaScale ρ a b) ^ α / Real.Gamma (α + 1)) *
            (M₂ * ∫ t in Ioo a b, |t ^ c * h t| ^ p / t) ^ (1 / p)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg_nn hle_g h1p_nn) hK_nn)
          (Real.rpow_nonneg hM₁_pos.le _)
    _ = (M₁ * M₂) ^ (1 / p) * (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)) *
          katugampolaLpNorm c p a b h := by
        rw [Real.mul_rpow hM₂_pos.le hh_nn, Real.mul_rpow hM₁_pos.le hM₂_pos.le,
          katugampolaLpNorm_def, katugampolaScale_apply]
        ring

/-- **Lemma 2.4 (`Theory_of_Nonlinear_Caputo-Katugampola.tex:348-351`)**:
Boundedness of $I_{a^+}^{\alpha; \rho}$ on $X_c^p(a, b)$ ($1 \le p < \infty$, $\alpha > 0$,
$\rho > 0$, $0 < a < b$): there exists $K > 0$ such that for all $h \in X_c^p(a, b)$,
$I_{a^+}^{\alpha; \rho} h \in X_c^p(a, b)$ and
$\|I_{a^+}^{\alpha; \rho} h\|_{X_c^p} \le K\,\|h\|_{X_c^p}$. -/
theorem exists_katugampolaLpNorm_katugampolaFracIntegral_le {α ρ c p a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hp : 1 ≤ p) (ha : 0 < a) (hab : a < b) :
    ∃ K > 0, ∀ h : ℝ → ℝ, MemKatugampolaLp c p a b h →
      MemKatugampolaLp c p a b (katugampolaFracIntegral α ρ a h) ∧
        katugampolaLpNorm c p a b (katugampolaFracIntegral α ρ a h) ≤
          K * katugampolaLpNorm c p a b h := by
  let M₁ := max (a ^ (c * p - ρ)) (b ^ (c * p - ρ))
  let M₂ := max (a ^ (ρ - c * p)) (b ^ (ρ - c * p))
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (Real.rpow_pos_of_pos ha _) (le_max_left _ _)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le (Real.rpow_pos_of_pos ha _) (le_max_left _ _)
  have hT_pos : 0 < (b ^ ρ - a ^ ρ) / ρ :=
    div_pos (sub_pos.mpr (Real.rpow_lt_rpow ha.le hab hρ)) hρ
  have hG_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨(M₁ * M₂) ^ (1 / p) * (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)),
    mul_pos (Real.rpow_pos_of_pos (mul_pos hM₁_pos hM₂_pos) _)
      (div_pos (Real.rpow_pos_of_pos hT_pos _) hG_pos),
    fun h hh ↦ ⟨hh.katugampolaFracIntegral_mem hα hρ hp ha hab,
      katugampolaLpNorm_katugampolaFracIntegral_le hα hρ hp ha hab hh⟩⟩

private lemma memKatugampolaLp_one_of_memKatugampolaLpInfty {c a b : ℝ} {h : ℝ → ℝ}
    (ha : 0 < a) (hh : MemKatugampolaLpInfty c a b h) :
    MemKatugampolaLp c 1 a b h := by
  have hh_lp : MemLp (fun t ↦ t ^ c * h t) ⊤ (volume.restrict (Ioo a b)) :=
    memKatugampolaLpInfty_iff.mp hh
  have hmeas_w : AEStronglyMeasurable (fun t ↦ t ^ c * h t) (volume.restrict (Ioo a b)) :=
    hh_lp.aestronglyMeasurable
  have hpow_meas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-c)) (volume.restrict (Ioo a b)) :=
    (continuousOn_id.rpow_const fun t (ht : t ∈ Ioo a b) ↦
      Or.inl (lt_trans ha ht.1).ne').aestronglyMeasurable measurableSet_Ioo
  have hmeas_h : AEStronglyMeasurable h (volume.restrict (Ioo a b)) := by
    refine (hpow_meas.mul hmeas_w).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := lt_trans ha ht.1
    dsimp only [Pi.mul_apply]
    rw [← mul_assoc, ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, one_mul]
  let M := katugampolaLpInftyNorm c a b h
  have hM_nn : 0 ≤ M := by
    dsimp [M]
    rw [katugampolaLpInftyNorm_def]
    exact ENNReal.toReal_nonneg
  have hfin : eLpNormEssSup (fun t ↦ t ^ c * h t) (volume.restrict (Ioo a b)) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top]
    · exact hh_lp.eLpNorm_lt_top.ne
    · exact hmeas_w
  have hae_le : ∀ᵐ t ∂volume.restrict (Ioo a b), |t ^ c * h t| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun t ↦ t ^ c * h t)
      (μ := volume.restrict (Ioo a b))] with t ht
    have h1 := ENNReal.toReal_mono hfin ht
    simpa [M, katugampolaLpInftyNorm_def, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal
      (abs_nonneg _)] using h1
  have hint_dom : IntegrableOn (fun _ : ℝ ↦ M / a) (Ioo a b) :=
    integrableOn_const (by simp)
  have hinv_meas : AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹) (volume.restrict (Ioo a b)) :=
    (continuousOn_id.inv₀ fun t (ht : t ∈ Ioo a b) ↦
      (lt_trans ha ht.1).ne').aestronglyMeasurable measurableSet_Ioo
  have hmeas_int : AEStronglyMeasurable (fun t ↦ |t ^ c * h t| ^ (1 : ℝ) / t)
      (volume.restrict (Ioo a b)) :=
    (hmeas_w.norm.mul hinv_meas).congr
      (Eventually.of_forall fun t ↦ by simp [Real.rpow_one, div_eq_mul_inv])
  rw [memKatugampolaLp_iff]
  refine ⟨hmeas_h, hint_dom.mono' hmeas_int ?_⟩
  filter_upwards [hae_le, ae_restrict_mem measurableSet_Ioo] with t ht_le ht
  have ht0 : 0 < t := lt_trans ha ht.1
  rw [Real.rpow_one, Real.norm_of_nonneg (div_nonneg (abs_nonneg _) ht0.le)]
  exact div_le_div₀ hM_nn ht_le ha ht.1.le

/-- **Lemma 2.4 ($p = \infty$ case, `Theory_of_Nonlinear_Caputo-Katugampola.tex:348-351`)**:
For $\alpha > 0$, $\rho > 0$, $c \in \mathbb{R}$, and $0 < a < b$, $I_{a^+}^{\alpha; \rho}$ maps
$X_c^\infty(a, b)$ into $X_c^\infty(a, b)$ with explicit bound
$$\|I_{a^+}^{\alpha; \rho} h\|_{X_c^\infty} \le
  \max(a^c, b^c) \max(a^{-c}, b^{-c})
    \frac{((b^\rho - a^\rho)/\rho)^\alpha}{\Gamma(\alpha + 1)} \|h\|_{X_c^\infty}.$$ -/
theorem MemKatugampolaLpInfty.katugampolaFracIntegral_mem_and_norm_le {α ρ c a b : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hh : MemKatugampolaLpInfty c a b h) :
    MemKatugampolaLpInfty c a b (katugampolaFracIntegral α ρ a h) ∧
      katugampolaLpInftyNorm c a b (katugampolaFracIntegral α ρ a h) ≤
        max (a ^ c) (b ^ c) * max (a ^ (-c)) (b ^ (-c)) *
          (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)) *
          katugampolaLpInftyNorm c a b h := by
  have hh_lp : MemLp (fun t ↦ t ^ c * h t) ⊤ (volume.restrict (Ioo a b)) :=
    memKatugampolaLpInfty_iff.mp hh
  have hh1 : MemKatugampolaLp c 1 a b h := memKatugampolaLp_one_of_memKatugampolaLpInfty ha hh
  have hI_meas : AEStronglyMeasurable (katugampolaFracIntegral α ρ a h)
      (volume.restrict (Ioo a b)) :=
    (memKatugampolaLp_iff.mp (hh1.katugampolaFracIntegral_mem hα hρ le_rfl ha hab)).1
  have hpow_meas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ c) (volume.restrict (Ioo a b)) :=
    (continuousOn_id.rpow_const fun t (ht : t ∈ Ioo a b) ↦
      Or.inl (lt_trans ha ht.1).ne').aestronglyMeasurable measurableSet_Ioo
  have hmeas_prod : AEStronglyMeasurable (fun t ↦ t ^ c * katugampolaFracIntegral α ρ a h t)
      (volume.restrict (Ioo a b)) := hpow_meas.mul hI_meas
  let M := katugampolaLpInftyNorm c a b h
  have hM_nn : 0 ≤ M := by
    dsimp [M]
    rw [katugampolaLpInftyNorm_def]
    exact ENNReal.toReal_nonneg
  let A₁ := max (a ^ c) (b ^ c)
  let A₂ := max (a ^ (-c)) (b ^ (-c))
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le (Real.rpow_pos_of_pos ha c) (le_max_left _ _)
  have hA₂_pos : 0 < A₂ := lt_of_lt_of_le (Real.rpow_pos_of_pos ha (-c)) (le_max_left _ _)
  let K := ((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)
  have hK_nn : 0 ≤ K :=
    div_nonneg (Real.rpow_nonneg (div_nonneg
      (sub_nonneg.mpr (Real.rpow_le_rpow ha.le hab.le hρ.le)) hρ.le) _)
      (Real.Gamma_pos_of_pos (by linarith)).le
  have hfin : eLpNormEssSup (fun t ↦ t ^ c * h t) (volume.restrict (Ioo a b)) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top]
    · exact hh_lp.eLpNorm_lt_top.ne
    · exact hh_lp.aestronglyMeasurable
  have hae_h : ∀ᵐ s ∂volume.restrict (Ioo a b), ‖h s‖ ≤ A₂ * M := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun t ↦ t ^ c * h t)
      (μ := volume.restrict (Ioo a b)), ae_restrict_mem measurableSet_Ioo] with s hs_le hs
    have hs0 : 0 < s := lt_trans ha hs.1
    have h1 : |s ^ c * h s| ≤ M := by
      have := ENNReal.toReal_mono hfin hs_le
      simpa [M, katugampolaLpInftyNorm_def, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal
        (abs_nonneg _)] using this
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 c)] at h1
    rw [Real.norm_eq_abs]
    have h2 : |h s| = s ^ (-c) * (s ^ c * |h s|) := by
      rw [← mul_assoc, ← Real.rpow_add hs0, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [h2]
    exact mul_le_mul (rpow_le_max_of_mem_Ioo ha hs) h1
      (mul_nonneg (Real.rpow_nonneg hs0.le c) (abs_nonneg _)) hA₂_pos.le
  have hpt_bound :
      ∀ t ∈ Ioo a b, |t ^ c * katugampolaFracIntegral α ρ a h t| ≤ A₁ * A₂ * K * M := by
    intro t ht
    have ht0 : 0 < t := lt_trans ha ht.1
    have hρ' : -1 < ρ - 1 := by linarith
    have hsub_oo : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2.le
    have hae_t : ∀ᵐ s ∂volume.restrict (Ioo a t), ‖h s‖ ≤ A₂ * M :=
      ae_restrict_of_ae_restrict_of_subset hsub_oo hae_h
    have hk_int : IntegrableOn (fun s ↦ (t ^ ρ - s ^ ρ) ^ (α - 1) * s ^ (ρ - 1)) (Ioo a t) := by
      simpa [sub_add_cancel] using integrableOn_katugampolaKernel hρ' hα ha.le ht.1.le
    have hk_eq : ∫ s in Ioo a t, (t ^ ρ - s ^ ρ) ^ (α - 1) * s ^ (ρ - 1) =
        (t ^ ρ - a ^ ρ) ^ α / (ρ * α) := by
      simpa [sub_add_cancel] using katugampolaIntegral_kernel_eq hρ' hα ha.le ht.1.le
    have hI_le : |katugampolaFracIntegral α ρ a h t| ≤ A₂ * M * K := by
      rw [katugampolaFracIntegral_eq_katugampolaIntegral hρ ha.le, katugampolaIntegral_def]
      simp only [sub_add_cancel, smul_eq_mul]
      have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
      rw [abs_mul, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hρ.le _) hG_pos.le)]
      have hint_bound : |∫ s in Ioo a t, (t ^ ρ - s ^ ρ) ^ (α - 1) * s ^ (ρ - 1) * h s| ≤
          ∫ s in Ioo a t, (t ^ ρ - s ^ ρ) ^ (α - 1) * s ^ (ρ - 1) * (A₂ * M) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hk_int.mul_const (A₂ * M)) ?_
        filter_upwards [hae_t, ae_restrict_mem measurableSet_Ioo] with s hs_h hs
        have hs0 : 0 < s := lt_trans ha hs.1
        have hsub_nn : 0 ≤ t ^ ρ - s ^ ρ :=
          sub_nonneg.mpr (Real.rpow_le_rpow hs0.le hs.2.le hρ.le)
        have hk_nn : 0 ≤ (t ^ ρ - s ^ ρ) ^ (α - 1) * s ^ (ρ - 1) :=
          mul_nonneg (Real.rpow_nonneg hsub_nn _) (Real.rpow_nonneg hs0.le _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hs_h) hk_nn
      have hK_t : ρ ^ (1 - α) / Real.Gamma α * ((t ^ ρ - a ^ ρ) ^ α / (ρ * α)) ≤ K := by
        have hsub_t : 0 ≤ t ^ ρ - a ^ ρ :=
          sub_nonneg.mpr (Real.rpow_le_rpow ha.le ht.1.le hρ.le)
        have hsub_le : t ^ ρ - a ^ ρ ≤ b ^ ρ - a ^ ρ :=
          sub_le_sub_right (Real.rpow_le_rpow ht0.le ht.2.le hρ.le) _
        have hEq : ρ ^ (1 - α) / Real.Gamma α * ((t ^ ρ - a ^ ρ) ^ α / (ρ * α)) =
            ((t ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1) := by
          rw [Real.div_rpow hsub_t hρ.le, Real.Gamma_add_one hα.ne',
            show ρ ^ (1 - α) = ρ * (ρ ^ α)⁻¹ by
              rw [sub_eq_add_neg, Real.rpow_add hρ, Real.rpow_one, Real.rpow_neg hρ.le]]
          have hρ_ne : ρ ≠ 0 := hρ.ne'
          have hα_ne : α ≠ 0 := hα.ne'
          have hG_ne : Real.Gamma α ≠ 0 := hG_pos.ne'
          have hρα_ne : ρ ^ α ≠ 0 := (Real.rpow_pos_of_pos hρ α).ne'
          field_simp [hρ_ne, hα_ne, hG_ne, hρα_ne]
        rw [hEq]
        refine div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (div_nonneg hsub_t hρ.le)
            (div_le_div_of_nonneg_right hsub_le hρ.le) hα.le)
          (Real.Gamma_pos_of_pos (by linarith)).le
      calc
        ρ ^ (1 - α) / Real.Gamma α *
            |∫ s in Ioo a t, (t ^ ρ - s ^ ρ) ^ (α - 1) * s ^ (ρ - 1) * h s|
          ≤ ρ ^ (1 - α) / Real.Gamma α *
              (∫ s in Ioo a t, (t ^ ρ - s ^ ρ) ^ (α - 1) * s ^ (ρ - 1) * (A₂ * M)) :=
            mul_le_mul_of_nonneg_left hint_bound
              (div_nonneg (Real.rpow_nonneg hρ.le _) hG_pos.le)
        _ = (ρ ^ (1 - α) / Real.Gamma α * ((t ^ ρ - a ^ ρ) ^ α / (ρ * α))) * (A₂ * M) := by
            rw [integral_mul_const, hk_eq]
            ring
        _ ≤ K * (A₂ * M) := mul_le_mul_of_nonneg_right hK_t (mul_nonneg hA₂_pos.le hM_nn)
        _ = A₂ * M * K := by ring
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 c)]
    calc
      t ^ c * |katugampolaFracIntegral α ρ a h t|
        ≤ A₁ * (A₂ * M * K) :=
          mul_le_mul (rpow_le_max_of_mem_Ioo ha ht) hI_le (abs_nonneg _) hA₁_pos.le
      _ = A₁ * A₂ * K * M := by ring
  have hB_nn : 0 ≤ A₁ * A₂ * K * M := by positivity
  have hmem : MemLp (fun t ↦ t ^ c * katugampolaFracIntegral α ρ a h t) ⊤
      (volume.restrict (Ioo a b)) := by
    refine memLp_top_of_bound hmeas_prod (A₁ * A₂ * K * M) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa [Real.norm_eq_abs] using hpt_bound t ht
  refine ⟨memKatugampolaLpInfty_iff.mpr hmem, ?_⟩
  rw [katugampolaLpInftyNorm_def]
  have hess : eLpNormEssSup (fun t ↦ t ^ c * katugampolaFracIntegral α ρ a h t)
      (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal (A₁ * A₂ * K * M) := by
    have h1 := eLpNorm_le_of_ae_bound (p := ⊤) (C := A₁ * A₂ * K * M)
      (f := fun t ↦ t ^ c * katugampolaFracIntegral α ρ a h t)
      (μ := volume.restrict (Ioo a b)) hmeas_prod (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simpa [Real.norm_eq_abs] using hpt_bound t ht)
    rw [eLpNorm_exponent_top] at h1
    · simpa using h1
    · exact hmeas_prod
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hess).trans_eq (ENNReal.toReal_ofReal hB_nn)

/-- **Lemma 2.4 ($p = \infty$ boundedness, `Theory_of_Nonlinear_Caputo-Katugampola.tex:348-351`)**:
Boundedness of $I_{a^+}^{\alpha; \rho}$ on $X_c^\infty(a, b)$ ($\alpha > 0$, $\rho > 0$,
$0 < a < b$): there exists $K > 0$ such that for all $h \in X_c^\infty(a, b)$,
$I_{a^+}^{\alpha; \rho} h \in X_c^\infty(a, b)$ and
$\|I_{a^+}^{\alpha; \rho} h\|_{X_c^\infty} \le K\,\|h\|_{X_c^\infty}$. -/
theorem exists_katugampolaLpInftyNorm_katugampolaFracIntegral_le {α ρ c a b : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) :
    ∃ K > 0, ∀ h : ℝ → ℝ, MemKatugampolaLpInfty c a b h →
      MemKatugampolaLpInfty c a b (katugampolaFracIntegral α ρ a h) ∧
        katugampolaLpInftyNorm c a b (katugampolaFracIntegral α ρ a h) ≤
          K * katugampolaLpInftyNorm c a b h := by
  let A₁ := max (a ^ c) (b ^ c)
  let A₂ := max (a ^ (-c)) (b ^ (-c))
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le (Real.rpow_pos_of_pos ha c) (le_max_left _ _)
  have hA₂_pos : 0 < A₂ := lt_of_lt_of_le (Real.rpow_pos_of_pos ha (-c)) (le_max_left _ _)
  have hT_pos : 0 < (b ^ ρ - a ^ ρ) / ρ :=
    div_pos (sub_pos.mpr (Real.rpow_lt_rpow ha.le hab hρ)) hρ
  have hG_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  exact ⟨A₁ * A₂ * (((b ^ ρ - a ^ ρ) / ρ) ^ α / Real.Gamma (α + 1)),
    mul_pos (mul_pos hA₁_pos hA₂_pos) (div_pos (Real.rpow_pos_of_pos hT_pos _) hG_pos),
    fun h hh ↦ hh.katugampolaFracIntegral_mem_and_norm_le hα hρ ha hab⟩

/-! ### 2. Lemma 2.5: Semigroup Law and Left-Inverse Property -/

/-- **Lemma 2.5, Part 1 (continuous case,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:353-366`)**:
For $\alpha > 0$, $\beta > 0$, $\rho > 0$, $0 < a < b$, $h$ continuous on $[a, b]$, and
$t \in [a, b]$,
$$I_{a^+}^{\alpha; \rho} I_{a^+}^{\beta; \rho} h(t) = I_{a^+}^{\alpha + \beta; \rho} h(t).$$ -/
theorem katugampolaFracIntegral_katugampolaFracIntegral_of_continuousOn {α β ρ a b t : ℝ}
    {h : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hh : ContinuousOn h (Icc a b)) (ht : t ∈ Icc a b) :
    katugampolaFracIntegral α ρ a (katugampolaFracIntegral β ρ a h) t =
      katugampolaFracIntegral (α + β) ρ a h t := by
  have hψ : IsIncreasingC1On a b (katugampolaScale ρ a) :=
    isIncreasingC1On_katugampolaScale hρ ha hab
  rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
    katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
    psiRiemannLiouvilleIntegral_congr
      (g := psiRiemannLiouvilleIntegral (katugampolaScale ρ a) β a h)
      (fun s _ ↦ katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha h),
    psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral hα hβ hψ hh ht]

/-- **Lemma 2.5, Part 1 ($X_c^p(a, b)$ case,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:353-366`)**:
For $\alpha > 0$, $\beta > 0$, $1 \le p < \infty$, $\rho > 0$, $c \in \mathbb{R}$, $0 < a < b$,
and $h \in X_c^p(a, b)$,
$$I_{a^+}^{\alpha; \rho} I_{a^+}^{\beta; \rho} h(t) = I_{a^+}^{\alpha + \beta; \rho} h(t)
\quad \text{for a.e. } t \in (a, b).$$
(This holds for every $c \in \mathbb{R}$ on $0 < a < b$, generalizing the paper's $\rho \ge c$
restriction.) -/
theorem katugampolaFracIntegral_katugampolaFracIntegral_ae_of_memKatugampolaLp
    {α β ρ c p a b : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 1 ≤ p) (hρ : 0 < ρ)
    (ha : 0 < a) (hab : a < b) (hh : MemKatugampolaLp c p a b h) :
    katugampolaFracIntegral α ρ a (katugampolaFracIntegral β ρ a h) =ᵐ[volume.restrict (Ioo a b)]
      katugampolaFracIntegral (α + β) ρ a h := by
  let ψInv := Function.invFunOn (katugampolaScale ρ a) (Icc a b)
  have hψ : IsIncreasingC1On a b (katugampolaScale ρ a) :=
    isIncreasingC1On_katugampolaScale hρ ha hab
  have himg : katugampolaScale ρ a '' Ioo a b = Ioo 0 (katugampolaScale ρ a b) :=
    katugampolaScale_image_Ioo hρ ha hab
  obtain ⟨hint_g, _, _⟩ := memLp_comp_invFunOn_of_memKatugampolaLp hp hρ ha hab hh
  let F₁ := riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral β 0 (h ∘ ψInv))
  let F₂ := riemannLiouvilleIntegral (α + β) 0 (h ∘ ψInv)
  have hF_ae : F₁ =ᵐ[volume.restrict (Ioo 0 (katugampolaScale ρ a b))] F₂ :=
    riemannLiouvilleIntegral_comp_ae hα hβ hint_g
  have hF₁_int : IntegrableOn F₁ (Ioo 0 (katugampolaScale ρ a b)) :=
    (hint_g.riemannLiouvilleIntegral hβ).riemannLiouvilleIntegral hα
  have hF₂_int : IntegrableOn F₂ (Ioo 0 (katugampolaScale ρ a b)) :=
    hint_g.riemannLiouvilleIntegral (add_pos hα hβ)
  have hdiff_int : IntegrableOn (fun u ↦ |F₁ u - F₂ u|) (Ioo 0 (katugampolaScale ρ a b)) :=
    (hF₁_int.sub hF₂_int).norm
  have hdiff_zero : ∫ u in Ioo 0 (katugampolaScale ρ a b), |F₁ u - F₂ u| = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hF_ae] with u hu
    simp [hu]
  have hcov := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_katugampolaScale hρ.ne' (lt_trans ha ht.1)).hasDerivWithinAt)
    (hψ.strictMonoOn.injOn.mono Ioo_subset_Icc_self) (fun u ↦ |F₁ u - F₂ u|)
  rw [himg] at hcov
  have hpull_int : IntegrableOn
      (fun t ↦ t ^ (ρ - 1) * |F₁ (katugampolaScale ρ a t) - F₂ (katugampolaScale ρ a t)|)
      (Ioo a b) := by
    refine (hcov.mp hdiff_int).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [abs_of_pos (Real.rpow_pos_of_pos (lt_trans ha ht.1) _), smul_eq_mul]
  have heq_int := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_katugampolaScale hρ.ne' (lt_trans ha ht.1)).hasDerivWithinAt)
    (hψ.strictMonoOn.injOn.mono Ioo_subset_Icc_self) (fun u ↦ |F₁ u - F₂ u|)
  rw [himg] at heq_int
  have hpull_zero :
      ∫ t in Ioo a b,
        t ^ (ρ - 1) * |F₁ (katugampolaScale ρ a t) - F₂ (katugampolaScale ρ a t)| = 0 := by
    rw [← hdiff_zero, heq_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [abs_of_pos (Real.rpow_pos_of_pos (lt_trans ha ht.1) _), smul_eq_mul]
  have hae_zero :
      (fun t ↦ t ^ (ρ - 1) * |F₁ (katugampolaScale ρ a t) - F₂ (katugampolaScale ρ a t)|)
        =ᵐ[volume.restrict (Ioo a b)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact mul_nonneg (Real.rpow_nonneg (lt_trans ha ht.1).le _) (abs_nonneg _))
      hpull_int).mp hpull_zero
  filter_upwards [hae_zero, ae_restrict_mem measurableSet_Ioo] with t ht0 ht
  have ht_cc : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hF1_eq : katugampolaFracIntegral α ρ a (katugampolaFracIntegral β ρ a h) t =
      F₁ (katugampolaScale ρ a t) := by
    rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hψ ht_cc,
      katugampolaScale_self]
    refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
    have hψt : katugampolaScale ρ a t ≤ katugampolaScale ρ a b :=
      hψ.strictMonoOn.monotoneOn ht_cc ⟨hab.le, le_rfl⟩ ht.2.le
    have hu_cc : u ∈ Icc (katugampolaScale ρ a a) (katugampolaScale ρ a b) := by
      rw [katugampolaScale_self]
      exact ⟨hu.1.le, hu.2.le.trans hψt⟩
    have hmaps : ψInv u ∈ Icc a b :=
      ((hψ.strictMonoOn.injOn.bijOn_image).surjOn.mapsTo_invFunOn)
        (by rwa [hψ.continuousOn.image_Icc_of_monotoneOn hab.le hψ.strictMonoOn.monotoneOn])
    have hright : katugampolaScale ρ a (ψInv u) = u :=
      ((hψ.strictMonoOn.injOn.bijOn_image).invOn_invFunOn.2)
        (by rwa [hψ.continuousOn.image_Icc_of_monotoneOn hab.le hψ.strictMonoOn.monotoneOn])
    dsimp only [Function.comp_apply]
    rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hψ hmaps,
      katugampolaScale_self, hright]
  have hF2_eq : katugampolaFracIntegral (α + β) ρ a h t = F₂ (katugampolaScale ρ a t) := by
    rw [katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha,
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hψ ht_cc,
      katugampolaScale_self]
  rw [hF1_eq, hF2_eq]
  have hrp_ne : t ^ (ρ - 1) ≠ 0 := (Real.rpow_pos_of_pos (lt_trans ha ht.1) _).ne'
  have habs0 : |F₁ (katugampolaScale ρ a t) - F₂ (katugampolaScale ρ a t)| = 0 := by
    rcases mul_eq_zero.mp ht0 with h1 | h2
    · exact absurd h1 hrp_ne
    · exact h2
  exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

/-- **Lemma 2.5, Part 2 (`\label{L2}`, `Theory_of_Nonlinear_Caputo-Katugampola.tex:353-366`)**:
For $0 < \alpha < 1$, $\rho > 0$, $0 < a < b$, $h$ continuous on $[a, b]$, and $t \in (a, b)$,
$${}^c D_{a^+}^{\alpha; \rho} I_{a^+}^{\alpha; \rho} h(t) = h(t).$$ -/
theorem caputoKatugampolaDeriv_katugampolaFracIntegral_of_continuousOn {α ρ a b t : ℝ}
    {h : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hh : ContinuousOn h (Icc a b)) (ht : t ∈ Ioo a b) :
    caputoKatugampolaDeriv α ρ a (katugampolaFracIntegral α ρ a h) t = h t := by
  let ψ := katugampolaScale ρ a
  have hψ : IsIncreasingC1On a b ψ := isIncreasingC1On_katugampolaScale hρ ha hab
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hsub_zero :
      (fun s ↦ katugampolaFracIntegral α ρ a h s - katugampolaFracIntegral α ρ a h a) =
        katugampolaFracIntegral α ρ a h := by
    ext s
    rw [katugampolaFracIntegral_same, sub_zero]
  have hI_eq : EqOn (katugampolaFracIntegral (1 - α) ρ a (katugampolaFracIntegral α ρ a h))
      (psiRiemannLiouvilleIntegral ψ 1 a h) (Ioo a b) := by
    intro τ hτ
    rw [katugampolaFracIntegral_katugampolaFracIntegral_of_continuousOn h1α hα0 hρ ha hab hh
        (Ioo_subset_Icc_self hτ),
      sub_add_cancel,
      katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha]
  have hfg_cont : ContinuousOn (fun s ↦ deriv ψ s * h s) (Icc a b) := by
    refine ContinuousOn.mul ?_ hh
    have hrp : ContinuousOn (fun s : ℝ ↦ s ^ (ρ - 1)) (Icc a b) :=
      continuousOn_id.rpow_const fun s (hs : s ∈ Icc a b) ↦ Or.inl (lt_of_lt_of_le ha hs.1).ne'
    exact hrp.congr fun s (hs : s ∈ Icc a b) ↦
      deriv_katugampolaScale hρ.ne' (lt_of_lt_of_le ha hs.1)
  have hderiv_I1 : HasDerivAt (psiRiemannLiouvilleIntegral ψ 1 a h) (deriv ψ t * h t) t := by
    refine (intervalIntegral.integral_hasDerivAt_right
      ((hfg_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hfg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hfg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [psiRiemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
      integral_Ioc_eq_integral_Ioo]
    rfl
  rw [caputoKatugampolaDeriv_of_mem_Ioo_zero_one hα0 hα1, hsub_zero,
    katugampolaRLDeriv_of_mem_Ioo_zero_one hα1,
    katugampolaGammaDeriv_eq_psiDeriv hρ.ne' (lt_trans ha ht.1), psiDeriv_def,
    (hI_eq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq,
    hderiv_I1.deriv, smul_eq_mul, inv_mul_cancel_left₀ (hψ.deriv_pos ht).ne']

private lemma iteratedPsiDerivWithin_Icc_psiRiemannLiouvilleIntegral_eq {ρ a b : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) {h : ℝ → ℝ} (hh : ContinuousOn h (Icc a b)) :
    ∀ (k : ℕ) {α : ℝ}, (k : ℝ) < α →
      EqOn (iteratedPsiDerivWithin k (Icc a b) (katugampolaScale ρ a)
          (psiRiemannLiouvilleIntegral (katugampolaScale ρ a) α a h))
        (psiRiemannLiouvilleIntegral (katugampolaScale ρ a) (α - (k : ℝ)) a h) (Icc a b)
  | 0, α, _ => fun t _ ↦ by simp
  | k + 1, α, hα => by
    let ψ := katugampolaScale ρ a
    have hψ : IsIncreasingC1On a b ψ := isIncreasingC1On_katugampolaScale hρ ha hab
    have hαk : (k : ℝ) < α := lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self k)) hα
    have h_ih := iteratedPsiDerivWithin_Icc_psiRiemannLiouvilleIntegral_eq hρ ha hab hh k hαk
    have hrem_pos : 0 < α - ((k + 1 : ℕ) : ℝ) := sub_pos.mpr hα
    let g := psiRiemannLiouvilleIntegral ψ (α - ((k + 1 : ℕ) : ℝ)) a h
    have hg_cont : ContinuousOn g (Icc a b) :=
      continuousOn_psiRiemannLiouvilleIntegral hrem_pos hψ hh
    have hsplit : EqOn (psiRiemannLiouvilleIntegral ψ (α - (k : ℝ)) a h)
        (psiRiemannLiouvilleIntegral ψ 1 a g) (Icc a b) := by
      intro s hs
      dsimp [g]
      rw [psiRiemannLiouvilleIntegral_psiRiemannLiouvilleIntegral zero_lt_one hrem_pos hψ hh hs]
      congr 1
      push_cast
      ring
    have hfg_cont : ContinuousOn (fun s ↦ deriv ψ s * g s) (Icc a b) := by
      refine ContinuousOn.mul ?_ hg_cont
      have hrp : ContinuousOn (fun s : ℝ ↦ s ^ (ρ - 1)) (Icc a b) :=
        continuousOn_id.rpow_const fun s (hs : s ∈ Icc a b) ↦ Or.inl (lt_of_lt_of_le ha hs.1).ne'
      exact hrp.congr fun s (hs : s ∈ Icc a b) ↦
        deriv_katugampolaScale hρ.ne' (lt_of_lt_of_le ha hs.1)
    intro t ht
    let clamp : ℝ → ℝ := fun s ↦ max a (min b s)
    have hclamp_cont : Continuous clamp :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc a b := fun s ↦
      ⟨le_max_left a _, max_le hab.le (min_le_left b s)⟩
    have hclamp_eq : ∀ s ∈ Icc a b, clamp s = s := fun s hs ↦ by
      dsimp [clamp]
      rw [min_eq_right hs.2, max_eq_right hs.1]
    let φext : ℝ → ℝ := fun s ↦ deriv ψ (clamp s) * g (clamp s)
    have hφext_cont : Continuous φext := hfg_cont.comp_continuous hclamp_cont hclamp_mem
    have hderiv_I1 : HasDerivWithinAt (psiRiemannLiouvilleIntegral ψ 1 a g)
        (deriv ψ t * g t) (Icc a b) t := by
      have h1 : HasDerivAt (fun u ↦ ∫ s in a..u, φext s) (φext t) t :=
        intervalIntegral.integral_hasDerivAt_right
          (hφext_cont.intervalIntegrable a t)
          (hφext_cont.stronglyMeasurableAtFilter volume (𝓝 t))
          hφext_cont.continuousAt
      have hφt : φext t = deriv ψ t * g t := by dsimp [φext]; rw [hclamp_eq t ht]
      rw [hφt] at h1
      refine h1.hasDerivWithinAt.congr (fun u hu ↦ ?_) ?_
      · rw [psiRiemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hu.1,
          integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp [φext]
        rw [hclamp_eq s ⟨hs.1.le, hs.2.le.trans hu.2⟩]
      · rw [psiRiemannLiouvilleIntegral_one, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp [φext]
        rw [hclamp_eq s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
    have hderiv_k : HasDerivWithinAt
        (iteratedPsiDerivWithin k (Icc a b) ψ (psiRiemannLiouvilleIntegral ψ α a h))
        (deriv ψ t * g t) (Icc a b) t :=
      hderiv_I1.congr (fun u hu ↦ (h_ih hu).trans (hsplit hu)) ((h_ih ht).trans (hsplit ht))
    rw [iteratedPsiDerivWithin_succ, psiDerivWithin_def,
      hderiv_k.derivWithin (uniqueDiffOn_Icc hab t ht),
      derivWithin_katugampolaScale_Icc hρ.ne' ha hab ht,
      deriv_katugampolaScale hρ.ne' (lt_of_lt_of_le ha ht.1),
      smul_eq_mul, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le ha ht.1) _).ne']

/-- **Lemma 2.5, Part 2 (general order $\alpha > 0$ for `caputoKatugampolaDeriv`,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:353-366`)**:
For any $\alpha > 0$, $\rho > 0$, $0 < a < b$, $h \in \mathcal{C}([a, b], \mathbb{R})$, and
$t \in (a, b)$,
$${}^c D_{a^+}^{\alpha; \rho} I_{a^+}^{\alpha; \rho} h(t) = h(t).$$ -/
theorem caputoKatugampolaDeriv_katugampolaFracIntegral_of_pos {α ρ a b t : ℝ}
    {h : ℝ → ℝ} (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hh : ContinuousOn h (Icc a b)) (ht : t ∈ Ioo a b) :
    caputoKatugampolaDeriv α ρ a (katugampolaFracIntegral α ρ a h) t = h t := by
  let ψ := katugampolaScale ρ a
  rw [caputoKatugampolaDeriv_def]
  split_ifs with hfl
  · let m₀ := Nat.floor α
    have hm₀_eq : α = (m₀ : ℝ) := hfl
    have hn_pos : 1 ≤ m₀ := by
      by_contra hlt
      have h0 : m₀ = 0 := by omega
      rw [h0, Nat.cast_zero] at hm₀_eq
      exact hα.ne' hm₀_eq
    have heq : EqOn (katugampolaFracIntegral α ρ a h)
        (psiRiemannLiouvilleIntegral ψ (m₀ : ℝ) a h) (Ioo a b) := by
      intro s _
      rw [hm₀_eq, katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha]
    have hiter_eq : ∀ m : ℕ, EqOn (katugampolaIteratedDeriv m ρ (katugampolaFracIntegral α ρ a h))
        (katugampolaIteratedDeriv m ρ
          (psiRiemannLiouvilleIntegral ψ (m₀ : ℝ) a h)) (Ioo a b) := by
      intro m
      induction m with
      | zero => simpa only [katugampolaIteratedDeriv_zero] using heq
      | succ m ih =>
        intro s hs
        rw [katugampolaIteratedDeriv_succ, katugampolaIteratedDeriv_succ,
          katugampolaGammaDeriv_def, katugampolaGammaDeriv_def,
          (ih.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)).deriv_eq]
    rw [hiter_eq m₀ ht]
    exact katugampolaIteratedDeriv_psiRiemannLiouvilleIntegral_natCast hρ ha hab hn_pos hh t ht
  · let n := Nat.floor α + 1
    have hn_pos : 1 ≤ n := Nat.succ_pos _
    have hα_lt_n : α < (n : ℝ) := by
      dsimp [n]
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one α
    have hfl_lt : (Nat.floor α : ℝ) < α :=
      lt_of_le_of_ne (Nat.floor_le hα.le) (Ne.symm hfl)
    have hzero : ∀ k ∈ Finset.range n,
        katugampolaIteratedDerivWithin k (Ici a) ρ (katugampolaFracIntegral α ρ a h) a = 0 := by
      intro k hk
      have hk_le : k ≤ Nat.floor α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk_lt_α : (k : ℝ) < α := lt_of_le_of_lt (Nat.cast_le.mpr hk_le) hfl_lt
      have heq_Ici : katugampolaFracIntegral α ρ a h =
          psiRiemannLiouvilleIntegral ψ α a h :=
        funext fun s ↦ katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha h
      rw [heq_Ici,
        eqOn_katugampolaIteratedDerivWithin_Ici_iteratedPsiDerivWithin_Icc hρ ha hab k _
          ⟨le_rfl, hab⟩,
        iteratedPsiDerivWithin_Icc_psiRiemannLiouvilleIntegral_eq hρ ha hab hh k hk_lt_α
          ⟨le_rfl, hab.le⟩]
      exact psiRiemannLiouvilleIntegral_same _ _ _ _
    have hrem : (fun s ↦ katugampolaFracIntegral α ρ a h s -
        ∑ k ∈ Finset.range n,
          (katugampolaIteratedDerivWithin k (Ici a) ρ (katugampolaFracIntegral α ρ a h) a /
            (k.factorial : ℝ)) * ((s ^ ρ - a ^ ρ) / ρ) ^ k) =
        katugampolaFracIntegral α ρ a h := by
      ext s
      rw [Finset.sum_eq_zero (fun k hk ↦ by rw [hzero k hk, zero_div, zero_mul]), sub_zero]
    have hI_eq : EqOn (katugampolaFracIntegral ((n : ℝ) - α) ρ a (katugampolaFracIntegral α ρ a h))
        (psiRiemannLiouvilleIntegral ψ (n : ℝ) a h) (Ioo a b) := by
      intro τ hτ
      rw [katugampolaFracIntegral_katugampolaFracIntegral_of_continuousOn
          (sub_pos.mpr hα_lt_n) hα hρ ha hab hh (Ioo_subset_Icc_self hτ),
        sub_add_cancel, katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha]
    have hiter_eq : ∀ m : ℕ, EqOn
        (katugampolaIteratedDeriv m ρ
          (katugampolaFracIntegral ((n : ℝ) - α) ρ a (katugampolaFracIntegral α ρ a h)))
        (katugampolaIteratedDeriv m ρ (psiRiemannLiouvilleIntegral ψ (n : ℝ) a h)) (Ioo a b) := by
      intro m
      induction m with
      | zero => simpa only [katugampolaIteratedDeriv_zero] using hI_eq
      | succ m ih =>
        intro s hs
        rw [katugampolaIteratedDeriv_succ, katugampolaIteratedDeriv_succ,
          katugampolaGammaDeriv_def, katugampolaGammaDeriv_def,
          (ih.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)).deriv_eq]
    rw [caputoKatugampolaDerivOrder_def, hrem, katugampolaRLDerivOrder_def, hiter_eq n ht]
    exact katugampolaIteratedDeriv_psiRiemannLiouvilleIntegral_natCast hρ ha hab hn_pos hh t ht

/-- **Lemma 2.5, Part 2 (general order $\alpha > 0$,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:353-366`)**:
For any $\alpha > 0$, $\rho > 0$, $0 < a < b$, $h \in \mathcal{C}^1([a, b], \mathbb{R})$, and
$t \in (a, b)$,
$$\mathrm{psiCaputoDeriv}\,\alpha\,a\,\psi_{\rho, a}\,(I_{a^+}^{\alpha; \rho} h)(t) = h(t).$$ -/
theorem psiCaputoDeriv_katugampolaFracIntegral_of_contDiffOn {α ρ a b t : ℝ}
    {h : ℝ → ℝ} (hα : 0 < α) (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (ht : t ∈ Ioo a b) :
    psiCaputoDeriv α a (katugampolaScale ρ a) (katugampolaFracIntegral α ρ a h) t = h t := by
  have hψ : IsIncreasingC1On a b (katugampolaScale ρ a) :=
    isIncreasingC1On_katugampolaScale hρ ha hab
  have heq : EqOn (katugampolaFracIntegral α ρ a h)
      (psiRiemannLiouvilleIntegral (katugampolaScale ρ a) α a h) (Ioo a b) :=
    fun s _ ↦ katugampolaFracIntegral_eq_psiRiemannLiouvilleIntegral hρ ha h
  rw [psiCaputoDeriv_congr heq ht]
  exact psiCaputoDeriv_psiRiemannLiouvilleIntegral hα hab hψ hh ht

/-- **Counterexample to Lemma 2.5, Part 2 on $X_c^p(a, b)$ (`\label{L2}`,
`Theory_of_Nonlinear_Caputo-Katugampola.tex:353-366`)**:
For $\alpha = 3/2 > 0$, $\rho = 1 > 0$, $p = 1 \in [1, \infty)$, $a = 1$, $b = 2$, and
$h(s) = ((s^1 - 1^1)/1)^{1/2 - 1} = (s - 1)^{-1/2}$, one has $h \in X_c^1(1, 2)$ for every
$c \in \mathbb{R}$ (in particular for $c \le 1 = \rho$), while
$I_{1^+}^{3/2; 1} h(t) = \Gamma(1/2) (t - 1)$ on $[1, \infty)$, so
${}^C D_{1^+}^{3/2; 1} (I_{1^+}^{3/2; 1} h)(t) = 0 \ne h(t)$ for every $t \in (1, 2)$. -/
theorem caputoKatugampolaDeriv_katugampolaFracIntegral_counterexample_memKatugampolaLp :
    let h : ℝ → ℝ := fun s ↦ ((s ^ (1 : ℝ) - 1 ^ (1 : ℝ)) / 1) ^ ((1 / 2 : ℝ) - 1)
    (∀ c : ℝ, MemKatugampolaLp c 1 1 2 h) ∧
      ∀ t ∈ Ioo (1 : ℝ) 2,
        caputoKatugampolaDeriv (3 / 2) 1 1 (katugampolaFracIntegral (3 / 2) 1 1 h) t ≠ h t := by
  intro h
  have hh_eq : EqOn h (fun s : ℝ ↦ (s - 1) ^ (-(1 / 2 : ℝ))) (Ioo 1 2) := by
    intro s _
    dsimp [h]
    rw [Real.rpow_one, Real.one_rpow, div_one]
    norm_num
  have hh_cont : ContinuousOn h (Ioo 1 2) := by
    refine ContinuousOn.congr ?_ hh_eq
    exact (continuousOn_id.sub continuousOn_const).rpow_const fun s hs ↦
      Or.inl (sub_pos.mpr hs.1).ne'
  constructor
  · intro c
    rw [memKatugampolaLp_iff]
    refine ⟨hh_cont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    have hint_base : IntegrableOn (fun s : ℝ ↦ (s - 1) ^ (-(1 / 2 : ℝ))) (Ioo 1 2) := by
      have h1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume (0 : ℝ) 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 := h1.comp_sub_right (1 : ℝ)
      rw [zero_add, show (1 : ℝ) + 1 = 2 by norm_num] at h2
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp h2
    let M : ℝ := max ((1 : ℝ) ^ (c - 1)) ((2 : ℝ) ^ (c - 1))
    have hcont_w : ContinuousOn (fun t : ℝ ↦ |t ^ c * h t| ^ (1 : ℝ) / t) (Ioo 1 2) := by
      have htc : ContinuousOn (fun t : ℝ ↦ t ^ c) (Ioo 1 2) :=
        continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_trans zero_lt_one ht.1).ne'
      have h1 : ContinuousOn (fun t : ℝ ↦ |t ^ c * h t|) (Ioo 1 2) := (htc.mul hh_cont).abs
      exact (h1.rpow_const fun _ _ ↦ Or.inr zero_le_one).div continuousOn_id
        fun t ht ↦ (lt_trans zero_lt_one ht.1).ne'
    refine (hint_base.const_mul M).mono' (hcont_w.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht.1
    have htsub : 0 < t - 1 := sub_pos.mpr ht.1
    have hht : h t = (t - 1) ^ (-(1 / 2 : ℝ)) := hh_eq ht
    have hht_pos : 0 < h t := hht ▸ Real.rpow_pos_of_pos htsub _
    have hval : |t ^ c * h t| ^ (1 : ℝ) / t = t ^ (c - 1) * (t - 1) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_one, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 c), abs_of_pos hht_pos,
        hht, mul_div_right_comm, ← Real.rpow_sub_one ht0.ne']
    rw [hval, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht0 _)
      (Real.rpow_pos_of_pos htsub _))]
    exact mul_le_mul_of_nonneg_right (rpow_le_max_of_mem_Ioo zero_lt_one ht)
      (Real.rpow_nonneg htsub.le _)
  · intro t ht
    let F := katugampolaFracIntegral (3 / 2) 1 1 h
    let G : ℝ → ℝ := fun s ↦ Real.Gamma (1 / 2) * (s - 1)
    have hFG : EqOn F G (Ici 1) := by
      intro s hs
      rcases eq_or_lt_of_le hs with rfl | hgt
      · dsimp [F, G]
        rw [katugampolaFracIntegral_same]
        ring
      · dsimp [F, G]
        have hG2 : Real.Gamma (2 : ℝ) = 1 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
            mul_one]
        rw [katugampolaFracIntegral_scale_rpow (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) hgt,
          show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num,
          show (3 / 2 : ℝ) + 1 / 2 - 1 = 1 by norm_num,
          hG2, div_one, Real.rpow_one, Real.rpow_one, Real.one_rpow, div_one]
    have h0 : katugampolaIteratedDerivWithin 0 (Ici 1) 1 F 1 = 0 := by
      simp [F, katugampolaFracIntegral_same]
    have h1 : katugampolaIteratedDerivWithin 1 (Ici 1) 1 F 1 = Real.Gamma (1 / 2) := by
      rw [katugampolaIteratedDerivWithin_succ, katugampolaIteratedDerivWithin_zero,
        katugampolaGammaDerivWithin_def, Real.one_rpow, one_mul, derivWithin_congr hFG (hFG le_rfl)]
      have hd : HasDerivAt G (Real.Gamma (1 / 2)) 1 := by
        simpa [G] using ((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)).const_mul (Real.Gamma (1 / 2))
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (1 : ℝ) 1 le_rfl)
    have hrem : ∀ s ∈ Ici (1 : ℝ),
        F s - ∑ k ∈ Finset.range 2,
          (katugampolaIteratedDerivWithin k (Ici 1) 1 F 1 / (k.factorial : ℝ)) *
            ((s ^ (1 : ℝ) - 1 ^ (1 : ℝ)) / 1) ^ k = 0 := by
      intro s hs
      rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, hFG hs]
      dsimp [G]
      simp [Real.rpow_one]
    have hI0 : katugampolaFracIntegral (((2 : ℕ) : ℝ) - 3 / 2) 1 1
        (fun s ↦ F s - ∑ k ∈ Finset.range 2,
          (katugampolaIteratedDerivWithin k (Ici 1) 1 F 1 / (k.factorial : ℝ)) *
            ((s ^ (1 : ℝ) - 1 ^ (1 : ℝ)) / 1) ^ k) = 0 := by
      ext τ
      rw [katugampolaFracIntegral_def, Pi.zero_apply]
      have hset : ∫ s in Ioo 1 τ,
          s ^ ((1 : ℝ) - 1) * ((τ ^ (1 : ℝ) - s ^ (1 : ℝ)) / 1) ^ ((((2 : ℕ) : ℝ) - 3 / 2) - 1) *
            (F s - ∑ k ∈ Finset.range 2,
              (katugampolaIteratedDerivWithin k (Ici 1) 1 F 1 / (k.factorial : ℝ)) *
                ((s ^ (1 : ℝ) - 1 ^ (1 : ℝ)) / 1) ^ k) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by rw [hrem s hs.1.le, mul_zero]
      rw [hset, mul_zero]
    have hD0 : caputoKatugampolaDeriv (3 / 2) 1 1 F t = 0 := by
      rw [caputoKatugampolaDeriv_of_mem_Ioo (n := 2) (by norm_num) (by norm_num) (by norm_num),
        caputoKatugampolaDerivOrder_def, katugampolaRLDerivOrder_def, hI0]
      have hG0 : katugampolaGammaDeriv 1 0 = 0 := by
        ext s
        simp
      simp [katugampolaIteratedDeriv_succ, hG0]
    have hht_pos : 0 < h t := by
      rw [hh_eq ht]
      exact Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _
    rw [hD0]
    exact hht_pos.ne

/-! ### 3. Theorems 2.7, 2.8, and 2.9: Fixed Point Theorems -/

/-- **Theorem 2.7 (`Theory_of_Nonlinear_Caputo-Katugampola.tex:391-395`)**:
Banach fixed point theorem: let $(X, d)$ be a nonempty complete metric space and $T : X \to X$ a
contraction mapping. Then $T$ has a fixed point. -/
theorem banach_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} {k : ℝ≥0} (hT : ContractingWith k T) :
    ∃ x : X, IsFixedPt T x :=
  ⟨ContractingWith.fixedPoint T hT, hT.fixedPoint_isFixedPt⟩

/-- Existence and uniqueness form of **Theorem 2.7
(`Theory_of_Nonlinear_Caputo-Katugampola.tex:391-395`)**: a contraction mapping $T : X \to X$ on a
nonempty complete metric space $X$ has a unique fixed point. -/
theorem banach_existsUnique_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} {k : ℝ≥0} (hT : ContractingWith k T) :
    ∃! x : X, IsFixedPt T x :=
  ⟨ContractingWith.fixedPoint T hT, hT.fixedPoint_isFixedPt, fun _ hy ↦ hT.fixedPoint_unique hy⟩

/-- **Theorem 2.8 (`Theory_of_Nonlinear_Caputo-Katugampola.tex:397-404`)**:
Krasnoselskii's fixed point theorem: let $X$ be a Banach space, $\Omega$ a nonempty bounded closed
convex subset of $X$, and $T_1, T_2 : X \to X$ mappings such that $T_1 x + T_2 y \in \Omega$ for
every pair $x, y \in \Omega$. If $T_1$ is a contraction on $\Omega$ and $T_2$ is completely
continuous on $\Omega$ (continuous on $\Omega$ and mapping bounded subsets of $\Omega$ into
relatively compact sets), then $T_1 x + T_2 x = x$ has a solution in $\Omega$. -/
theorem krasnoselskii_fixedPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {Ω : Set X} (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {T₁ T₂ : X → X} {K : ℝ≥0} (hK : K < 1) (hT₁ : LipschitzOnWith K T₁ Ω)
    (hT₂_cont : ContinuousOn T₂ Ω)
    (hT₂_comp : ∀ S ⊆ Ω, Bornology.IsBounded S → IsCompact (closure (T₂ '' S)))
    (hsum : ∀ x ∈ Ω, ∀ y ∈ Ω, T₁ x + T₂ y ∈ Ω) :
    ∃ x ∈ Ω, T₁ x + T₂ x = x :=
  NormedSpace.krasnoselskiiFixedPoint_of_bounded hΩ_closed hΩ_conv hΩ_ne hΩ_bdd hK hT₁
    hT₂_cont hT₂_comp hsum

/-- **Theorem 2.9 (`Theory_of_Nonlinear_Caputo-Katugampola.tex:406-418`)**:
Leray–Schauder Nonlinear Alternative: let $X$ be a Banach space and $\Omega \subseteq X$ closed and
convex. Assume that $K$ is a relatively open subset of $\Omega$ ($\exists V$ open in $X$ with
$V \cap \Omega = K$) with $0 \in K$, and $T : X \to X$ maps $\overline{K}$ into $\Omega$
continuously with $\overline{T(\overline{K})}$ compact. Then either:
1. $T$ has a fixed point in $\overline{K}$, or
2. there exists $x \in \partial_\Omega K = \overline{K} \setminus K \subseteq \partial K$ such that
   $x = \lambda T x$ for some $\lambda \in (0, 1)$. -/
theorem leraySchauder_nonlinear_alternative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω K : Set X} (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hK_relOpen : ∃ V : Set X, IsOpen V ∧ V ∩ Ω = K) (h0K : (0 : X) ∈ K)
    {T : X → X} (hT_maps : MapsTo T (closure K) Ω) (hT_cont : ContinuousOn T (closure K))
    (hT_comp : IsCompact (closure (T '' closure K))) :
    (∃ x ∈ closure K, IsFixedPt T x) ∨
      (∃ x ∈ closure K \ K, ∃ lam ∈ Ioo (0 : ℝ) 1, x = lam • T x) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hno_fix, hno_bdy⟩
  rcases hK_relOpen with ⟨V, hV_open, hV_eq⟩
  have hK_sub : K ⊆ Ω := by
    rw [← hV_eq]
    exact inter_subset_right
  have hclK_sub : closure K ⊆ Ω := closure_minimal hK_sub hΩ_closed
  have h0Ω : (0 : X) ∈ Ω := hK_sub h0K
  let A : Set X := Ω \ K
  have hA_eq : A = Ω \ V := by
    dsimp [A]
    rw [← hV_eq, Set.sdiff_inter_self_eq_sdiff]
  have hA_closed : IsClosed A := hA_eq ▸ hΩ_closed.sdiff hV_open
  let g₁ : X → X := fun x ↦ ‖T x‖ • x - ‖x‖ • T x
  let g₂ : X → ℝ := fun x ↦ ‖x‖ - ‖T x‖
  have hg₁_cont : ContinuousOn g₁ (closure K) :=
    (hT_cont.norm.smul continuousOn_id).sub (continuousOn_id.norm.smul hT_cont)
  have hg₂_cont : ContinuousOn g₂ (closure K) :=
    continuousOn_id.norm.sub hT_cont.norm
  let B : Set X := (closure K ∩ g₁ ⁻¹' {(0 : X)}) ∩ (closure K ∩ g₂ ⁻¹' Iic (0 : ℝ))
  have hB_closed : IsClosed B :=
    (hg₁_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton).inter
      (hg₂_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic)
  have hB_iff : ∀ x, x ∈ B ↔ x ∈ closure K ∧ ∃ lam ∈ Icc (0 : ℝ) 1, x = lam • T x := by
    intro x
    constructor
    · rintro ⟨⟨hxK, hg1⟩, ⟨_, hg2⟩⟩
      refine ⟨hxK, ?_⟩
      simp only [mem_preimage, mem_singleton_iff, g₁, sub_eq_zero] at hg1
      simp only [mem_preimage, mem_Iic, g₂, sub_nonpos] at hg2
      rcases eq_or_lt_of_le (norm_nonneg (T x)) with hTx0 | hTx_pos
      · have hx0 : ‖x‖ ≤ 0 := by linarith
        have hx_eq0 : x = 0 := norm_le_zero_iff.mp hx0
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hx_eq0]⟩
      · refine ⟨‖x‖ / ‖T x‖, ⟨div_nonneg (norm_nonneg x) hTx_pos.le,
          (div_le_one hTx_pos).mpr hg2⟩, ?_⟩
        rw [div_eq_inv_mul, mul_smul, ← hg1, inv_smul_smul₀ hTx_pos.ne']
    · rintro ⟨hxK, lam, ⟨hlam0, hlam1⟩, hxeq⟩
      have hnorm : ‖x‖ = lam * ‖T x‖ := by
        nth_rw 1 [hxeq]
        rw [norm_smul, Real.norm_of_nonneg hlam0]
      have hg1 : g₁ x = 0 := by
        change ‖T x‖ • x - ‖x‖ • T x = 0
        have h1 : ‖T x‖ • x = (lam * ‖T x‖) • T x := by
          nth_rw 2 [hxeq]
          rw [smul_smul, mul_comm]
        rw [h1, hnorm, sub_self]
      have hg2 : g₂ x ≤ 0 := by
        dsimp [g₂]
        rw [sub_nonpos, hnorm]
        exact mul_le_of_le_one_left (norm_nonneg (T x)) hlam1
      exact ⟨⟨hxK, hg1⟩, ⟨hxK, hg2⟩⟩
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    obtain ⟨hxK, lam, ⟨hlam0, hlam1⟩, hxeq⟩ := (hB_iff x).mp hxB
    have hxbdy : x ∈ closure K \ K := ⟨hxK, hxA.2⟩
    rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · rw [zero_smul] at hxeq
      exact hxA.2 (hxeq ▸ h0K)
    · rcases eq_or_lt_of_le hlam1 with rfl | hlam_lt1
      · rw [one_smul] at hxeq
        exact hno_fix x hxK hxeq.symm
      · exact hno_bdy x hxbdy lam ⟨hlam_pos, hlam_lt1⟩ hxeq
  obtain ⟨θ, hθA, hθB, hθ01⟩ :=
    exists_continuous_zero_one_of_isClosed hA_closed hB_closed hAB_disj
  classical
  let F : X → X := fun x ↦ if x ∈ closure K then θ x • T x else 0
  have hF_maps : MapsTo F Ω Ω := by
    intro x hxΩ
    dsimp [F]
    split_ifs with hxK
    · have h1 : (1 - θ x) + θ x = 1 := sub_add_cancel 1 (θ x)
      have hconv := hΩ_conv h0Ω (hT_maps hxK)
        (sub_nonneg.mpr (hθ01 x).2) (hθ01 x).1 h1
      simpa using hconv
    · exact h0Ω
  have hΩ_union : Ω = closure K ∪ A := by
    ext x
    simp only [A, mem_union, Set.mem_sdiff]
    exact ⟨fun hx ↦ by by_cases hxK : x ∈ K
                       · exact Or.inl (subset_closure hxK)
                       · exact Or.inr ⟨hx, hxK⟩,
           fun h ↦ h.elim (fun hx ↦ hclK_sub hx) (fun hx ↦ hx.1)⟩
  have hF_cont_clK : ContinuousOn F (closure K) := by
    refine (θ.continuous.continuousOn.smul hT_cont).congr fun x hx ↦ ?_
    simp [F, hx]
  have hF_cont_A : ContinuousOn F A := by
    refine (continuousOn_const (c := (0 : X))).congr fun x hx ↦ ?_
    dsimp [F]
    split_ifs with hxK
    · rw [hθA hx, Pi.zero_apply, zero_smul]
    · rfl
  have hF_cont : ContinuousOn F Ω := by
    rw [hΩ_union]
    exact hF_cont_clK.union_of_isClosed hF_cont_A isClosed_closure hA_closed
  have hF_comp : IsCompact (closure (F '' Ω)) := by
    let S : Set X := (fun p : ℝ × X ↦ p.1 • p.2) '' (Icc 0 1 ×ˢ closure (T '' closure K))
    have hS_comp : IsCompact S :=
      (isCompact_Icc.prod hT_comp).image (continuous_fst.smul continuous_snd)
    refine hS_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hS_comp.isClosed)
    rintro _ ⟨x, _, rfl⟩
    dsimp [F, S]
    split_ifs with hxK
    · exact ⟨(θ x, T x), ⟨hθ01 x, subset_closure (mem_image_of_mem T hxK)⟩, rfl⟩
    · exact ⟨(0, T 0), ⟨⟨le_rfl, zero_le_one⟩,
        subset_closure (mem_image_of_mem T (subset_closure h0K))⟩, zero_smul ℝ (T 0)⟩
  obtain ⟨x₀, hx₀Ω, hx₀_fix⟩ :=
    TauCeti.schauderFixedPoint_closedConvex_continuousOn hΩ_closed hΩ_conv ⟨0, h0Ω⟩
      hF_cont hF_maps hF_comp
  have hx₀_eq : F x₀ = x₀ := hx₀_fix.eq
  have hx₀K : x₀ ∈ K := by
    by_contra hx₀_notK
    have hx₀A : x₀ ∈ A := ⟨hx₀Ω, hx₀_notK⟩
    have hFx₀ : F x₀ = 0 := by
      dsimp [F]
      split_ifs with hxK
      · rw [hθA hx₀A, Pi.zero_apply, zero_smul]
      · rfl
    rw [hFx₀] at hx₀_eq
    exact hx₀_notK (hx₀_eq ▸ h0K)
  have hx₀_clK : x₀ ∈ closure K := subset_closure hx₀K
  have hFx₀_smul : x₀ = θ x₀ • T x₀ := by
    have h1 := hx₀_eq.symm
    dsimp [F] at h1
    simp only [hx₀_clK, ↓reduceIte] at h1
    exact h1
  have hx₀B : x₀ ∈ B := (hB_iff x₀).mpr ⟨hx₀_clK, θ x₀, hθ01 x₀, hFx₀_smul⟩
  have hθ1 : θ x₀ = 1 := hθB hx₀B
  rw [hθ1, one_smul] at hFx₀_smul
  exact hno_fix x₀ hx₀_clK hFx₀_smul.symm

/-- Closed-ball specialization of **Theorem 2.9** on `Metric.closedBall (0 : X) R` for $R > 0$:
either $T$ has a fixed point in `closedBall 0 R`, or there exists $x$ with $\|x\| = R$ and
$\lambda \in (0, 1)$ such that $x = \lambda T x$. -/
theorem leraySchauder_nonlinear_alternative_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {R : ℝ} (hR : 0 < R) {T : X → X}
    (hT_cont : ContinuousOn T (closedBall 0 R))
    (hT_comp : IsCompact (closure (T '' closedBall 0 R))) :
    (∃ x ∈ closedBall (0 : X) R, IsFixedPt T x) ∨
      (∃ x : X, ‖x‖ = R ∧ ∃ lam ∈ Ioo (0 : ℝ) 1, x = lam • T x) := by
  by_cases hno : ∀ x : X, ‖x‖ = R → ∀ lam ∈ Ioo (0 : ℝ) 1, x ≠ lam • T x
  · exact Or.inl (TauCeti.leraySchauderFixedPoint_closedBall hR hT_cont hT_comp hno)
  · push Not at hno
    rcases hno with ⟨x, hxR, lam, hlam, hxeq⟩
    exact Or.inr ⟨x, hxR, lam, hlam, hxeq⟩

end Papers.arxiv_1911_08884
