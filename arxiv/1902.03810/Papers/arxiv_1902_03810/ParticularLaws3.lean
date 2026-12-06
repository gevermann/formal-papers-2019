module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlina Jordanova, "Tails and
   probabilities for p-outside values", arXiv:1902.03810, https://arxiv.org/abs/1902.03810.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_1902_03810.ParticularLaws1
public import Papers.arxiv_1902_03810.ParticularLaws2
public import TauCeti.Probability.Distributions.Gamma.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gompertz.Quantile
public import TauCeti.Probability.Distributions.StudentT.Quantile

import TauCeti.Probability.Distributions.Cauchy.Quantile
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Pareto.Quantile
import TauCeti.Probability.Distributions.Weibull.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Explicit $p$-Outside Probabilities: Gompertz, $p$-Max-Stable, Symmetric, Gamma, and Hill-Horror
# Laws (Section 3, Part 3)

This module completes Section 3 of Pavlina Jordanova,
*Tails and probabilities for $p$-outside values* (`arXiv:1902.03810`):

1. **Gompertz distribution (`(gompertzMeasure α σ⁻¹).map (· + μ)`, $\alpha, \sigma > 0$)**:
   exact left and right $p$-outside probabilities (Eq. (26)), plus the threshold $\alpha \ge 1$
   (more generally $(4/3)^3 \le 1 + \log(4/3)/\alpha$) under which $p_{L,0.25} = 0$ (the source's
   unqualified claim $p_{L,0.25} = 0$ fails for small $\alpha > 0$, e.g. $\alpha = 1/1000$; see
   `README.md`, `## Formalization Notes`).
2. **$H_1$ $p$-max-stable distribution (`(frechetScaleMeasure α 1).map Real.exp`, $\alpha > 0$)**:
   CDF (Eq. (27)), quantile, and exact left and right (Eq. (28)) $p$-outside probabilities.
3. **$H_4$ $p$-max-stable / log-Weibull distribution (`(weibullMeasure α 1).map (-Real.exp ·)`)**:
   CDF, quantile, exact left formula and quartile specialization for all $\alpha > 0$ (extending
   `\alpha \in (0, 2]`), and right formula with repaired guard $R < -1$ (the source's claim
   $R < -1$ for all $\alpha > 0$ fails e.g. at $\alpha = 1, p = 1/4$; see `README.md`).
4. **Log-Pareto distribution $\log\text{-Par}_\alpha$ (`(paretoMeasure 1 α).map Real.exp`)**:
   CDF, quantile, and exact left and right $p$-outside probabilities.
5. **Normal distribution (`gaussianReal μ v`, $v \ne 0$)**:
   location-scale invariance, reflection symmetry $p_{L,p} = p_{R,p}$, and `Real.erf` expression.
6. **Student-$t$ distribution (`studentTMeasure ν`, $\nu > 0$)**:
   reflection symmetry $p_{L,p} = p_{R,p}$, closed-form expression via
   `TauCeti.regularizedIncompleteBeta` and `TauCeti.inverseRegularizedIncompleteBeta`, and exact
   elementary evaluations for $t(1) = \mathrm{Cauchy}(0, 1)$ (`1 / 2 - arctan 7 / π` at $p = 1/4$)
   and $t(2)$ (`1 / 2 - 7 / (4 * √13)` at $p = 1/4$, matching Table 1's `0.0146`).
7. **Gamma distribution (`gammaMeasure α β`, $\alpha, \beta > 0$)**:
   rate invariance and exact formulas via `TauCeti.regularizedGamma` and
   `TauCeti.inverseRegularizedGamma`.
8. **Hill-horror distribution (`(expMeasure 1).map (fun e ↦ e * Real.exp (e / α))`, $\alpha > 0$)**:
   canonical construction, exact quantile formula Eq. (29), and proof that
   $p_{L,0.25}(X) = 0$ for all $\alpha > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_1902_03810

open MeasureTheory ProbabilityTheory Real Set Filter Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Gompertz Distribution -/

section GompertzCase

/-- Continuity of `cdf (gompertzMeasure η b)` (`η, b > 0`). -/
theorem continuous_cdf_gompertzMeasure {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    Continuous (cdf (gompertzMeasure η b)) := by
  let _ : IsProbabilityMeasure (gompertzMeasure η b) := isProbabilityMeasure_gompertzMeasure hη hb
  have : NullSingletonClass (gompertzMeasure η b) := by
    constructor; intro x
    rw [gompertzMeasure_of_pos hη hb,
      Measure.map_apply (by fun_prop) (measurableSet_singleton x)]
    by_cases hx : 0 < x
    · have hsub : (fun e : ℝ ↦ Real.log (1 + e / η) / b) ⁻¹' {x} ⊆
          {η * (Real.exp (b * x) - 1)} ∪ {e : ℝ | ¬ 0 < e} := fun e he ↦ by
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq] at he ⊢
        by_cases he_pos : 0 < e
        · refine Or.inl ?_
          have h1e : 0 < 1 + e / η := by positivity
          have h1 : Real.log (1 + e / η) = b * x := by
            rw [mul_comm]; exact (div_eq_iff hb.ne').mp he
          have h2 : 1 + e / η = Real.exp (b * x) := by rw [← h1, Real.exp_log h1e]
          field_simp [hη.ne'] at h2 ⊢; linarith
        · exact Or.inr he_pos
      have hsing : expMeasure 1 {η * (Real.exp (b * x) - 1)} = 0 := by
        rw [expMeasure_eq_withDensity]
        exact withDensity_absolutelyContinuous volume _ (measure_singleton _)
      exact measure_mono_null hsub
        (measure_union_null hsing (ae_iff.mp (ae_pos_expMeasure 1)))
    · have hsub : (fun e : ℝ ↦ Real.log (1 + e / η) / b) ⁻¹' {x} ⊆ {e : ℝ | ¬ 0 < e} :=
        fun e he ↦ by
          simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq] at he ⊢
          intro he_pos
          have := log_one_add_div_div_pos hη hb he_pos
          linarith
      exact measure_mono_null hsub (ae_iff.mp (ae_pos_expMeasure 1))
  exact Measure.continuous_cdf_of_noAtoms (gompertzMeasure η b)

/-- Section 3 (Gompertz, Eq. (26)), left: for `α, σ > 0`, `μ ∈ ℝ`, and `p ∈ (0, 1/2]`,
`leftOutsideProb ((gompertzMeasure α σ⁻¹).map (· + μ)) p` equals
`1 - exp (-α * (((1 - α⁻¹ * log (1 - p)) / (1 - α⁻¹ * log p) ^ (1 - p)) ^ (1 / p) - 1))`
when `(1 - α⁻¹ * log p) ^ (1 - p) < 1 - α⁻¹ * log (1 - p)`, and `0` otherwise. -/
theorem leftOutsideProb_gompertzMeasure {α σ μ p : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb ((gompertzMeasure α σ⁻¹).map (· + μ)) p =
      if (1 - α⁻¹ * Real.log p) ^ (1 - p) < 1 - α⁻¹ * Real.log (1 - p) then
        1 - Real.exp (-α *
          (((1 - α⁻¹ * Real.log (1 - p)) / (1 - α⁻¹ * Real.log p) ^ (1 - p)) ^ (1 / p) - 1))
      else 0 := by
  let _ : IsProbabilityMeasure (gompertzMeasure α σ⁻¹) :=
    isProbabilityMeasure_gompertzMeasure hα (inv_pos.mpr hσ)
  let _ : IsProbabilityMeasure (gompertzMeasure α 1) :=
    isProbabilityMeasure_gompertzMeasure hα one_pos
  have hscale : gompertzMeasure α σ⁻¹ = (gompertzMeasure α 1).map (σ * ·) := by
    simpa [one_div] using (map_mul_gompertzMeasure hσ α 1).symm
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hp_lt1 : p < 1 := by linarith
  have ha1 : 0 < 1 - α⁻¹ * Real.log (1 - p) := by
    have : Real.log (1 - p) < 0 := Real.log_neg h1p0 h1p1
    nlinarith [inv_pos.mpr hα]
  have ha2 : 0 < 1 - α⁻¹ * Real.log p := by
    have : Real.log p < 0 := Real.log_neg hp0 hp_lt1
    nlinarith [inv_pos.mpr hα]
  have hlf : leftFence (gompertzMeasure α 1) p =
      Real.log (((1 - α⁻¹ * Real.log (1 - p)) /
        (1 - α⁻¹ * Real.log p) ^ (1 - p)) ^ (1 / p)) := by
    rw [leftFence_def, quantile_gompertzMeasure hα one_pos ⟨hp0, hp_lt1⟩,
      quantile_gompertzMeasure hα one_pos ⟨h1p0, h1p1⟩, sub_sub_cancel, div_one, div_one,
      show 1 - Real.log (1 - p) / α = 1 - α⁻¹ * Real.log (1 - p) by ring,
      show 1 - Real.log p / α = 1 - α⁻¹ * Real.log p by ring,
      Real.log_rpow (by positivity), Real.log_div ha1.ne' (by positivity),
      Real.log_rpow ha2]
    ring
  rw [leftOutsideProb_map_add_const μ hp0 hp1, hscale,
    leftOutsideProb_map_const_mul_pos hσ hp0 hp1,
    leftOutsideProb_eq_cdf_of_continuous_cdf _ (continuous_cdf_gompertzMeasure hα one_pos),
    cdf_gompertzMeasure_eq hα one_pos, hlf]
  set Q := ((1 - α⁻¹ * Real.log (1 - p)) / (1 - α⁻¹ * Real.log p) ^ (1 - p)) ^ (1 / p)
  have hQ_pos : 0 < Q := by positivity
  have hiff : 0 < Real.log Q ↔ (1 - α⁻¹ * Real.log p) ^ (1 - p) < 1 - α⁻¹ * Real.log (1 - p) := by
    rw [Real.log_pos_iff hQ_pos.le, Real.one_lt_rpow_iff_of_pos (by positivity)]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact (one_lt_div (by positivity)).mp h1
      · linarith [one_div_pos.mpr hp0]
    · intro h
      exact Or.inl ⟨(one_lt_div (by positivity)).mpr h, one_div_pos.mpr hp0⟩
  by_cases hcond : (1 - α⁻¹ * Real.log p) ^ (1 - p) < 1 - α⁻¹ * Real.log (1 - p)
  · have hpos := hiff.mpr hcond
    rw [ite_eq_right (not_le.mpr hpos), ite_eq_left hcond, one_mul, Real.exp_log hQ_pos]
  · have hle := not_lt.mp (mt hiff.mp hcond)
    rw [ite_eq_left hle, ite_eq_right hcond]

/-- Section 3 (Gompertz quartile left specialization, repaired with `1 ≤ α` since for very small
`α > 0` such as `α = 1/1000`, `p_{L,0.25} > 0`; see `README.md`):
for `α ≥ 1` and `σ > 0`, `leftOutsideProb ((gompertzMeasure α σ⁻¹).map (· + μ)) (1 / 4) = 0`. -/
theorem leftOutsideProb_gompertzMeasure_quarter_of_one_le {α σ μ : ℝ} (hα : 1 ≤ α) (hσ : 0 < σ) :
    leftOutsideProb ((gompertzMeasure α σ⁻¹).map (· + μ)) (1 / 4) = 0 := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  rw [leftOutsideProb_gompertzMeasure hα_pos hσ (by norm_num) (by norm_num), ite_eq_right]
  intro hlt
  have hlog4 : Real.log (4 : ℝ) = -Real.log (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hlog43 : Real.log (4 / 3 : ℝ) = -Real.log (1 - (1 / 4 : ℝ)) := by
    rw [show (1 - (1 / 4 : ℝ)) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have h1 : 1 - α⁻¹ * Real.log (1 - (1 / 4 : ℝ)) = 1 + α⁻¹ * Real.log (4 / 3) := by
    rw [hlog43]; ring
  have h2 : 1 - α⁻¹ * Real.log (1 / 4 : ℝ) = 1 + α⁻¹ * Real.log 4 := by
    rw [hlog4]; ring
  rw [h1, h2, show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num] at hlt
  -- Bound `log (4 / 3) ≤ 1 / 3` and `1 ≤ log 4`
  have hl43_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have hl4_ge : (1 : ℝ) ≤ Real.log 4 := by
    have hexp : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
  -- Show `(1 + c / 3) ^ 4 ≤ (1 + c) ^ 3` for `c = α⁻¹ ∈ (0, 1]`
  set c := α⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hα_pos
  have hc_le1 : c ≤ 1 := inv_le_one_of_one_le₀ hα
  have hupper : 1 + c * Real.log (4 / 3) ≤ 1 + c / 3 := by nlinarith
  have hlower : 1 + c ≤ 1 + c * Real.log 4 := by nlinarith
  have hpow4 : ((1 + c * Real.log 4) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) <
      (1 + c * Real.log (4 / 3)) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num : (4 : ℕ) ≠ 0)
  rw [← Real.rpow_natCast ((1 + c * Real.log 4) ^ (3 / 4 : ℝ)) 4,
    ← Real.rpow_mul (by positivity), show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num,
    Real.rpow_natCast] at hpow4
  have hle_lhs : (1 + c * Real.log (4 / 3)) ^ (4 : ℕ) ≤ (1 + c / 3) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hupper 4
  have hle_rhs : (1 + c) ^ (3 : ℕ) ≤ (1 + c * Real.log 4) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hlower 3
  have hpoly : (1 + c / 3) ^ (4 : ℕ) ≤ (1 + c) ^ (3 : ℕ) := by
    have : 0 ≤ (1 + c) ^ (3 : ℕ) - (1 + c / 3) ^ (4 : ℕ) := by
      have hid : (1 + c) ^ (3 : ℕ) - (1 + c / 3) ^ (4 : ℕ) =
          c * (5 / 3 + 7 / 3 * c + 23 / 27 * c ^ 2 - c ^ 3 / 81) := by ring
      rw [hid]
      have hsub : c ^ 3 / 81 ≤ 1 / 81 := by
        have hc3 : c ^ 3 ≤ 1 := pow_le_one₀ hc_pos.le hc_le1
        linarith
      have hbr : 0 ≤ 5 / 3 + 7 / 3 * c + 23 / 27 * c ^ 2 - c ^ 3 / 81 := by
        have hpos : 0 ≤ 5 / 3 - (1 / 81 : ℝ) + 7 / 3 * c + 23 / 27 * c ^ 2 := by positivity
        linarith
      exact mul_nonneg hc_pos.le hbr
    linarith
  linarith

/-- Section 3 (Gompertz, Eq. (26)), right: for `α, σ > 0`, `μ ∈ ℝ`, and `p ∈ (0, 1/2]`,
`rightOutsideProb ((gompertzMeasure α σ⁻¹).map (· + μ)) p =
  exp (-α * (((1 - α⁻¹ * log p) / (1 - α⁻¹ * log (1 - p)) ^ (1 - p)) ^ (1 / p) - 1))`. -/
theorem rightOutsideProb_gompertzMeasure {α σ μ p : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb ((gompertzMeasure α σ⁻¹).map (· + μ)) p =
      Real.exp (-α *
        (((1 - α⁻¹ * Real.log p) / (1 - α⁻¹ * Real.log (1 - p)) ^ (1 - p)) ^ (1 / p) - 1)) := by
  let _ : IsProbabilityMeasure (gompertzMeasure α σ⁻¹) :=
    isProbabilityMeasure_gompertzMeasure hα (inv_pos.mpr hσ)
  let _ : IsProbabilityMeasure (gompertzMeasure α 1) :=
    isProbabilityMeasure_gompertzMeasure hα one_pos
  have hscale : gompertzMeasure α σ⁻¹ = (gompertzMeasure α 1).map (σ * ·) := by
    simpa [one_div] using (map_mul_gompertzMeasure hσ α 1).symm
  have h1p0 : 0 < 1 - p := by linarith
  have h1p1 : 1 - p < 1 := by linarith
  have hp_lt1 : p < 1 := by linarith
  have ha1 : 1 < 1 - α⁻¹ * Real.log (1 - p) := by
    have : Real.log (1 - p) < 0 := Real.log_neg h1p0 h1p1
    nlinarith [inv_pos.mpr hα]
  have ha2 : 1 < 1 - α⁻¹ * Real.log p := by
    have : Real.log p < 0 := Real.log_neg hp0 hp_lt1
    nlinarith [inv_pos.mpr hα]
  have hq_pos : 0 < (gompertzMeasure α 1).quantile (1 - p) := by
    rw [quantile_gompertzMeasure hα one_pos ⟨h1p0, h1p1⟩, sub_sub_cancel, div_one,
      show 1 - Real.log p / α = 1 - α⁻¹ * Real.log p by ring]
    exact Real.log_pos ha2
  have hr_pos : 0 < rightFence (gompertzMeasure α 1) p :=
    hq_pos.trans_le (quantile_le_rightFence _ hp0 hp1)
  have hrf : rightFence (gompertzMeasure α 1) p =
      Real.log (((1 - α⁻¹ * Real.log p) /
        (1 - α⁻¹ * Real.log (1 - p)) ^ (1 - p)) ^ (1 / p)) := by
    rw [rightFence_def, quantile_gompertzMeasure hα one_pos ⟨hp0, hp_lt1⟩,
      quantile_gompertzMeasure hα one_pos ⟨h1p0, h1p1⟩, sub_sub_cancel, div_one, div_one,
      show 1 - Real.log (1 - p) / α = 1 - α⁻¹ * Real.log (1 - p) by ring,
      show 1 - Real.log p / α = 1 - α⁻¹ * Real.log p by ring,
      Real.log_rpow (by positivity),
      Real.log_div (zero_lt_one.trans ha2).ne' (by positivity),
      Real.log_rpow (zero_lt_one.trans ha1)]
    ring
  rw [rightOutsideProb_map_add_const μ hp0 hp1, hscale,
    rightOutsideProb_map_const_mul_pos hσ hp0 hp1,
    rightOutsideProb_eq_one_sub_cdf, one_sub_cdf_gompertzMeasure hα one_pos hr_pos.le,
    one_mul, hrf, Real.exp_log (by positivity)]

end GompertzCase

/-! ### 2. $H_1$ $p$-Max-Stable Distribution -/

section H1Case

/-- The $H_1(\alpha)$ $p$-max-stable distribution (Eq. (27)), defined canonically as the
exponential pushforward `(frechetScaleMeasure α 1).map Real.exp`. -/
def h1Measure (α : ℝ) : Measure ℝ :=
  (frechetScaleMeasure α 1).map Real.exp

/-- Unfolding identity for `h1Measure`. -/
theorem h1Measure_def (α : ℝ) : h1Measure α = (frechetScaleMeasure α 1).map Real.exp := by rfl

/-- `h1Measure α` is a probability measure for `α > 0`. -/
theorem isProbabilityMeasure_h1Measure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (h1Measure α) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α 1) :=
    isProbabilityMeasure_frechetScaleMeasure hα one_pos
  rw [h1Measure_def]
  infer_instance

/-- Exact CDF of `h1Measure α` (Eq. (27)): `0` for `x ≤ 1`, and `exp (-(log x) ^ (-α))` for
`x > 1` (also `0` at `x = 1` by continuity). -/
theorem cdf_h1Measure_eq {α : ℝ} (hα : 0 < α) (x : ℝ) :
    cdf (h1Measure α) x = if x ≤ 1 then 0 else Real.exp (-(Real.log x) ^ (-α)) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α 1) :=
    isProbabilityMeasure_frechetScaleMeasure hα one_pos
  let _ : IsProbabilityMeasure (h1Measure α) := isProbabilityMeasure_h1Measure hα
  rw [cdf_eq_real, h1Measure_def, map_measureReal_apply Real.measurable_exp measurableSet_Iic]
  by_cases hx : x ≤ 1
  · have hsub : Real.exp ⁻¹' Iic x ⊆ Iic 0 := fun y hy ↦ by
      simp only [mem_preimage, mem_Iic] at hy ⊢
      exact Real.exp_le_one_iff.mp (hy.trans hx)
    rw [ite_eq_left hx, measureReal_def,
      measure_mono_null hsub (frechetScaleMeasure_Iic_zero α 1), ENNReal.toReal_zero]
  · have hx1 : 1 < x := not_le.mp hx
    have hpre : Real.exp ⁻¹' Iic x = Iic (Real.log x) := by
      ext y; simp [(Real.le_log_iff_exp_le (zero_lt_one.trans hx1)).symm]
    rw [ite_eq_right hx, hpre, ← cdf_eq_real,
      cdf_frechetScaleMeasure_of_pos hα one_pos (Real.log_pos hx1), div_one]

/-- Continuity of `cdf (h1Measure α)` (`α > 0`). -/
theorem continuous_cdf_h1Measure {α : ℝ} (hα : 0 < α) :
    Continuous (cdf (h1Measure α)) := by
  let _ : IsProbabilityMeasure (h1Measure α) := isProbabilityMeasure_h1Measure hα
  have : NullSingletonClass (h1Measure α) := by
    constructor; intro x
    rw [h1Measure_def, Measure.map_apply Real.measurable_exp (measurableSet_singleton x)]
    by_cases hx : 0 < x
    · have hpre : Real.exp ⁻¹' {x} = {Real.log x} := by
        ext y; simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h, Real.log_exp], fun h ↦ by rw [h, Real.exp_log hx]⟩
      rw [hpre]; exact measure_singleton _
    · have hpre : Real.exp ⁻¹' {x} = ∅ := by
        ext y; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro h; exact hx (h ▸ Real.exp_pos y)
      rw [hpre, measure_empty]
  exact Measure.continuous_cdf_of_noAtoms (h1Measure α)

/-- Closed-form quantile of `h1Measure α` (`α > 0`, `u ∈ (0, 1)`):
`(h1Measure α).quantile u = exp ((-log u) ^ (-1 / α))`. -/
theorem quantile_h1Measure {α u : ℝ} (hα : 0 < α) (hu : u ∈ Ioo 0 1) :
    (h1Measure α).quantile u = Real.exp ((-Real.log u) ^ (-1 / α)) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α 1) :=
    isProbabilityMeasure_frechetScaleMeasure hα one_pos
  rw [h1Measure_def, Measure.quantile_map_exp hu.1 hu.2,
    quantile_frechetScaleMeasure hα one_pos hu, one_mul]

/-- Section 3 ($H_1$ law), left: for `α > 0` and `p ∈ (0, 1/2]`,
`leftOutsideProb (h1Measure α) p` equals
`exp (-(log ((1/p) exp ((-log p)^{-1/α}) - ((1-p)/p) exp ((-log (1 - p))^{-1/α}))) ^ (-α))`
when `p < exp ((-log p)^{-1/α}) - (1 - p) * exp ((-log (1 - p))^{-1/α})`, and `0` otherwise. -/
theorem leftOutsideProb_h1Measure {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (h1Measure α) p =
      if p < Real.exp ((-Real.log p) ^ (-1 / α)) -
          (1 - p) * Real.exp ((-Real.log (1 - p)) ^ (-1 / α)) then
        Real.exp (-(Real.log ((1 / p) * Real.exp ((-Real.log p) ^ (-1 / α)) -
          ((1 - p) / p) * Real.exp ((-Real.log (1 - p)) ^ (-1 / α)))) ^ (-α))
      else 0 := by
  let _ : IsProbabilityMeasure (h1Measure α) := isProbabilityMeasure_h1Measure hα
  have hlf : leftFence (h1Measure α) p =
      (1 / p) * Real.exp ((-Real.log p) ^ (-1 / α)) -
        ((1 - p) / p) * Real.exp ((-Real.log (1 - p)) ^ (-1 / α)) := by
    rw [leftFence_def, quantile_h1Measure hα ⟨hp0, by linarith⟩,
      quantile_h1Measure hα ⟨by linarith, by linarith⟩]
  rw [leftOutsideProb_eq_cdf_of_continuous_cdf _ (continuous_cdf_h1Measure hα),
    cdf_h1Measure_eq hα, hlf]
  set E1 := Real.exp ((-Real.log p) ^ (-1 / α))
  set E2 := Real.exp ((-Real.log (1 - p)) ^ (-1 / α))
  have hiff : 1 < (1 / p) * E1 - ((1 - p) / p) * E2 ↔ p < E1 - (1 - p) * E2 := by
    rw [show (1 / p) * E1 - ((1 - p) / p) * E2 = (E1 - (1 - p) * E2) / p by
      field_simp [hp0.ne'], one_lt_div hp0]
  by_cases hcond : p < E1 - (1 - p) * E2
  · rw [ite_eq_right (not_le.mpr (hiff.mpr hcond)), ite_eq_left hcond]
  · rw [ite_eq_left (not_lt.mp (mt hiff.mp hcond)), ite_eq_right hcond]

/-- Section 3 ($H_1$ law, Eq. (28)), right: for `α > 0` and `p ∈ (0, 1/2]`,
`rightOutsideProb (h1Measure α) p =
  1 - exp (-(log ((1/p) exp ((-log (1 - p))^{-1/α}) - ((1-p)/p) exp ((-log p)^{-1/α}))) ^ (-α))`. -/
theorem rightOutsideProb_h1Measure {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (h1Measure α) p =
      1 - Real.exp (-(Real.log ((1 / p) * Real.exp ((-Real.log (1 - p)) ^ (-1 / α)) -
        ((1 - p) / p) * Real.exp ((-Real.log p) ^ (-1 / α)))) ^ (-α)) := by
  let _ : IsProbabilityMeasure (h1Measure α) := isProbabilityMeasure_h1Measure hα
  have hq_gt1 : 1 < (h1Measure α).quantile (1 - p) := by
    rw [quantile_h1Measure hα ⟨by linarith, by linarith⟩, Real.one_lt_exp_iff]
    exact Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) _
  have hr_gt1 : 1 < rightFence (h1Measure α) p :=
    hq_gt1.trans_le (quantile_le_rightFence _ hp0 hp1)
  have hrf : rightFence (h1Measure α) p =
      (1 / p) * Real.exp ((-Real.log (1 - p)) ^ (-1 / α)) -
        ((1 - p) / p) * Real.exp ((-Real.log p) ^ (-1 / α)) := by
    rw [rightFence_def, quantile_h1Measure hα ⟨hp0, by linarith⟩,
      quantile_h1Measure hα ⟨by linarith, by linarith⟩]
  rw [rightOutsideProb_eq_one_sub_cdf, cdf_h1Measure_eq hα, ite_eq_right (not_le.mpr hr_gt1), hrf]

end H1Case

/-! ### 3. $H_4$ $p$-Max-Stable (Log-Weibull) Distribution -/

section H4Case

/-- The $H_4(\alpha)$ $p$-max-stable (log-Weibull) distribution on `(-∞, -1)`, defined canonically
as `(weibullMeasure α 1).map (fun w ↦ -Real.exp w)`. -/
def h4Measure (α : ℝ) : Measure ℝ :=
  (weibullMeasure α 1).map (fun w ↦ -Real.exp w)

/-- Unfolding identity for `h4Measure`. -/
theorem h4Measure_def (α : ℝ) :
    h4Measure α = (weibullMeasure α 1).map (fun w ↦ -Real.exp w) := by rfl

/-- `h4Measure α` is a probability measure for `α > 0`. -/
theorem isProbabilityMeasure_h4Measure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (h4Measure α) := by
  let _ : IsProbabilityMeasure (weibullMeasure α 1) :=
    isProbabilityMeasure_weibullMeasure hα one_pos
  rw [h4Measure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable (fun w : ℝ ↦ -Real.exp w)).aemeasurable).mpr inferInstance

/-- Exact CDF of `h4Measure α`: `exp (-(log (-x)) ^ α)` for `x < -1`, and `1` for `x ≥ -1`. -/
theorem cdf_h4Measure_eq {α : ℝ} (hα : 0 < α) (x : ℝ) :
    cdf (h4Measure α) x = if x < -1 then Real.exp (-(Real.log (-x)) ^ α) else 1 := by
  let _ : IsProbabilityMeasure (weibullMeasure α 1) :=
    isProbabilityMeasure_weibullMeasure hα one_pos
  let _ : IsProbabilityMeasure (h4Measure α) := isProbabilityMeasure_h4Measure hα
  have : NullSingletonClass (weibullMeasure α 1) := by
    rw [weibullMeasure_def]; infer_instance
  rw [cdf_eq_real, h4Measure_def, map_measureReal_apply
    (by fun_prop : Measurable (fun w : ℝ ↦ -Real.exp w)) measurableSet_Iic]
  by_cases hx : x < -1
  · have hnx : 1 < -x := by linarith
    have hpre : (fun w : ℝ ↦ -Real.exp w) ⁻¹' Iic x = Ici (Real.log (-x)) := by
      ext w; simp only [mem_preimage, mem_Iic, mem_Ici]
      rw [neg_le, Real.log_le_iff_le_exp (zero_lt_one.trans hnx)]
    have hsing : weibullMeasure α 1 {Real.log (-x)} = 0 := measure_singleton _
    rw [ite_eq_left hx, hpre, ← measureReal_congr (Ioi_ae_eq_Ici' hsing),
      Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_weibullMeasure_eq hα one_pos,
      ite_eq_right (not_le.mpr (Real.log_pos hnx)), sub_sub_cancel, div_one]
  · have hnx : -x ≤ 1 := by linarith
    have hae : ((fun w : ℝ ↦ -Real.exp w) ⁻¹' Iic x) =ᵐ[weibullMeasure α 1] univ := by
      filter_upwards [ae_pos_weibullMeasure α 1] with w hw
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      have : 1 < Real.exp w := Real.one_lt_exp_iff.mpr hw
      linarith
    rw [ite_eq_right hx, measureReal_congr hae, probReal_univ]

/-- Continuity of `cdf (h4Measure α)` (`α > 0`). -/
theorem continuous_cdf_h4Measure {α : ℝ} (hα : 0 < α) :
    Continuous (cdf (h4Measure α)) := by
  let _ : IsProbabilityMeasure (h4Measure α) := isProbabilityMeasure_h4Measure hα
  have : NullSingletonClass (weibullMeasure α 1) := by
    rw [weibullMeasure_def]; infer_instance
  have : NullSingletonClass (h4Measure α) := by
    constructor; intro x
    rw [h4Measure_def,
      Measure.map_apply (by fun_prop : Measurable (fun w : ℝ ↦ -Real.exp w))
        (measurableSet_singleton x)]
    by_cases hx : x < 0
    · have hpre : (fun w : ℝ ↦ -Real.exp w) ⁻¹' {x} = {Real.log (-x)} := by
        ext w; simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ by rw [show -x = Real.exp w by linarith, Real.log_exp],
          fun h ↦ by rw [h, Real.exp_log (neg_pos.mpr hx), neg_neg]⟩
      rw [hpre]; exact measure_singleton _
    · have hpre : (fun w : ℝ ↦ -Real.exp w) ⁻¹' {x} = ∅ := by
        ext w; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro h; linarith [Real.exp_pos w, not_lt.mp hx]
      rw [hpre, measure_empty]
  exact Measure.continuous_cdf_of_noAtoms (h4Measure α)

/-- Closed-form quantile of `h4Measure α` (`α > 0`, `u ∈ (0, 1)`):
`(h4Measure α).quantile u = -exp ((-log u) ^ (1 / α))`. -/
theorem quantile_h4Measure {α u : ℝ} (hα : 0 < α) (hu : u ∈ Ioo 0 1) :
    (h4Measure α).quantile u = -Real.exp ((-Real.log u) ^ (1 / α)) := by
  let _ : IsProbabilityMeasure (weibullMeasure α 1) :=
    isProbabilityMeasure_weibullMeasure hα one_pos
  have hanti : AntitoneOn (fun w : ℝ ↦ -Real.exp w) (Ioi 0) :=
    fun a _ b _ hab ↦ neg_le_neg (Real.exp_le_exp.mpr hab)
  have huq : (weibullMeasure α 1).upperQuantile (1 - u) =
      (weibullMeasure α 1).quantile (1 - u) := by
    refine upperQuantile_eq_quantile_of_strictMonoOn_cdf ?_
      (sub_pos.mpr hu.2) (by linarith [hu.1])
    refine (strictMonoOn_cdf_weibullMeasure hα one_pos).mono fun x hx ↦ ?_
    by_contra hneg
    have h0 : cdf (weibullMeasure α 1) x = 0 := by
      rw [cdf_weibullMeasure_eq hα one_pos x, ite_eq_left (not_le.mp hneg).le]
    exact hx.1.ne' h0
  rw [h4Measure_def, Measure.quantile_map_of_antitoneOn ordConnected_Ioi
    (ae_pos_weibullMeasure α 1) hanti Real.continuous_exp.neg.continuousOn hu.1 hu.2,
    huq, quantile_weibullMeasure hα one_pos ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩,
    sub_sub_cancel, one_mul]

/-- Section 3 ($H_4$ law), left (unconditionally true for all `α > 0` and `p ∈ (0, 1/2]`, since
`L(X, p) ≤ F^←(p) < -1`):
`leftOutsideProb (h4Measure α) p =
  exp (-(log ((1/p) exp ((-log p)^{1/α}) - ((1-p)/p) exp ((-log (1-p))^{1/α}))) ^ α)`. -/
theorem leftOutsideProb_h4Measure {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (h4Measure α) p =
      Real.exp (-(Real.log ((1 / p) * Real.exp ((-Real.log p) ^ (1 / α)) -
        ((1 - p) / p) * Real.exp ((-Real.log (1 - p)) ^ (1 / α)))) ^ α) := by
  let _ : IsProbabilityMeasure (h4Measure α) := isProbabilityMeasure_h4Measure hα
  have hq_lt : (h4Measure α).quantile p < -1 := by
    rw [quantile_h4Measure hα ⟨hp0, by linarith⟩, neg_lt_neg_iff, Real.one_lt_exp_iff]
    exact Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg hp0 (by linarith))) _
  have hlf_lt : leftFence (h4Measure α) p < -1 :=
    (leftFence_le_quantile _ hp0 hp1).trans_lt hq_lt
  have hlf : leftFence (h4Measure α) p =
      -((1 / p) * Real.exp ((-Real.log p) ^ (1 / α)) -
        ((1 - p) / p) * Real.exp ((-Real.log (1 - p)) ^ (1 / α))) := by
    rw [leftFence_def, quantile_h4Measure hα ⟨hp0, by linarith⟩,
      quantile_h4Measure hα ⟨by linarith, by linarith⟩]
    ring
  rw [leftOutsideProb_eq_cdf_of_continuous_cdf _ (continuous_cdf_h4Measure hα),
    cdf_h4Measure_eq hα, ite_eq_left hlf_lt, hlf, neg_neg]

/-- Section 3 ($H_4$ law), quartile left specialization (extending the paper's `α ∈ (0, 2]` to all
`α > 0`):
`leftOutsideProb (h4Measure α) (1 / 4) =
  exp (-(log (4 * exp ((log 4) ^ (1 / α)) - 3 * exp ((log (4 / 3)) ^ (1 / α)))) ^ α)`. -/
theorem leftOutsideProb_h4Measure_quarter {α : ℝ} (hα : 0 < α) :
    leftOutsideProb (h4Measure α) (1 / 4) =
      Real.exp (-(Real.log (4 * Real.exp ((Real.log 4) ^ (1 / α)) -
        3 * Real.exp ((Real.log (4 / 3)) ^ (1 / α)))) ^ α) := by
  rw [leftOutsideProb_h4Measure hα (by norm_num) (by norm_num)]
  have hl1 : -Real.log (1 / 4 : ℝ) = Real.log 4 := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hl2 : -Real.log (1 - (1 / 4 : ℝ)) = Real.log (4 / 3) := by
    rw [show (1 - (1 / 4 : ℝ)) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [hl1, hl2]
  congr 3
  norm_num

/-- Section 3 ($H_4$ law), right (repaired with the guard
`p < exp ((-log (1 - p))^{1/α}) - (1 - p) * exp ((-log p)^{1/α})`, i.e. `R < -1`, since e.g. at
`α = 1, p = 1/4` the right fence is `+20/3 > -1` and `p_{R,1/4} = 0`; see `README.md`):
for `α > 0` and `p ∈ (0, 1/2]`, `rightOutsideProb (h4Measure α) p` equals
`1 - exp (-(log ((1/p) exp ((-log (1 - p))^{1/α}) - ((1 - p)/p) exp ((-log p)^{1/α}))) ^ α)`
when `p < exp ((-log (1 - p))^{1/α}) - (1 - p) * exp ((-log p)^{1/α})`, and `0` otherwise. -/
theorem rightOutsideProb_h4Measure {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (h4Measure α) p =
      if p < Real.exp ((-Real.log (1 - p)) ^ (1 / α)) -
          (1 - p) * Real.exp ((-Real.log p) ^ (1 / α)) then
        1 - Real.exp (-(Real.log ((1 / p) * Real.exp ((-Real.log (1 - p)) ^ (1 / α)) -
          ((1 - p) / p) * Real.exp ((-Real.log p) ^ (1 / α)))) ^ α)
      else 0 := by
  let _ : IsProbabilityMeasure (h4Measure α) := isProbabilityMeasure_h4Measure hα
  have hrf : rightFence (h4Measure α) p =
      -((1 / p) * Real.exp ((-Real.log (1 - p)) ^ (1 / α)) -
        ((1 - p) / p) * Real.exp ((-Real.log p) ^ (1 / α))) := by
    rw [rightFence_def, quantile_h4Measure hα ⟨hp0, by linarith⟩,
      quantile_h4Measure hα ⟨by linarith, by linarith⟩]
    ring
  rw [rightOutsideProb_eq_one_sub_cdf, cdf_h4Measure_eq hα, hrf]
  set E1 := Real.exp ((-Real.log (1 - p)) ^ (1 / α))
  set E2 := Real.exp ((-Real.log p) ^ (1 / α))
  have hiff : -((1 / p) * E1 - ((1 - p) / p) * E2) < -1 ↔ p < E1 - (1 - p) * E2 := by
    rw [neg_lt_neg_iff, show (1 / p) * E1 - ((1 - p) / p) * E2 = (E1 - (1 - p) * E2) / p by
      field_simp [hp0.ne'], one_lt_div hp0]
  by_cases hcond : p < E1 - (1 - p) * E2
  · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, neg_neg]
  · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond, sub_self]

end H4Case

/-! ### 4. Log-Pareto Distribution $\log\text{-Par}_\alpha$ -/

section LogParetoCase

/-- The Log-Pareto distribution $\log\text{-Par}_\alpha$ supported on `[e, ∞)`, defined canonically
as `(paretoMeasure 1 α).map Real.exp`. -/
def logParetoMeasure (α : ℝ) : Measure ℝ :=
  (paretoMeasure 1 α).map Real.exp

/-- Unfolding identity for `logParetoMeasure`. -/
theorem logParetoMeasure_def (α : ℝ) :
    logParetoMeasure α = (paretoMeasure 1 α).map Real.exp := by rfl

/-- `logParetoMeasure α` is a probability measure for `α > 0`. -/
theorem isProbabilityMeasure_logParetoMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (logParetoMeasure α) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) := isProbabilityMeasure_paretoMeasure one_pos hα
  rw [logParetoMeasure_def]
  infer_instance

/-- Exact CDF of `logParetoMeasure α`: `0` for `x < exp 1`, and `1 - (log x) ^ (-α)` for
`x ≥ exp 1`. -/
theorem cdf_logParetoMeasure_eq {α : ℝ} (hα : 0 < α) (x : ℝ) :
    cdf (logParetoMeasure α) x =
      if x < Real.exp 1 then 0 else 1 - (Real.log x) ^ (-α) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) := isProbabilityMeasure_paretoMeasure one_pos hα
  let _ : IsProbabilityMeasure (logParetoMeasure α) := isProbabilityMeasure_logParetoMeasure hα
  rw [cdf_eq_real, logParetoMeasure_def,
    map_measureReal_apply Real.measurable_exp measurableSet_Iic]
  by_cases hx : x < Real.exp 1
  · rcases le_or_gt x 0 with hx0 | hx_pos
    · have hpre : Real.exp ⁻¹' Iic x = ∅ := by
        ext y; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        intro hy; linarith [Real.exp_pos y]
      rw [ite_eq_left hx, hpre, measureReal_empty]
    · have hpre : Real.exp ⁻¹' Iic x = Iic (Real.log x) := by
        ext y; simp [Real.le_log_iff_exp_le hx_pos]
      have hlt1 : Real.log x < 1 := (Real.log_lt_iff_lt_exp hx_pos).mpr hx
      rw [ite_eq_left hx, hpre, ← cdf_eq_real, cdf_paretoMeasure_eq one_pos hα, ite_eq_left hlt1]
  · have hge : Real.exp 1 ≤ x := not_lt.mp hx
    have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hge
    have hpre : Real.exp ⁻¹' Iic x = Iic (Real.log x) := by
      ext y; simp [Real.le_log_iff_exp_le hx_pos]
    have hge1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hge
    rw [ite_eq_right hx, hpre, ← cdf_eq_real, cdf_paretoMeasure_eq one_pos hα,
      ite_eq_right (not_lt.mpr hge1), one_div, Real.inv_rpow (zero_le_one.trans hge1),
      Real.rpow_neg (zero_le_one.trans hge1)]

/-- Continuity of `cdf (logParetoMeasure α)` (`α > 0`). -/
theorem continuous_cdf_logParetoMeasure {α : ℝ} (hα : 0 < α) :
    Continuous (cdf (logParetoMeasure α)) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) := isProbabilityMeasure_paretoMeasure one_pos hα
  let _ : IsProbabilityMeasure (logParetoMeasure α) := isProbabilityMeasure_logParetoMeasure hα
  have : NullSingletonClass (paretoMeasure 1 α) := by
    constructor; intro x
    have hs : 0 < 1 / α := one_div_pos.mpr hα
    rw [paretoMeasure_eq_map_add_generalizedParetoMeasure one_pos hα,
      Measure.map_apply (measurable_add_const 1) (measurableSet_singleton x)]
    have hpre : (fun t : ℝ ↦ t + 1) ⁻¹' {x} = {x - 1} := by
      ext t; simp [sub_eq_add_neg]
    rw [hpre]
    exact measure_singleton _
  have : NullSingletonClass (logParetoMeasure α) := by
    constructor; intro x
    rw [logParetoMeasure_def, Measure.map_apply Real.measurable_exp (measurableSet_singleton x)]
    by_cases hx : 0 < x
    · have hpre : Real.exp ⁻¹' {x} = {Real.log x} := by
        ext y; simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h, Real.log_exp], fun h ↦ by rw [h, Real.exp_log hx]⟩
      rw [hpre]; exact measure_singleton _
    · have hpre : Real.exp ⁻¹' {x} = ∅ := by
        ext y; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro h; exact hx (h ▸ Real.exp_pos y)
      rw [hpre, measure_empty]
  exact Measure.continuous_cdf_of_noAtoms (logParetoMeasure α)

/-- Closed-form quantile of `logParetoMeasure α` (`α > 0`, `u ∈ (0, 1)`):
`(logParetoMeasure α).quantile u = exp ((1 - u) ^ (-1 / α))`. -/
theorem quantile_logParetoMeasure {α u : ℝ} (hα : 0 < α) (hu : u ∈ Ioo 0 1) :
    (logParetoMeasure α).quantile u = Real.exp ((1 - u) ^ (-1 / α)) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) := isProbabilityMeasure_paretoMeasure one_pos hα
  rw [logParetoMeasure_def, Measure.quantile_map_exp hu.1 hu.2,
    quantile_paretoMeasure one_pos hα hu, one_mul, neg_div,
    Real.rpow_neg (sub_pos.mpr hu.2).le, ← Real.inv_rpow (sub_pos.mpr hu.2).le, one_div]

/-- Section 3 ($\log\text{-Par}_\alpha$), left: for `α > 0` and `p ∈ (0, 1/2]`,
`leftOutsideProb (logParetoMeasure α) p` equals
`1 - (log ((1 / p) * exp ((1 - p) ^ (-1 / α)) - ((1 - p) / p) * exp (p ^ (-1 / α)))) ^ (-α)`
when `exp 1 < (1 / p) * exp ((1 - p) ^ (-1 / α)) - ((1 - p) / p) * exp (p ^ (-1 / α))`, and `0`
otherwise. -/
theorem leftOutsideProb_logParetoMeasure {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (logParetoMeasure α) p =
      if Real.exp 1 < (1 / p) * Real.exp ((1 - p) ^ (-1 / α)) -
          ((1 - p) / p) * Real.exp (p ^ (-1 / α)) then
        1 - (Real.log ((1 / p) * Real.exp ((1 - p) ^ (-1 / α)) -
          ((1 - p) / p) * Real.exp (p ^ (-1 / α)))) ^ (-α)
      else 0 := by
  let _ : IsProbabilityMeasure (logParetoMeasure α) := isProbabilityMeasure_logParetoMeasure hα
  have hlf : leftFence (logParetoMeasure α) p =
      (1 / p) * Real.exp ((1 - p) ^ (-1 / α)) - ((1 - p) / p) * Real.exp (p ^ (-1 / α)) := by
    rw [leftFence_def, quantile_logParetoMeasure hα ⟨hp0, by linarith⟩,
      quantile_logParetoMeasure hα ⟨by linarith, by linarith⟩, sub_sub_cancel]
  rw [leftOutsideProb_eq_cdf_of_continuous_cdf _ (continuous_cdf_logParetoMeasure hα),
    cdf_logParetoMeasure_eq hα, hlf]
  by_cases hcond : Real.exp 1 <
      (1 / p) * Real.exp ((1 - p) ^ (-1 / α)) - ((1 - p) / p) * Real.exp (p ^ (-1 / α))
  · rw [ite_eq_right (not_lt.mpr hcond.le), ite_eq_left hcond]
  · rw [ite_eq_right hcond]
    rcases (not_lt.mp hcond).lt_or_eq with hlt | heq
    · rw [ite_eq_left hlt]
    · rw [heq, ite_eq_right (lt_irrefl _), Real.log_exp, Real.one_rpow, sub_self]

/-- Section 3 ($\log\text{-Par}_\alpha$), right: for `α > 0` and `p ∈ (0, 1/2]`,
`rightOutsideProb (logParetoMeasure α) p =
  (log ((1 / p) * exp (p ^ (-1 / α)) - ((1 - p) / p) * exp ((1 - p) ^ (-1 / α)))) ^ (-α)`. -/
theorem rightOutsideProb_logParetoMeasure {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (logParetoMeasure α) p =
      (Real.log ((1 / p) * Real.exp (p ^ (-1 / α)) -
        ((1 - p) / p) * Real.exp ((1 - p) ^ (-1 / α)))) ^ (-α) := by
  let _ : IsProbabilityMeasure (logParetoMeasure α) := isProbabilityMeasure_logParetoMeasure hα
  have hq_ge : Real.exp 1 ≤ (logParetoMeasure α).quantile (1 - p) := by
    rw [quantile_logParetoMeasure hα ⟨by linarith, by linarith⟩, sub_sub_cancel, Real.exp_le_exp]
    exact (Real.one_lt_rpow_iff_of_pos hp0).mpr
      (Or.inr ⟨by linarith, div_neg_of_neg_of_pos (by norm_num) hα⟩) |>.le
  have hr_ge : Real.exp 1 ≤ rightFence (logParetoMeasure α) p :=
    hq_ge.trans (quantile_le_rightFence _ hp0 hp1)
  have hrf : rightFence (logParetoMeasure α) p =
      (1 / p) * Real.exp (p ^ (-1 / α)) - ((1 - p) / p) * Real.exp ((1 - p) ^ (-1 / α)) := by
    rw [rightFence_def, quantile_logParetoMeasure hα ⟨hp0, by linarith⟩,
      quantile_logParetoMeasure hα ⟨by linarith, by linarith⟩, sub_sub_cancel]
  rw [rightOutsideProb_eq_one_sub_cdf, cdf_logParetoMeasure_eq hα,
    ite_eq_right (not_lt.mpr hr_ge), sub_sub_cancel, hrf]

end LogParetoCase

/-! ### 5. Normal Distribution -/

section NormalCase

/-- Section 3 (Normal distribution): for any `μ ∈ ℝ`, nonzero variance `v : ℝ≥0` (`v ≠ 0`), and
`p ∈ (0, 1/2]`, `leftOutsideProb (gaussianReal μ v) p` and `rightOutsideProb (gaussianReal μ v) p`
are equal, independent of `(μ, v)`, and given by
`(1 - erf (rightFence (gaussianReal 0 1) p / √2)) / 2`. -/
theorem outsideProb_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (gaussianReal μ v) p = rightOutsideProb (gaussianReal μ v) p ∧
      rightOutsideProb (gaussianReal μ v) p = rightOutsideProb (gaussianReal 0 1) p ∧
      rightOutsideProb (gaussianReal 0 1) p =
        (1 - Real.erf (rightFence (gaussianReal 0 1) p / √2)) / 2 := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv_pos
  have haff : gaussianReal μ v =
      ((gaussianReal 0 1).map (√(v : ℝ) * ·)).map (· + μ) := by
    have h := gaussianReal_map_const_add_const_mul 0 1 μ (√(v : ℝ))
    have hv_eq : NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) * 1 = v := by
      apply NNReal.coe_injective
      simp [Real.sq_sqrt hv_pos.le]
    rw [mul_zero, add_zero, hv_eq] at h
    rw [← h, Measure.map_map (measurable_add_const μ) (measurable_const_mul _)]
    congr 1; ext x; simp [add_comm]
  have hsym : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    have h := gaussianReal_map_const_add_const_mul 0 1 0 (-1)
    have hneg : (Neg.neg : ℝ → ℝ) = fun x ↦ 0 + (-1 : ℝ) * x := funext fun x ↦ by ring
    have hv1 : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) = 1 := by
      apply NNReal.coe_injective; norm_num
    rw [mul_zero, add_zero, hv1] at h
    rw [hneg, h]
  have huq : ∀ u ∈ Ioo (0 : ℝ) 1,
      (gaussianReal 0 1).upperQuantile u = (gaussianReal 0 1).quantile u := fun u hu ↦
    upperQuantile_eq_quantile_of_strictMonoOn_cdf
      ((strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _) hu.1 hu.2
  have hLR0 : leftOutsideProb (gaussianReal 0 1) p = rightOutsideProb (gaussianReal 0 1) p := by
    rw [← leftOutsideProb_map_neg hp0 hp1 (huq p ⟨hp0, by linarith⟩)
      (huq (1 - p) ⟨by linarith, by linarith⟩), hsym]
  have hL : leftOutsideProb (gaussianReal μ v) p = leftOutsideProb (gaussianReal 0 1) p := by
    rw [haff, leftOutsideProb_map_add_const μ hp0 hp1,
      leftOutsideProb_map_const_mul_pos hσ hp0 hp1]
  have hR : rightOutsideProb (gaussianReal μ v) p = rightOutsideProb (gaussianReal 0 1) p := by
    rw [haff, rightOutsideProb_map_add_const μ hp0 hp1,
      rightOutsideProb_map_const_mul_pos hσ hp0 hp1]
  have herf : rightOutsideProb (gaussianReal 0 1) p =
      (1 - Real.erf (rightFence (gaussianReal 0 1) p / √2)) / 2 := by
    rw [rightOutsideProb_eq_one_sub_cdf, cdf_gaussianReal_zero_one]
    ring
  exact ⟨by rw [hL, hR, hLR0], hR, herf⟩

end NormalCase

/-! ### 6. Student-$t$ Distribution (including exact $t(1)$ and $t(2)$ Table 1 formulas) -/

section StudentTCase

/-- Section 3 ($t$-distribution): for `ν > 0` and `p ∈ (0, 1/2]`,
`leftOutsideProb (studentTMeasure ν) p = rightOutsideProb (studentTMeasure ν) p`, and for
`p ∈ (0, 1/2)` both equal
`regularizedIncompleteBeta (ν / 2) (1 / 2) (ν / (ν + rightFence (studentTMeasure ν) p ^ 2)) / 2`,
where `rightFence (studentTMeasure ν) p =
  ((2 - p) / p) * √(ν * (1 / inverseRegularizedIncompleteBeta (ν / 2) (1 / 2) (2 * p) - 1))`. -/
theorem outsideProb_studentTMeasure {ν p : ℝ} (hν : 0 < ν) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (studentTMeasure ν) p = rightOutsideProb (studentTMeasure ν) p ∧
      rightOutsideProb (studentTMeasure ν) p =
        regularizedIncompleteBeta (ν / 2) (1 / 2)
          (ν / (ν + rightFence (studentTMeasure ν) p ^ 2)) / 2 := by
  let _ : IsProbabilityMeasure (studentTMeasure ν) := isProbabilityMeasure_studentTMeasure hν
  have huq : ∀ u ∈ Ioo (0 : ℝ) 1,
      (studentTMeasure ν).upperQuantile u = (studentTMeasure ν).quantile u := fun u hu ↦
    upperQuantile_eq_quantile_of_strictMonoOn_cdf
      ((strictMono_cdf_studentTMeasure hν).strictMonoOn _) hu.1 hu.2
  have hLR : leftOutsideProb (studentTMeasure ν) p = rightOutsideProb (studentTMeasure ν) p := by
    have hneg : (Neg.neg : ℝ → ℝ) = fun w ↦ -w := rfl
    rw [← leftOutsideProb_map_neg hp0 hp1 (huq p ⟨hp0, by linarith⟩)
      (huq (1 - p) ⟨by linarith, by linarith⟩), hneg, studentTMeasure_map_neg]
  have hr_nn : 0 ≤ rightFence (studentTMeasure ν) p := by
    have hq_nn : 0 ≤ (studentTMeasure ν).quantile (1 - p) := by
      rcases hp1.eq_or_lt with rfl | hlt
      · rw [show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, quantile_studentTMeasure_half]
      · exact (quantile_studentTMeasure_pos hν ⟨by linarith, by linarith⟩).le
    exact hq_nn.trans (quantile_le_rightFence _ hp0 hp1)
  have hR : rightOutsideProb (studentTMeasure ν) p =
      regularizedIncompleteBeta (ν / 2) (1 / 2)
        (ν / (ν + rightFence (studentTMeasure ν) p ^ 2)) / 2 := by
    rw [rightOutsideProb_eq_one_sub_cdf, cdf_studentTMeasure_eq hν,
      ite_eq_right (not_lt.mpr hr_nn), sub_sub_cancel]
  exact ⟨hLR, hR⟩

/-- Exact closed-form evaluation of `p_{L,1/4} = p_{R,1/4}` for $t(1) = \mathrm{Cauchy}(0, 1)$
(Table 1, $n = 1$):
`rightOutsideProb (studentTMeasure 1) (1 / 4) = 1 / 2 - arctan 7 / π` ($\approx 0.04517$). -/
theorem outsideProb_studentTMeasure_one_quarter :
    leftOutsideProb (studentTMeasure 1) (1 / 4) = 1 / 2 - Real.arctan 7 / Real.pi ∧
      rightOutsideProb (studentTMeasure 1) (1 / 4) = 1 / 2 - Real.arctan 7 / Real.pi := by
  have hsym := (outsideProb_studentTMeasure one_pos (p := 1 / 4) (by norm_num) (by norm_num)).1
  have hval : rightOutsideProb (studentTMeasure 1) (1 / 4) = 1 / 2 - Real.arctan 7 / Real.pi := by
    rw [studentTMeasure_one]
    have hrf : rightFence (cauchyMeasure 0 1) (1 / 4) = 7 := by
      rw [rightFence_def, quantile_cauchyMeasure 0 1 ⟨by norm_num, by norm_num⟩,
        quantile_cauchyMeasure 0 1 ⟨by norm_num, by norm_num⟩]
      have ht1 : Real.tan (Real.pi * (1 - 1 / 4 - 1 / 2)) = 1 := by
        rw [show Real.pi * (1 - 1 / 4 - 1 / 2) = Real.pi / 4 by ring, Real.tan_pi_div_four]
      have ht2 : Real.tan (Real.pi * (1 / 4 - 1 / 2)) = -1 := by
        rw [show Real.pi * (1 / 4 - 1 / 2) = -(Real.pi / 4) by ring, Real.tan_neg,
          Real.tan_pi_div_four]
      rw [ht1, ht2]
      norm_num
    rw [rightOutsideProb_eq_one_sub_cdf, hrf, cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
    simp only [sub_zero, NNReal.coe_one, div_one]
    ring
  exact ⟨hsym.trans hval, hval⟩

/-- Exact algebraic evaluation of `p_{L,1/4} = p_{R,1/4}` for $t(2)$ (Table 1, $n = 2$):
`rightOutsideProb (studentTMeasure 2) (1 / 4) = 1 / 2 - 7 / (4 * √13)` ($\approx 0.01464$). -/
theorem outsideProb_studentTMeasure_two_quarter :
    leftOutsideProb (studentTMeasure 2) (1 / 4) = 1 / 2 - 7 / (4 * √13) ∧
      rightOutsideProb (studentTMeasure 2) (1 / 4) = 1 / 2 - 7 / (4 * √13) := by
  have hsym := outsideProb_studentTMeasure two_pos (p := 1 / 4) (by norm_num) (by norm_num)
  have hinv : inverseRegularizedIncompleteBeta 1 (1 / 2) (1 / 2) = 3 / 4 := by
    have hreg : regularizedIncompleteBeta 1 (1 / 2) (3 / 4) = 1 / 2 := by
      rw [regularizedIncompleteBeta_one_left one_half_pos (by norm_num) (by norm_num),
        show (1 - (3 / 4 : ℝ)) = 1 / 4 by norm_num, ← Real.sqrt_eq_rpow,
        show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    conv_lhs => rhs; rw [← hreg]
    exact inverseRegularizedIncompleteBeta_regularizedIncompleteBeta one_pos one_half_pos
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  have hrf : rightFence (studentTMeasure 2) (1 / 4) = 7 * √(2 / 3) := by
    rw [rightFence_def, quantile_studentTMeasure two_pos ⟨by norm_num, by norm_num⟩,
      quantile_studentTMeasure two_pos ⟨by norm_num, by norm_num⟩,
      ite_eq_left (by norm_num : (1 / 4 : ℝ) < 1 / 2),
      ite_eq_right (by norm_num : ¬ (1 - (1 / 4 : ℝ) < 1 / 2)),
      ite_eq_right (by norm_num : ¬ (1 - (1 / 4 : ℝ) = 1 / 2))]
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
      show (2 : ℝ) * (1 - (1 - 1 / 4)) = 1 / 2 by norm_num, hinv,
      show 2 * (1 / (3 / 4 : ℝ) - 1) = 2 / 3 by norm_num]
    ring
  have hval : rightOutsideProb (studentTMeasure 2) (1 / 4) = 1 / 2 - 7 / (4 * √13) := by
    rw [hsym.2, show (2 : ℝ) / 2 = 1 by norm_num, hrf]
    have hsq : (7 * √(2 / 3 : ℝ)) ^ 2 = 98 / 3 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hz : (2 : ℝ) / (2 + 98 / 3) = 3 / 52 := by norm_num
    rw [hsq, hz, regularizedIncompleteBeta_one_left one_half_pos (by norm_num) (by norm_num),
      show (1 - (3 / 52 : ℝ)) = 49 / 52 by norm_num, ← Real.sqrt_eq_rpow]
    have hrt : √(49 / 52 : ℝ) = 7 / (2 * √13) := by
      rw [Real.sqrt_div (by norm_num),
        show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        show (52 : ℝ) = 2 ^ 2 * 13 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hrt]
    ring
  exact ⟨hsym.1.trans hval, hval⟩

end StudentTCase

/-! ### 7. Gamma Distribution -/

section GammaCase

/-- Section 3 (Gamma distribution): for `α, β > 0` and `p ∈ (0, 1/2]`, `leftOutsideProb` and
`rightOutsideProb` of `gammaMeasure α β` are independent of the rate `β > 0` and given via the
regularized lower incomplete Gamma function `TauCeti.regularizedGamma` and its inverse
`TauCeti.inverseRegularizedGamma`:
* `leftOutsideProb (gammaMeasure α β) p =
    regularizedGamma α ((1 / p) * inverseRegularizedGamma α p -
      ((1 - p) / p) * inverseRegularizedGamma α (1 - p))`,
* `rightOutsideProb (gammaMeasure α β) p =
    1 - regularizedGamma α ((1 / p) * inverseRegularizedGamma α (1 - p) -
      ((1 - p) / p) * inverseRegularizedGamma α p)`. -/
theorem outsideProb_gammaMeasure {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (gammaMeasure α β) p =
        regularizedGamma α ((1 / p) * inverseRegularizedGamma α p -
          ((1 - p) / p) * inverseRegularizedGamma α (1 - p)) ∧
      rightOutsideProb (gammaMeasure α β) p =
        1 - regularizedGamma α ((1 / p) * inverseRegularizedGamma α (1 - p) -
          ((1 - p) / p) * inverseRegularizedGamma α p) := by
  let _ : IsProbabilityMeasure (gammaMeasure α 1) := isProbabilityMeasure_gammaMeasure hα one_pos
  have hscale : gammaMeasure α β = (gammaMeasure α 1).map (β⁻¹ * ·) := by
    rw [gammaMeasure_map_const_mul (inv_pos.mpr hβ), div_inv_eq_mul, one_mul]
  have hcont : Continuous (cdf (gammaMeasure α 1)) := continuous_cdf_gammaMeasure hα one_pos
  have hlf : leftFence (gammaMeasure α 1) p =
      (1 / p) * inverseRegularizedGamma α p -
        ((1 - p) / p) * inverseRegularizedGamma α (1 - p) := by
    rw [leftFence_def, quantile_gammaMeasure hα one_pos, quantile_gammaMeasure hα one_pos,
      div_one, div_one]
  have hrf : rightFence (gammaMeasure α 1) p =
      (1 / p) * inverseRegularizedGamma α (1 - p) -
        ((1 - p) / p) * inverseRegularizedGamma α p := by
    rw [rightFence_def, quantile_gammaMeasure hα one_pos, quantile_gammaMeasure hα one_pos,
      div_one, div_one]
  refine ⟨?_, ?_⟩
  · rw [hscale, leftOutsideProb_map_const_mul_pos (inv_pos.mpr hβ) hp0 hp1,
      leftOutsideProb_eq_cdf_of_continuous_cdf _ hcont, cdf_gammaMeasure_eq hα one_pos,
      one_mul, hlf]
  · rw [hscale, rightOutsideProb_map_const_mul_pos (inv_pos.mpr hβ) hp0 hp1,
      rightOutsideProb_eq_one_sub_cdf, cdf_gammaMeasure_eq hα one_pos, one_mul, hrf]

end GammaCase

/-! ### 8. Hill-Horror Distribution -/

section HillHorrorCase

/-- The Hill-horror distribution (Eq. (29), Embrechts–Klüppelberg–Mikosch 1997)
with tail parameter `α > 0`, defined canonically as the pushforward of `expMeasure 1` under the
strictly increasing map `e ↦ e * exp (e / α)` (so its quantile function is
`u ↦ (-log (1 - u)) / (1 - u) ^ (1 / α)`). -/
def hillHorrorMeasure (α : ℝ) : Measure ℝ :=
  if 0 < α then (expMeasure 1).map (fun e ↦ e * Real.exp (e / α)) else 0

/-- Unfolding identity for `hillHorrorMeasure` at `α > 0`. -/
theorem hillHorrorMeasure_of_pos {α : ℝ} (hα : 0 < α) :
    hillHorrorMeasure α = (expMeasure 1).map (fun e ↦ e * Real.exp (e / α)) :=
  ite_eq_left hα

/-- `hillHorrorMeasure α` is a probability measure for `α > 0`. -/
theorem isProbabilityMeasure_hillHorrorMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (hillHorrorMeasure α) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [hillHorrorMeasure_of_pos hα]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `hillHorrorMeasure α` is concentrated on `(0, ∞)` (`α > 0`). -/
theorem ae_pos_hillHorrorMeasure {α : ℝ} (hα : 0 < α) :
    ∀ᵐ x ∂hillHorrorMeasure α, 0 < x := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [hillHorrorMeasure_of_pos hα]
  refine (ae_map_iff (by fun_prop) measurableSet_Ioi).mpr ?_
  filter_upwards [ae_pos_expMeasure 1] with e he
  exact mul_pos he (Real.exp_pos _)

/-- Exact quantile function Eq. (29) of `hillHorrorMeasure α` (`α > 0`,
`u ∈ (0, 1)`):
`(hillHorrorMeasure α).quantile u = (-log (1 - u)) / (1 - u) ^ (1 / α)`. -/
theorem quantile_hillHorrorMeasure {α u : ℝ} (hα : 0 < α) (hu : u ∈ Ioo 0 1) :
    (hillHorrorMeasure α).quantile u = (-Real.log (1 - u)) / (1 - u) ^ (1 / α) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmono : MonotoneOn (fun e : ℝ ↦ e * Real.exp (e / α)) (Ioi 0) := fun a ha b _ hab ↦
    mul_le_mul hab (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hab hα.le))
      (Real.exp_pos _).le (le_trans ha.le hab)
  have hcont : ContinuousOn (fun e : ℝ ↦ e * Real.exp (e / α)) (Ioi 0) := by fun_prop
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  rw [hillHorrorMeasure_of_pos hα,
    Measure.quantile_map_of_monotoneOn ordConnected_Ioi (ae_pos_expMeasure 1) hmono hcont hu.1 hu.2,
    quantile_expMeasure one_pos hu, div_one,
    show -Real.log (1 - u) / α = -(Real.log (1 - u) * (1 / α)) by ring,
    Real.exp_neg, ← Real.rpow_def_of_pos h1u, ← div_eq_mul_inv, one_div]

/-- Section 3 (Hill-horror): for every `α > 0`,
`leftOutsideProb (hillHorrorMeasure α) (1 / 4) = 0`. -/
theorem leftOutsideProb_hillHorrorMeasure_quarter {α : ℝ} (hα : 0 < α) :
    leftOutsideProb (hillHorrorMeasure α) (1 / 4) = 0 := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) := isProbabilityMeasure_hillHorrorMeasure hα
  have hlf : leftFence (hillHorrorMeasure α) (1 / 4) ≤ 0 := by
    rw [leftFence_def, quantile_hillHorrorMeasure hα ⟨by norm_num, by norm_num⟩,
      quantile_hillHorrorMeasure hα ⟨by norm_num, by norm_num⟩]
    have hl1 : -Real.log (1 - (1 / 4 : ℝ)) = Real.log (4 / 3) := by
      rw [show (1 - (1 / 4 : ℝ)) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    have hl2 : -Real.log (1 - (1 - (1 / 4 : ℝ))) = Real.log 4 := by
      rw [show (1 - (1 - (1 / 4 : ℝ))) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    have hp1 : ((1 - (1 / 4 : ℝ)) ^ (1 / α))⁻¹ = (4 / 3 : ℝ) ^ (1 / α) := by
      rw [← Real.inv_rpow (by norm_num)]
      congr 1; norm_num
    have hp2 : ((1 - (1 - (1 / 4 : ℝ))) ^ (1 / α))⁻¹ = (4 : ℝ) ^ (1 / α) := by
      rw [← Real.inv_rpow (by norm_num)]
      congr 1; norm_num
    rw [div_eq_mul_inv (-Real.log _), div_eq_mul_inv (-Real.log _), hl1, hl2, hp1, hp2]
    have hpow_le : (4 / 3 : ℝ) ^ (1 / α) ≤ (4 : ℝ) ^ (1 / α) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (one_div_pos.mpr hα).le
    have hlog_le : 4 * Real.log (4 / 3) ≤ 3 * Real.log 4 := by
      have hl43 : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
      have hl4 : (1 : ℝ) ≤ Real.log 4 :=
        (Real.le_log_iff_exp_le (by norm_num)).mpr (le_trans Real.exp_one_lt_d9.le (by norm_num))
      linarith
    have hmul : (4 * Real.log (4 / 3)) * (4 / 3 : ℝ) ^ (1 / α) ≤
        (3 * Real.log 4) * (4 : ℝ) ^ (1 / α) :=
      mul_le_mul hlog_le hpow_le (by positivity)
        (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
    linarith
  rw [leftOutsideProb_def, measureReal_def]
  have hsub : Iio (leftFence (hillHorrorMeasure α) (1 / 4)) ⊆ {x : ℝ | ¬ 0 < x} :=
    fun x hx ↦ not_lt.mpr ((mem_Iio.mp hx).le.trans hlf)
  rw [measure_mono_null hsub (ae_iff.mp (ae_pos_hillHorrorMeasure hα)), ENNReal.toReal_zero]

end HillHorrorCase

end Papers.arxiv_1902_03810
