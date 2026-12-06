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

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_1902_03810.Invariance
public import TauCeti.Probability.Distributions.GeneralizedPareto.Basic

import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Product
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.Dirichlet.StickBreaking.Finite
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.Quantile
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.Quantile

/-!
# Explicit $p$-Outside Probabilities: Exponential, Generalized Pareto, and Pareto Laws
# (Section 3, Part 1)

This module computes the exact closed-form left and right $p$-outside probabilities and empirical
moments for the first group of distributions in Section 3 of Pavlina Jordanova,
*Tails and probabilities for $p$-outside values* (`arXiv:1902.03810`):

1. **Exponential distribution (`expMeasure r`, $r > 0$)**:
   $p_{L,p}$, $p_{R,p}$, quartile values $p_{R,0.25} = 1/108$ and $p_{L,0.25} = 0$, the exact
   empirical right fence expectation $\mathbb{E}[R_{4i-1}] \to \log(108)$ and exact trigamma
   variance identity
   $\mathrm{Var}(R_{4i-1}) = 16\psi^{(1)}(i) - \psi^{(1)}(4i) - 15\psi^{(1)}(3i) \to 0$
   using `Real.polygamma`, `Dirichlet.Spacing`, `Dirichlet.Aggregation`, and `Beta.Product`.
2. **Generalized Pareto distribution (`generalizedParetoMeasure s ξ`, Eq. (19))**:
   $\xi > 0$ (including Pareto specialization $p_{R,0.25} = 3 / (4(4\cdot 3^{1/\alpha}-3)^\alpha)$),
   and $\xi < 0$ with repaired left/right boundary thresholds (see `README.md`,
   `## Formalization Notes`).
3. **Pareto distribution (`paretoMeasure δ α`, $\delta, \alpha > 0$)**:
   affine shift identification `(generalizedParetoMeasure (δ / α) α⁻¹).map (· + δ)` and exact
   left/right $p$-outside probabilities including Eq. (20).

Fréchet, Negative Weibull, Gumbel, Logistic, Log-logistic, Burr, Reverse Burr, Gompertz, $H_1$,
$H_4$, $\log\text{-Par}_\alpha$, Normal, Student-$t$, Gamma, and Hill-horror laws live in
`ParticularLaws2.lean` and `ParticularLaws3.lean`.
-/

public section

namespace Papers.arxiv_1902_03810

open MeasureTheory ProbabilityTheory Real Set Filter Topology TauCeti.Probability
open scoped ENNReal

section ExponentialCase

/-- For `expMeasure r` (`r > 0`) and `p ∈ (0, 1/2]`, the theoretical left fence is
`log (p ^ ((1 - p) / p) / (1 - p) ^ (1 / p)) / r`. -/
theorem leftFence_expMeasure {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftFence (expMeasure r) p =
      Real.log (p ^ ((1 - p) / p) / (1 - p) ^ (1 / p)) / r := by
  have hp_lt1 : p < 1 := by linarith
  have h1p0 : 0 < 1 - p := by linarith
  have h1p_lt1 : 1 - p < 1 := by linarith
  rw [leftFence_def, quantile_expMeasure hr ⟨hp0, hp_lt1⟩,
    quantile_expMeasure hr ⟨h1p0, h1p_lt1⟩, sub_sub_cancel,
    Real.log_div (Real.rpow_pos_of_pos hp0 _).ne' (Real.rpow_pos_of_pos h1p0 _).ne',
    Real.log_rpow hp0, Real.log_rpow h1p0]
  ring

/-- For `expMeasure r` (`r > 0`) and `p ∈ (0, 1/2]`, the theoretical right fence is
`log (((1 - p) / p) ^ (1 / p) / (1 - p)) / r`. -/
theorem rightFence_expMeasure {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightFence (expMeasure r) p =
      Real.log (((1 - p) / p) ^ (1 / p) / (1 - p)) / r := by
  have hp_lt1 : p < 1 := by linarith
  have h1p0 : 0 < 1 - p := by linarith
  have h1p_lt1 : 1 - p < 1 := by linarith
  rw [rightFence_def, quantile_expMeasure hr ⟨hp0, hp_lt1⟩,
    quantile_expMeasure hr ⟨h1p0, h1p_lt1⟩, sub_sub_cancel,
    Real.log_div (Real.rpow_pos_of_pos (div_pos h1p0 hp0) _).ne' h1p0.ne',
    Real.log_rpow (div_pos h1p0 hp0), Real.log_div h1p0.ne' hp0.ne']
  field_simp [hr.ne', hp0.ne']
  ring

/-- Section 3 (Exponential): for `r > 0` and `p ∈ (0, 1/2]`,
`leftOutsideProb (expMeasure r) p` equals `1 - (1 - p)^{1/p} / p^{(1-p)/p}` when
`(1 - p)^{1/p} < p^{(1-p)/p}`, and `0` otherwise.
(Note: the paper omits `1 - ...`; see `README.md`.) -/
theorem leftOutsideProb_expMeasure {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (expMeasure r) p =
      if (1 - p) ^ (1 / p) < p ^ ((1 - p) / p) then
        1 - (1 - p) ^ (1 / p) / p ^ ((1 - p) / p)
      else 0 := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hcont : Continuous (cdf (expMeasure r)) :=
    Measure.continuous_cdf_of_noAtoms (expMeasure r)
  rw [leftOutsideProb_eq_cdf_of_continuous_cdf _ hcont, leftFence_expMeasure hr hp0 hp1,
    cdf_expMeasure_eq hr]
  have hp_pos : 0 < p ^ ((1 - p) / p) := Real.rpow_pos_of_pos hp0 _
  have h1p_pos : 0 < (1 - p) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
  by_cases hcond : (1 - p) ^ (1 / p) < p ^ ((1 - p) / p)
  · have hq_gt1 : 1 < p ^ ((1 - p) / p) / (1 - p) ^ (1 / p) := (one_lt_div h1p_pos).mpr hcond
    have hpos : 0 < Real.log (p ^ ((1 - p) / p) / (1 - p) ^ (1 / p)) / r :=
      div_pos (Real.log_pos hq_gt1) hr
    rw [ite_eq_left hpos.le, ite_eq_left hcond]
    have hmul : -(r * (Real.log (p ^ ((1 - p) / p) / (1 - p) ^ (1 / p)) / r)) =
        Real.log ((1 - p) ^ (1 / p) / p ^ ((1 - p) / p)) := by
      rw [Real.log_div h1p_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' h1p_pos.ne']
      field_simp [hr.ne']
      ring
    rw [hmul, Real.exp_log (div_pos h1p_pos hp_pos)]
  · have hq_le1 : p ^ ((1 - p) / p) / (1 - p) ^ (1 / p) ≤ 1 :=
      (div_le_one h1p_pos).mpr (not_lt.mp hcond)
    have hle : Real.log (p ^ ((1 - p) / p) / (1 - p) ^ (1 / p)) / r ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (div_pos hp_pos h1p_pos).le hq_le1) hr.le
    rw [ite_eq_right hcond]
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, ite_eq_left le_rfl, mul_zero, neg_zero, Real.exp_zero, sub_self]
    · rw [ite_eq_right (not_le.mpr hlt)]

/-- Section 3 (Exponential): for `r > 0` and `p ∈ (0, 1/2]`,
`rightOutsideProb (expMeasure r) p = (1 - p) * (p / (1 - p)) ^ (1 / p)`. -/
theorem rightOutsideProb_expMeasure {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (expMeasure r) p = (1 - p) * (p / (1 - p)) ^ (1 / p) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h1p0 : 0 < 1 - p := by linarith
  have hq : 1 ≤ ((1 - p) / p) ^ (1 / p) / (1 - p) := by
    have hge1 : 1 ≤ (1 - p) / p := (one_le_div hp0).mpr (by linarith)
    exact (one_le_div h1p0).mpr (by linarith [Real.one_le_rpow hge1 (by positivity : 0 ≤ 1 / p)])
  have hnn : 0 ≤ Real.log (((1 - p) / p) ^ (1 / p) / (1 - p)) / r :=
    div_nonneg (Real.log_nonneg hq) hr.le
  rw [rightOutsideProb_eq_one_sub_cdf, rightFence_expMeasure hr hp0 hp1, cdf_expMeasure_eq hr,
    ite_eq_left hnn]
  have hexp : -(r * (Real.log (((1 - p) / p) ^ (1 / p) / (1 - p)) / r)) =
      Real.log ((1 - p) * (p / (1 - p)) ^ (1 / p)) := by
    rw [Real.log_mul h1p0.ne' (Real.rpow_pos_of_pos (div_pos hp0 h1p0) _).ne',
      Real.log_div (Real.rpow_pos_of_pos (div_pos h1p0 hp0) _).ne' h1p0.ne',
      Real.log_rpow (div_pos hp0 h1p0), Real.log_rpow (div_pos h1p0 hp0),
      Real.log_div hp0.ne' h1p0.ne', Real.log_div h1p0.ne' hp0.ne']
    field_simp [hr.ne']
    ring
  rw [sub_sub_cancel, hexp, Real.exp_log (mul_pos h1p0 (Real.rpow_pos_of_pos (div_pos hp0 h1p0) _))]

/-- Section 3 (Exponential quartile specialization): at `p = 1/4`,
`rightFence (expMeasure 1) (1/4) = Real.log 108`, `rightOutsideProb (expMeasure 1) (1/4) = 1/108`,
and `leftOutsideProb (expMeasure 1) (1/4) = 0`. -/
theorem expMeasure_quarter_values :
    rightFence (expMeasure 1) (1 / 4) = Real.log 108 ∧
      rightOutsideProb (expMeasure 1) (1 / 4) = 1 / 108 ∧
      leftOutsideProb (expMeasure 1) (1 / 4) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rightFence_expMeasure one_pos (by norm_num) (by norm_num), div_one]
    congr 1; norm_num
  · rw [rightOutsideProb_expMeasure one_pos (by norm_num) (by norm_num)]
    norm_num
  · rw [leftOutsideProb_expMeasure one_pos (by norm_num) (by norm_num)]
    have hlt : ¬ ((1 - (1 / 4 : ℝ)) ^ (1 / (1 / 4 : ℝ)) <
        (1 / 4 : ℝ) ^ ((1 - 1 / 4 : ℝ) / (1 / 4))) := by norm_num
    rw [ite_eq_right (fun h ↦ hlt h)]

/-! #### Exponential empirical right fence expectation and trigamma variance limit -/

/-- Exact telescoping identity between trigamma differences and finite reciprocal-square sums:
`ψ^{(1)}(m) - ψ^{(1)}(n) = ∑ k ∈ Finset.Ico m n, 1 / k ^ 2` for `1 ≤ m ≤ n`. -/
theorem polygamma_one_sub_polygamma_one {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.polygamma 1 (m : ℝ) - Real.polygamma 1 (n : ℝ) =
      ∑ k ∈ Finset.Ico m n, ((k : ℝ) ^ 2)⁻¹ := by
  have hsh := Real.polygamma_add_nat_of_pos (m := 1) le_rfl (Nat.cast_pos.mpr hm) (n - m)
  have hcast : (m : ℝ) + ((n - m : ℕ) : ℝ) = n := by exact_mod_cast Nat.add_sub_of_le hmn
  rw [hcast] at hsh
  have hsum :
      (∑ k ∈ Finset.range (n - m), (-1 : ℝ) * ((1 : ℕ).factorial : ℝ) / ((m : ℝ) + k) ^ 2) =
        -∑ k ∈ Finset.Ico m n, ((k : ℝ) ^ 2)⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    have hIco : Finset.Ico m n = Finset.image (m + ·) (Finset.range (n - m)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun hx ↦ ⟨x - m, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ by omega⟩
    rw [hIco, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.factorial_one, Nat.cast_one, neg_mul, one_mul, neg_div, Nat.cast_add, one_div]
  simp only [pow_one] at hsh
  rw [show (1 : ℕ) + 1 = 2 from rfl] at hsh
  rw [hsum] at hsh
  linarith

/-- Convergence to zero of `ψ^{(1)}(c * i)` as `i → ∞` for any integer `c ≥ 1`. -/
theorem tendsto_polygamma_one_atTop {c : ℕ} (hc : 1 ≤ c) :
    Tendsto (fun i : ℕ ↦ Real.polygamma 1 ((c * i : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hbound : ∀ i : ℕ, 2 ≤ i →
      0 ≤ Real.polygamma 1 ((c * i : ℕ) : ℝ) ∧
        Real.polygamma 1 ((c * i : ℕ) : ℝ) ≤ 1 / (((c * i : ℕ) : ℝ) - 1) := by
    intro i hi
    have hci : 2 ≤ c * i := by nlinarith
    have hci_pos : (0 : ℝ) < ((c * i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < c * i)
    have hpos := Real.neg_one_pow_mul_polygamma_pos (m := 1) le_rfl hci_pos
    rw [show (1 + 1 : ℕ) = 2 from rfl, pow_two, neg_mul, one_mul, neg_neg, one_mul] at hpos
    refine ⟨hpos.le, ?_⟩
    have hs := Real.hasSum_polygamma_of_pos (m := 1) le_rfl hci_pos
    simp only [mul_one, Nat.factorial_one, Nat.cast_one] at hs
    have htel : HasSum (fun k : ℕ ↦
        1 / (((c * i : ℕ) : ℝ) + k - 1) - 1 / (((c * i : ℕ) : ℝ) + k))
        (1 / (((c * i : ℕ) : ℝ) - 1)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
        have hk1 : 0 < ((c * i : ℕ) : ℝ) + k - 1 := by
          have : (2 : ℝ) ≤ ((c * i : ℕ) : ℝ) := by exact_mod_cast hci
          linarith [Nat.cast_nonneg (α := ℝ) k]
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hk1 (by linarith)))]
      have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
          (1 / (((c * i : ℕ) : ℝ) + k - 1) - 1 / (((c * i : ℕ) : ℝ) + k)) =
          1 / (((c * i : ℕ) : ℝ) - 1) - 1 / (((c * i : ℕ) : ℝ) + N - 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, Nat.cast_succ]
          ring
      simp_rw [hpart]
      have hinv : Tendsto (fun N : ℕ ↦ 1 / (((c * i : ℕ) : ℝ) + N - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ (-1)
            (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))
      simpa using tendsto_const_nhds.sub hinv
    refine hasSum_le (fun k ↦ ?_) hs htel
    have hx0 : 0 < ((c * i : ℕ) : ℝ) + k := by positivity
    have hx1 : 0 < ((c * i : ℕ) : ℝ) + k - 1 := by
      have : (2 : ℝ) ≤ ((c * i : ℕ) : ℝ) := by exact_mod_cast hci
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hid : 1 / (((c * i : ℕ) : ℝ) + k - 1) - 1 / (((c * i : ℕ) : ℝ) + k) =
        1 / ((((c * i : ℕ) : ℝ) + k - 1) * (((c * i : ℕ) : ℝ) + k)) := by
      field_simp [hx1.ne', hx0.ne']; ring
    rw [show (1 + 1 : ℕ) = 2 by rfl, neg_one_sq, sq, hid]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos hx1 hx0)
      (mul_le_mul_of_nonneg_right (by linarith) hx0.le)
  have hlim : Tendsto (fun i : ℕ ↦ 1 / (((c * i : ℕ) : ℝ) - 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
    exact tendsto_atTop_add_const_right _ (-1)
      ((tendsto_natCast_atTop_atTop.const_mul_atTop hcpos).congr fun i ↦ by push_cast; rfl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with i hi; exact (hbound i hi).1
  · filter_upwards [eventually_ge_atTop 2] with i hi; exact (hbound i hi).2

/-- Helper: `-log B` for `B ~ betaMeasure k 1` (`k > 0`) has law `expMeasure k`. -/
private lemma map_neg_log_betaMeasure_one {k : ℝ} (hk : 0 < k) :
    (betaMeasure k 1).map (fun u ↦ -Real.log u) = expMeasure k := by
  let _ : IsProbabilityMeasure (betaMeasure k 1) := isProbabilityMeasureBeta hk one_pos
  let _ : IsProbabilityMeasure (expMeasure k) := isProbabilityMeasure_expMeasure hk
  have hmeas : Measurable (fun u : ℝ ↦ -Real.log u) := Real.measurable_log.neg
  apply Measure.eq_of_cdf
  ext x
  rw [Measure.cdf_map _ _ hmeas.aemeasurable, cdf_expMeasure_eq hk x]
  split_ifs with hx
  · have hx_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hpre : ((fun u : ℝ ↦ -Real.log u) ⁻¹' Iic x) =ᵐ[betaMeasure k 1]
        Ici (Real.exp (-x)) := by
      filter_upwards [ae_mem_Ioo_betaMeasure k 1] with u hu
      simp only [mem_preimage, mem_Iic, mem_Ici]
      rw [neg_le, ← Real.exp_le_exp, Real.exp_log hu.1]
    have hsing : betaMeasure k 1 {Real.exp (-x)} = 0 := by
      rw [betaMeasure_eq_withDensity_ofReal]
      exact withDensity_absolutelyContinuous volume _ (measure_singleton _)
    have hc : cdf (betaMeasure k 1) (Real.exp (-x)) = (Real.exp (-x)) ^ k :=
      cdf_betaMeasure_one_right hk ⟨hx_pos.le, Real.exp_le_one_iff.mpr (by linarith)⟩
    rw [measureReal_congr hpre, ← measureReal_congr (Ioi_ae_eq_Ici' hsing),
      Measure.measureReal_Ioi_eq_one_sub_cdf, hc,
      Real.rpow_def_of_pos (Real.exp_pos _) k, Real.log_exp]
    congr 2; ring
  · have hpre : ((fun u : ℝ ↦ -Real.log u) ⁻¹' Iic x) =ᵐ[betaMeasure k 1] (∅ : Set ℝ) := by
      filter_upwards [ae_mem_Ioo_betaMeasure k 1] with u hu
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      have hpos : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
      linarith
    rw [measureReal_congr hpre, measureReal_empty]

/-- Helper: `-log B` for `B ~ betaMeasure a b` (`a > 0`, `b : ℕ`, `b > 0`) is the sum of `b`
independent `expMeasure (a + r)` (`r : Fin b`) random variables. -/
private lemma map_neg_log_betaMeasure_nat {a : ℝ} (ha : 0 < a) :
    ∀ b : ℕ, 0 < b →
      (betaMeasure a (b : ℝ)).map (fun u ↦ -Real.log u) =
        (Measure.pi fun r : Fin b ↦ expMeasure (a + r)).map (fun z ↦ ∑ r : Fin b, z r)
  | 0, hb => False.elim (Nat.lt_irrefl 0 hb)
  | 1, _ => by
    simp only [Nat.cast_one, map_neg_log_betaMeasure_one ha]
    let _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
    have hfun : (fun z : Fin 1 → ℝ ↦ ∑ r : Fin 1, z r) =
        MeasurableEquiv.funUnique (Fin 1) ℝ := by
      funext z; simp [MeasurableEquiv.funUnique]
    have hmp := measurePreserving_funUnique (expMeasure a) (Fin 1)
    have hcongr : (fun _ : Fin 1 ↦ expMeasure a) = fun r : Fin 1 ↦ expMeasure (a + r) := by
      ext r; fin_cases r; simp
    rw [hfun, ← hcongr]
    exact hmp.map_eq.symm
  | n + 2, _ => by
    have ih := map_neg_log_betaMeasure_nat ha (n + 1) (Nat.succ_pos n)
    have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have han1 : 0 < a + (n + 1 : ℕ) := by positivity
    let _ : IsProbabilityMeasure (betaMeasure a ((n + 1 : ℕ) : ℝ)) :=
      isProbabilityMeasureBeta ha hn1
    let _ : IsProbabilityMeasure (betaMeasure (a + (n + 1 : ℕ)) 1) :=
      isProbabilityMeasureBeta han1 one_pos
    have hmul : ((betaMeasure a ((n + 1 : ℕ) : ℝ)).prod
        (betaMeasure (a + (n + 1 : ℕ)) 1)).map (fun z : ℝ × ℝ ↦ z.1 * z.2) =
        betaMeasure a ((n + 2 : ℕ) : ℝ) := by
      convert map_mul_prod_betaMeasure ha hn1 one_pos using 2
      push_cast; ring
    have hprod_log :
        (betaMeasure a ((n + 2 : ℕ) : ℝ)).map (fun u ↦ -Real.log u) =
          (((betaMeasure a ((n + 1 : ℕ) : ℝ)).map (fun u ↦ -Real.log u)).prod
            ((betaMeasure (a + (n + 1 : ℕ)) 1).map (fun u ↦ -Real.log u))).map
              (fun z : ℝ × ℝ ↦ z.1 + z.2) := by
      have hm_neg : Measurable (fun u : ℝ ↦ -Real.log u) := Real.measurable_log.neg
      have hm_mul : Measurable (fun z : ℝ × ℝ ↦ z.1 * z.2) := by fun_prop
      have hm_add : Measurable (fun z : ℝ × ℝ ↦ z.1 + z.2) := by fun_prop
      rw [← hmul, Measure.map_map hm_neg hm_mul, Measure.map_prod_map _ _ hm_neg hm_neg,
        Measure.map_map hm_add (hm_neg.prodMap hm_neg)]
      refine Measure.map_congr ?_
      have hpos : ∀ᵐ z ∂((betaMeasure a ((n + 1 : ℕ) : ℝ)).prod
          (betaMeasure (a + (n + 1 : ℕ)) 1)), 0 < z.1 ∧ 0 < z.2 := by
        refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
        · exact (measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_lt measurable_const measurable_snd)
        · filter_upwards [ae_mem_Ioo_betaMeasure a ((n + 1 : ℕ) : ℝ)] with x hx
          filter_upwards [ae_mem_Ioo_betaMeasure (a + (n + 1 : ℕ)) 1] with y hy
          exact ⟨hx.1, hy.1⟩
      filter_upwards [hpos] with z hz
      simp only [Function.comp_apply, Prod.map_def, Real.log_mul hz.1.ne' hz.2.ne']
      ring
    rw [hprod_log, ih, map_neg_log_betaMeasure_one han1]
    let μ := fun r : Fin (n + 2) ↦ expMeasure (a + r)
    let _ : ∀ r, IsProbabilityMeasure (μ r) :=
      fun r ↦ isProbabilityMeasure_expMeasure (by positivity)
    let _ : ∀ r : Fin (n + 1), IsProbabilityMeasure (expMeasure (a + r)) :=
      fun r ↦ isProbabilityMeasure_expMeasure (by positivity)
    let _ : IsProbabilityMeasure (expMeasure (a + (n + 1 : ℕ))) :=
      isProbabilityMeasure_expMeasure (by positivity)
    have hm1 : Measurable (fun z : Fin (n + 1) → ℝ ↦ ∑ r : Fin (n + 1), z r) :=
      Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r
    have hprod_map :
        ((Measure.pi fun r : Fin (n + 1) ↦ expMeasure (a + r)).map
            (fun z ↦ ∑ r : Fin (n + 1), z r)).prod (expMeasure (a + (n + 1 : ℕ))) =
          ((Measure.pi fun r : Fin (n + 1) ↦ expMeasure (a + r)).prod
            (expMeasure (a + (n + 1 : ℕ)))).map
              (Prod.map (fun z ↦ ∑ r : Fin (n + 1), z r) id) := by
      rw [← Measure.map_prod_map _ _ hm1 measurable_id, Measure.map_id]
    rw [hprod_map, Measure.map_map (by fun_prop : Measurable (fun z : ℝ × ℝ ↦ z.1 + z.2))
      (hm1.prodMap measurable_id)]
    have hswap : ((Measure.pi fun r : Fin (n + 1) ↦ expMeasure (a + r)).prod
        (expMeasure (a + (n + 1 : ℕ)))) =
        ((expMeasure (a + (n + 1 : ℕ))).prod
          (Measure.pi fun r : Fin (n + 1) ↦ expMeasure (a + r))).map Prod.swap :=
      Measure.prod_swap.symm
    have heq_μ : (fun r : Fin (n + 1) ↦ expMeasure (a + r)) =
        fun i : Fin (n + 1) ↦ μ ((Fin.last (n + 1)).succAbove i) := by
      ext i; simp [μ, Fin.succAbove_last]
    have heq_last : expMeasure (a + (n + 1 : ℕ)) = μ (Fin.last (n + 1)) := by
      simp [μ, Nat.cast_add]
    rw [hswap, Measure.map_map (by fun_prop) measurable_swap, heq_last, heq_μ,
      ← (measurePreserving_piFinSuccAbove μ (Fin.last (n + 1))).map_eq,
      Measure.map_map (by fun_prop)
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) (Fin.last (n + 1))).measurable]
    congr 1; ext z
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply, Prod.swap_prod_mk, Prod.map_apply, id_eq,
      Fin.removeNth_apply, Fin.succAbove_last]
    exact (Fin.sum_univ_castSucc z).symm

/-- Expectation, second-moment `MemLp _ 2`, and variance of `-log B` when `B ~ betaMeasure a b`
(`a > 0`, `b : ℕ`, `b ≥ 1`). -/
private lemma stats_neg_log_betaMeasure_nat {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : 0 < b) :
    MemLp (fun u ↦ -Real.log u) 2 (betaMeasure a (b : ℝ)) ∧
    ∫ u, (-Real.log u) ∂betaMeasure a (b : ℝ) = ∑ r ∈ Finset.range b, 1 / (a + r) ∧
    Var[fun u ↦ -Real.log u; betaMeasure a (b : ℝ)] = ∑ r ∈ Finset.range b, 1 / (a + r) ^ 2 := by
  let _ : IsProbabilityMeasure (betaMeasure a (b : ℝ)) :=
    isProbabilityMeasureBeta ha (by positivity)
  let μ := fun r : Fin b ↦ expMeasure (a + r)
  let _ : ∀ r : Fin b, IsProbabilityMeasure (μ r) :=
    fun r ↦ isProbabilityMeasure_expMeasure (by positivity)
  have hpush : (betaMeasure a (b : ℝ)).map (fun u ↦ -Real.log u) =
      (Measure.pi μ).map (fun z ↦ ∑ r : Fin b, z r) :=
    map_neg_log_betaMeasure_nat ha b hb
  have hind : iIndepFun (fun (r : Fin b) (z : Fin b → ℝ) ↦ z r) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hlaw : ∀ r : Fin b, HasLaw (fun z : Fin b → ℝ ↦ z r) (μ r) (Measure.pi μ) :=
    fun r ↦ (measurePreserving_eval μ r).hasLaw
  have hmem2 : ∀ r : Fin b, MemLp (fun z : Fin b → ℝ ↦ z r) 2 (Measure.pi μ) := fun r ↦
    (memLp_id_expMeasure (by positivity)).comp_measurePreserving (measurePreserving_eval μ r)
  have hint : ∀ r : Fin b, Integrable (fun z : Fin b → ℝ ↦ z r) (Measure.pi μ) := fun r ↦
    (hmem2 r).integrable one_le_two
  have hsum_meas : Measurable (fun z : Fin b → ℝ ↦ ∑ r : Fin b, z r) :=
    Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r
  have hsum_mem2 : MemLp (fun z : Fin b → ℝ ↦ ∑ r : Fin b, z r) 2 (Measure.pi μ) := by
    have hfun : (fun z : Fin b → ℝ ↦ ∑ r : Fin b, z r) =
        ∑ r : Fin b, fun z : Fin b → ℝ ↦ z r := by ext z; simp
    rw [hfun]
    exact Finset.sum_induction (fun r : Fin b ↦ fun z : Fin b → ℝ ↦ z r)
      (fun g ↦ MemLp g 2 (Measure.pi μ)) (fun _ _ hg1 hg2 ↦ hg1.add hg2)
      MemLp.zero fun r _ ↦ hmem2 r
  have hhasLaw : HasLaw (fun u ↦ -Real.log u) ((Measure.pi μ).map (fun z ↦ ∑ r : Fin b, z r))
      (betaMeasure a (b : ℝ)) :=
    ⟨Real.measurable_log.neg.aemeasurable, hpush⟩
  have hhasLaw_sum : HasLaw (fun z : Fin b → ℝ ↦ ∑ r : Fin b, z r)
      ((Measure.pi μ).map (fun z ↦ ∑ r : Fin b, z r)) (Measure.pi μ) :=
    ⟨hsum_meas.aemeasurable, rfl⟩
  have hmem_id : MemLp id 2 ((Measure.pi μ).map (fun z ↦ ∑ r : Fin b, z r)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hsum_meas.aemeasurable).mpr hsum_mem2
  have hmem_log : MemLp (fun u ↦ -Real.log u) 2 (betaMeasure a (b : ℝ)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id Real.measurable_log.neg.aemeasurable).mp
      (hpush ▸ hmem_id)
  have hE : ∫ u, (-Real.log u) ∂betaMeasure a (b : ℝ) =
      ∑ r ∈ Finset.range b, 1 / (a + r) := by
    rw [hhasLaw.integral_eq, ← hhasLaw_sum.integral_eq,
      integral_finsetSum Finset.univ fun r _ ↦ hint r]
    calc
      ∑ r : Fin b, ∫ z : Fin b → ℝ, z r ∂Measure.pi μ
          = ∑ r : Fin b, 1 / (a + r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [(hlaw r).integral_eq, integral_id_expMeasure (by positivity), one_div]
      _ = ∑ r ∈ Finset.range b, 1 / (a + r) := Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ 1 / (a + r)) b
  have hV : Var[fun u ↦ -Real.log u; betaMeasure a (b : ℝ)] =
      ∑ r ∈ Finset.range b, 1 / (a + r) ^ 2 := by
    rw [hhasLaw.variance_eq, ← hhasLaw_sum.variance_eq]
    have hvs := IndepFun.variance_sum (s := Finset.univ)
      (X := fun (r : Fin b) (z : Fin b → ℝ) ↦ z r)
      (fun r _ ↦ hmem2 r) (fun i _ j _ hij ↦ hind.indepFun hij)
    rw [show (∑ r : Fin b, fun z : Fin b → ℝ ↦ z r) =
      fun z ↦ ∑ r : Fin b, z r by ext z; simp] at hvs
    rw [hvs]
    calc
      ∑ r : Fin b, Var[fun z : Fin b → ℝ ↦ z r; Measure.pi μ]
          = ∑ r : Fin b, 1 / (a + r) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [(hlaw r).variance_eq, variance_id_expMeasure (by positivity), inv_eq_one_div]
      _ = ∑ r ∈ Finset.range b, 1 / (a + r) ^ 2 :=
            Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ 1 / (a + r) ^ 2) b
  exact ⟨hmem_log, hE, hV⟩

private def finToSeq {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then x ⟨k, hk⟩ else 0

/-- Exact law of `R_{4i-1}(X, 1/4) = 4 X_{(3i, 4i-1)} - 3 X_{(i, 4i-1)}` for `4i - 1` i.i.d.
standard exponential random variables (`i ≥ 1`) in terms of two independent Beta variables
`B₁ ~ Beta(3i, i)` and `B₂ ~ Beta(i, 2i)`:
`R_{4i-1} ≃ 4 * (-log B₂) + (-log B₁)`. -/
private lemma hasLaw_empiricalRightFence_expMeasure {i : ℕ} (hi : 1 ≤ i) :
    let n := 4 * i - 1
    let ρ := Measure.pi fun _ : Fin n ↦ expMeasure (1 : ℝ)
    HasLaw (fun x : Fin n → ℝ ↦ empiricalRightFence (finToSeq x) n (1 / 4))
      (((betaMeasure (3 * i : ℝ) (i : ℝ)).prod (betaMeasure (i : ℝ) (2 * i : ℝ))).map
        (fun z ↦ 4 * (-Real.log z.2) + (-Real.log z.1))) ρ := by
  intro n ρ
  have hn_eq : n + 1 = 4 * i := by dsimp [n]; omega
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (uniformMeasure (0 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  let q1 : Fin n := ⟨i - 1, by omega⟩
  let q3 : Fin n := ⟨3 * i - 1, by omega⟩
  have hfl1 : ⌊((n : ℝ) + 1) * (1 / 4 : ℝ)⌋₊ = i := by
    have : ((n : ℝ) + 1) * (1 / 4 : ℝ) = (i : ℝ) := by
      have hnR : (n : ℝ) + 1 = 4 * (i : ℝ) := by exact_mod_cast hn_eq
      rw [hnR]; ring
    rw [this, Nat.floor_natCast]
  have hfl3 : ⌊((n : ℝ) + 1) * (1 - 1 / 4 : ℝ)⌋₊ = 3 * i := by
    have : ((n : ℝ) + 1) * (1 - 1 / 4 : ℝ) = ((3 * i : ℕ) : ℝ) := by
      have hnR : (n : ℝ) + 1 = 4 * (i : ℝ) := by exact_mod_cast hn_eq
      rw [hnR]; push_cast; ring
    rw [this, Nat.floor_natCast]
  have hR_eq : ∀ x : Fin n → ℝ,
      empiricalRightFence (finToSeq x) n (1 / 4) =
        4 * (TauCeti.orderStatistic q3 x - TauCeti.orderStatistic q1 x) +
          TauCeti.orderStatistic q1 x := fun x ↦ by
    have hfin : (fun j : Fin n ↦ finToSeq x j) = x := funext fun j ↦ dite_eq_left j.isLt
    rw [empiricalRightFence_def, empiricalQuantile_def, empiricalQuantile_def, hfl1, hfl3,
      seqOrderStatistic_of_mem _ ⟨hi, by omega⟩,
      seqOrderStatistic_of_mem _ ⟨by omega, by omega⟩, hfin]
    change (1 / (1 / 4 : ℝ)) * TauCeti.orderStatistic q3 x -
        ((1 - 1 / 4 : ℝ) / (1 / 4)) * TauCeti.orderStatistic q1 x = _
    ring
  simp_rw [hR_eq]
  let U : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  have hU_map : U.map (fun u (j : Fin n) ↦ -Real.log (1 - u j)) = ρ := by
    have hm_map : ∀ _ : Fin n, AEMeasurable (fun t : ℝ ↦ -Real.log (1 - t)) (uniformMeasure 0 1) :=
      fun _ ↦ (Real.measurable_log.neg.comp (measurable_const.sub measurable_id)).aemeasurable
    have hpi : U.map (fun u (j : Fin n) ↦ -Real.log (1 - u j)) =
        Measure.pi fun _ : Fin n ↦ (uniformMeasure 0 1).map (fun t ↦ -Real.log (1 - t)) :=
      Measure.pi_map_pi hm_map
    rw [hpi]
    congr 1; funext _
    have h11 : (uniformMeasure 0 1).map (fun t ↦ 1 - t) = betaMeasure 1 1 := by
      rw [← betaMeasure_one_one, betaMeasure_map_one_sub]
    have hm_neg : Measurable (fun s : ℝ ↦ -Real.log s) := Real.measurable_log.neg
    have hm_sub : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
    rw [show (fun t : ℝ ↦ -Real.log (1 - t)) = (fun s ↦ -Real.log s) ∘ (fun t ↦ 1 - t) from rfl,
      ← Measure.map_map hm_neg hm_sub, h11, map_neg_log_betaMeasure_one one_pos]
  have haeU : ∀ᵐ u ∂U, ∀ j : Fin n, u j ∈ Ioo (0 : ℝ) 1 := by
    refine ae_all_iff.mpr fun j ↦ (Measure.tendsto_eval_ae_ae (i := j)).eventually ?_
    rw [uniformMeasure_eq_smul]
    simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hcomm : (fun u : Fin n → ℝ ↦
      4 * (TauCeti.orderStatistic q3 (fun j ↦ -Real.log (1 - u j)) -
        TauCeti.orderStatistic q1 (fun j ↦ -Real.log (1 - u j))) +
      TauCeti.orderStatistic q1 (fun j ↦ -Real.log (1 - u j))) =ᵐ[U]
      fun u ↦ 4 * (-Real.log ((1 - TauCeti.orderStatistic q3 u) /
        (1 - TauCeti.orderStatistic q1 u))) + (-Real.log (1 - TauCeti.orderStatistic q1 u)) := by
    filter_upwards [haeU] with u hu
    have hmono : MonotoneOn (fun t : ℝ ↦ -Real.log (1 - t)) (Ioo 0 1) := fun a ha b hb hab ↦ by
      dsimp only
      exact neg_le_neg (Real.log_le_log (sub_pos.mpr hb.2) (by linarith))
    have hcomp_u : (fun j : Fin n ↦ -Real.log (1 - u j)) =
        (fun t : ℝ ↦ -Real.log (1 - t)) ∘ u := rfl
    rw [hcomp_u, TauCeti.orderStatistic_comp_of_monotoneOn _ hmono hu q3,
      TauCeti.orderStatistic_comp_of_monotoneOn _ hmono hu q1]
    have hlt1 : TauCeti.orderStatistic q1 u < 1 := by
      rw [TauCeti.orderStatistic_def]; exact (hu _).2
    have hlt3 : TauCeti.orderStatistic q3 u < 1 := by
      rw [TauCeti.orderStatistic_def]; exact (hu _).2
    rw [Real.log_div (sub_pos.mpr hlt3).ne' (sub_pos.mpr hlt1).ne']
    ring
  let f : Fin (n + 1) → Fin 3 := fun m ↦
    if (m : ℕ) < i then 2 else if (m : ℕ) < 3 * i then 1 else 0
  have hf : Function.Surjective f := fun c ↦ by
    fin_cases c
    · exact ⟨⟨3 * i, by omega⟩, by simp [f, show ¬ (3 * i < i) by omega]⟩
    · exact ⟨⟨i, by omega⟩, by simp [f, show i < 3 * i by omega]⟩
    · exact ⟨⟨0, by omega⟩, by simp [f, show 0 < i by omega]⟩
  have hagg := congrArg (Measure.map (TauCeti.euclideanFiberSum f))
    (map_tupleSpacings_orderStatistics_pi_uniformMeasure n)
  rw [Measure.map_map (TauCeti.measurable_euclideanFiberSum f) (by fun_prop),
    map_euclideanFiberSum_dirichletMeasure hf (fun _ ↦ zero_lt_one)] at hagg
  have ha0 : (∑ m : Fin (n + 1) with f m = 0, (1 : ℝ)) = (i : ℝ) := by
    have hcard : (Finset.univ.filter fun m : Fin (n + 1) ↦ f m = 0) =
        Finset.univ.filter fun m : Fin (n + 1) ↦ 3 * i ≤ (m : ℕ) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      split_ifs with h1 h2 <;> simp <;> omega
    rw [hcard, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.univ.filter fun m : Fin (n + 1) ↦ 3 * i ≤ (m : ℕ)).card = i := by
      have hbi : (Finset.univ.filter fun m : Fin (n + 1) ↦ 3 * i ≤ (m : ℕ)) =
          Finset.image (fun t : Fin i ↦ ⟨3 * i + t, by omega⟩) Finset.univ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hm ↦ ⟨⟨m - 3 * i, by omega⟩, Fin.ext (by dsimp; omega)⟩,
          fun ⟨t, h⟩ ↦ by rw [← h]; simp⟩
      rw [hbi, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
    exact_mod_cast hsub
  have ha1 : (∑ m : Fin (n + 1) with f m = 1, (1 : ℝ)) = (2 * i : ℝ) := by
    have hcard : (Finset.univ.filter fun m : Fin (n + 1) ↦ f m = 1) =
        Finset.univ.filter fun m : Fin (n + 1) ↦ i ≤ (m : ℕ) ∧ (m : ℕ) < 3 * i := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      split_ifs with h1 h2 <;> simp <;> omega
    rw [hcard, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.univ.filter fun m : Fin (n + 1) ↦ i ≤ (m : ℕ) ∧ (m : ℕ) < 3 * i).card =
        2 * i := by
      have hbi : (Finset.univ.filter fun m : Fin (n + 1) ↦ i ≤ (m : ℕ) ∧ (m : ℕ) < 3 * i) =
          Finset.image (fun t : Fin (2 * i) ↦ ⟨i + t, by omega⟩) Finset.univ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hm ↦ ⟨⟨m - i, by omega⟩, Fin.ext (by dsimp; omega)⟩,
          fun ⟨t, h⟩ ↦ by rw [← h]; dsimp; omega⟩
      rw [hbi, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
    exact_mod_cast hsub
  have ha2 : (∑ m : Fin (n + 1) with f m = 2, (1 : ℝ)) = (i : ℝ) := by
    have hcard : (Finset.univ.filter fun m : Fin (n + 1) ↦ f m = 2) =
        Finset.univ.filter fun m : Fin (n + 1) ↦ (m : ℕ) < i := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      split_ifs with h1 h2 <;> simp <;> omega
    rw [hcard, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.univ.filter fun m : Fin (n + 1) ↦ (m : ℕ) < i).card = i := by
      have hbi : (Finset.univ.filter fun m : Fin (n + 1) ↦ (m : ℕ) < i) =
          Finset.image (fun t : Fin i ↦ ⟨t, by omega⟩) Finset.univ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hm ↦ ⟨⟨m, hm⟩, Fin.ext rfl⟩, fun ⟨t, h⟩ ↦ by rw [← h]; exact t.isLt⟩
      rw [hbi, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
    exact_mod_cast hsub
  let e3 : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  have hsw1' : e3.symm 1 = 1 := by decide
  have hagg' := congrArg (Measure.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e3)) hagg
  rw [Measure.map_map (by fun_prop) (by fun_prop), map_reindex_dirichletMeasure] at hagg'
  have hasum_reidx : (fun c : Fin 3 ↦ ∑ m : Fin (n + 1) with f m = e3.symm c, (1 : ℝ)) =
      ![(i : ℝ), (2 * i : ℝ), (i : ℝ)] := by
    ext c; fin_cases c
    · simpa [e3] using ha2
    · simpa [hsw1'] using ha1
    · simpa [e3] using ha0
  have hagg'' :
      ((Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map
        (⇑(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e3) ∘ TauCeti.euclideanFiberSum f ∘
          fun x ↦ (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
            (TauCeti.tupleSpacings 0 1 fun i ↦ TauCeti.orderStatistic i x))) =
        dirichletMeasure ![(i : ℝ), (2 * i : ℝ), (i : ℝ)] := by
    convert hagg' using 2
    exact hasum_reidx.symm
  have hpos3 : ∀ c : Fin 3, 0 < ![(i : ℝ), (2 * i : ℝ), (i : ℝ)] c := fun c ↦ by
    fin_cases c <;> dsimp <;> positivity
  have hstick := congrArg (Measure.map (@TauCeti.Probability.dirichletStickRatios 2)) hagg''
  rw [map_dirichletStickRatios_dirichletMeasure hpos3, Measure.map_map (by fun_prop) (by fun_prop)]
    at hstick
  let μ_prod := (betaMeasure (3 * i : ℝ) (i : ℝ)).prod (betaMeasure (i : ℝ) (2 * i : ℝ))
  let _ : IsProbabilityMeasure (betaMeasure (i : ℝ) (3 * i : ℝ)) :=
    isProbabilityMeasureBeta (by positivity) (by positivity)
  let _ : IsProbabilityMeasure (betaMeasure (2 * i : ℝ) (i : ℝ)) :=
    isProbabilityMeasureBeta (by positivity) (by positivity)
  have h_fin2 :
      ((Measure.pi fun c : Fin 2 ↦
        betaMeasure (![(i : ℝ), (2 * i : ℝ), (i : ℝ)] c.castSucc)
          (∑ j with c.castSucc < j, ![(i : ℝ), (2 * i : ℝ), (i : ℝ)] j)).map
          (fun v : Fin 2 → ℝ ↦ (1 - v 0, 1 - v 1))) = μ_prod := by
    have hs0 : (∑ j : Fin 3 with 0 < j, ![(i : ℝ), (2 * i : ℝ), (i : ℝ)] j) = 3 * i := by
      rw [Finset.sum_filter, Fin.sum_univ_three]; simp; ring
    have hs1 : (∑ j : Fin 3 with 1 < j, ![(i : ℝ), (2 * i : ℝ), (i : ℝ)] j) = i := by
      rw [Finset.sum_filter, Fin.sum_univ_three]; simp
    let βpair : Fin 2 → Measure ℝ :=
      ![betaMeasure (i : ℝ) (3 * i : ℝ), betaMeasure (2 * i : ℝ) (i : ℝ)]
    let _ : ∀ c : Fin 2, IsProbabilityMeasure (βpair c) := fun c ↦ by
      fin_cases c <;> dsimp [βpair] <;> infer_instance
    have hpi2 : (Measure.pi fun c : Fin 2 ↦
        betaMeasure (![(i : ℝ), (2 * i : ℝ), (i : ℝ)] c.castSucc)
          (∑ j with c.castSucc < j, ![(i : ℝ), (2 * i : ℝ), (i : ℝ)] j)).map
          (fun v : Fin 2 → ℝ ↦ (v 0, v 1)) =
        (betaMeasure (i : ℝ) (3 * i : ℝ)).prod (betaMeasure (2 * i : ℝ) (i : ℝ)) := by
      have heq_f : (fun c : Fin 2 ↦
          betaMeasure (![(i : ℝ), (2 * i : ℝ), (i : ℝ)] c.castSucc)
            (∑ j with c.castSucc < j, ![(i : ℝ), (2 * i : ℝ), (i : ℝ)] j)) = βpair := by
        ext c; fin_cases c
        · simp [βpair, Fin.castSucc_zero, hs0]
        · simp [βpair, Fin.castSucc_one, hs1]
      rw [heq_f]
      exact (measurePreserving_piFinTwo βpair).map_eq
    have hcomp : (fun v : Fin 2 → ℝ ↦ (1 - v 0, 1 - v 1)) =
        Prod.map (fun x : ℝ ↦ 1 - x) (fun x : ℝ ↦ 1 - x) ∘ fun v ↦ (v 0, v 1) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hpi2,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      betaMeasure_map_one_sub, betaMeasure_map_one_sub]
  have hU_push : U.map (fun u ↦ (1 - TauCeti.orderStatistic q1 u,
      (1 - TauCeti.orderStatistic q3 u) / (1 - TauCeti.orderStatistic q1 u))) = μ_prod := by
    rw [← h_fin2, ← hstick, Measure.map_map (by fun_prop) (by fun_prop)]
    refine Measure.map_congr ?_
    filter_upwards [haeU] with u hu
    set s : Fin n → ℝ := fun k ↦ TauCeti.orderStatistic k u
    let sp : Fin (n + 1) → ℝ := TauCeti.tupleSpacings 0 1 s
    have hsp_sum : ∑ m : Fin (n + 1), sp m = 1 := by
      simp [sp, sub_zero]
    have hsp_Iic (k : Fin n) : ∑ m ∈ Finset.Iic k.castSucc, sp m = s k := by
      simpa [sp, sub_zero, Fin.snoc_castSucc] using
        TauCeti.sum_Iic_tupleSpacings (0 : ℝ) 1 s k.castSucc
    have hs_eq2 : (∑ m : Fin (n + 1) with f m = 2, sp m) = s q1 := by
      have hsub : (Finset.univ.filter fun m : Fin (n + 1) ↦ f m = 2) =
          Finset.Iic q1.castSucc := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def,
          Fin.val_castSucc, q1, f]
        split_ifs with h1 h2 <;> simp <;> omega
      rw [hsub, hsp_Iic q1]
    have hs_eq21 : (∑ m : Fin (n + 1) with f m = 2, sp m) +
        (∑ m : Fin (n + 1) with f m = 1, sp m) = s q3 := by
      have hdisj : Disjoint (Finset.univ.filter fun m : Fin (n + 1) ↦ f m = 2)
          (Finset.univ.filter fun m : Fin (n + 1) ↦ f m = 1) :=
        Finset.disjoint_filter.mpr fun m _ h2 h1 ↦ by simp_all
      have hunion : (Finset.univ.filter fun m : Fin (n + 1) ↦ f m = 2) ∪
          (Finset.univ.filter fun m : Fin (n + 1) ↦ f m = 1) = Finset.Iic q3.castSucc := by
        ext m
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
          Fin.le_def, Fin.val_castSucc, q3, f]
        split_ifs with h1 h2 <;> simp <;> omega
      rw [← Finset.sum_union hdisj, hunion, hsp_Iic q3]
    have hs_tot : (∑ m : Fin (n + 1) with f m = 2, sp m) +
        (∑ m : Fin (n + 1) with f m = 1, sp m) +
        (∑ m : Fin (n + 1) with f m = 0, sp m) = 1 := by
      have hfib := Finset.sum_fiberwise Finset.univ f sp
      rw [Fin.sum_univ_three] at hfib
      linarith [hsp_sum, hfib]
    have hs_eq1 : (∑ m : Fin (n + 1) with f m = 1, sp m) = s q3 - s q1 := by linarith
    have hs_eq0 : (∑ m : Fin (n + 1) with f m = 0, sp m) = 1 - s q3 := by linarith
    let v := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e3)
      (TauCeti.euclideanFiberSum f ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm sp))
    have hv0 : v 0 = s q1 := by
      simp [v, LinearIsometryEquiv.piLpCongrLeft_apply, TauCeti.euclideanFiberSum_apply, e3, hs_eq2]
    have hv1 : v 1 = s q3 - s q1 := by
      simp [v, LinearIsometryEquiv.piLpCongrLeft_apply, TauCeti.euclideanFiberSum_apply, hsw1',
        hs_eq1]
    have hv2 : v 2 = 1 - s q3 := by
      simp [v, LinearIsometryEquiv.piLpCongrLeft_apply, TauCeti.euclideanFiberSum_apply, e3, hs_eq0]
    have hsum0 : ∑ j : Fin 3 with 0 ≤ j, v j = 1 := by
      rw [Finset.sum_filter, Fin.sum_univ_three]; simp [hv0, hv1, hv2]
    have hsum1 : ∑ j : Fin 3 with 1 ≤ j, v j = 1 - s q1 := by
      rw [Finset.sum_filter, Fin.sum_univ_three]; simp [hv1, hv2]
    have hsq : 1 - s q1 ≠ 0 := by
      have hlt : s q1 < 1 := by
        dsimp [s]
        rw [TauCeti.orderStatistic_def]
        exact (hu _).2
      exact sub_ne_zero.mpr hlt.ne'
    apply Prod.ext
    · simp only [Function.comp_apply, TauCeti.Probability.dirichletStickRatios_apply,
        Fin.castSucc_zero]
      change 1 - s q1 = 1 - v 0 / (∑ j : Fin 3 with 0 ≤ j, v j)
      rw [hv0, hsum0, div_one]
    · simp only [Function.comp_apply, TauCeti.Probability.dirichletStickRatios_apply,
        Fin.castSucc_one]
      change (1 - s q3) / (1 - s q1) = 1 - v 1 / (∑ j : Fin 3 with 1 ≤ j, v j)
      rw [hv1, hsum1]
      field_simp [hsq]; ring
  refine ⟨by fun_prop, ?_⟩
  have hcomp_exp : (fun x : Fin n → ℝ ↦
      4 * (TauCeti.orderStatistic q3 x - TauCeti.orderStatistic q1 x) +
        TauCeti.orderStatistic q1 x) ∘ (fun (u : Fin n → ℝ) (j : Fin n) ↦ -Real.log (1 - u j)) =
      fun u : Fin n → ℝ ↦ 4 * (TauCeti.orderStatistic q3 (fun j ↦ -Real.log (1 - u j)) -
        TauCeti.orderStatistic q1 (fun j ↦ -Real.log (1 - u j))) +
        TauCeti.orderStatistic q1 (fun j ↦ -Real.log (1 - u j)) := rfl
  rw [← hU_map, Measure.map_map (by fun_prop) (by fun_prop), hcomp_exp, Measure.map_congr hcomm]
  have hcomp_prod : (fun u : Fin n → ℝ ↦ 4 * (-Real.log ((1 - TauCeti.orderStatistic q3 u) /
        (1 - TauCeti.orderStatistic q1 u))) + (-Real.log (1 - TauCeti.orderStatistic q1 u))) =
      (fun z : ℝ × ℝ ↦ 4 * (-Real.log z.2) + (-Real.log z.1)) ∘
        fun u ↦ (1 - TauCeti.orderStatistic q1 u,
          (1 - TauCeti.orderStatistic q3 u) / (1 - TauCeti.orderStatistic q1 u)) := rfl
  rw [hcomp_prod, ← Measure.map_map (by fun_prop) (by fun_prop), hU_push]

/-- Helper transferring an i.i.d. prefix `X : ℕ → Ω → ℝ` with common law `expMeasure 1` to the
product law on `Fin (4 * i - 1) → ℝ`. -/
private lemma hasLaw_empiricalRightFence_expMeasure_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure (1 : ℝ)) P) {i : ℕ} (hi : 1 ≤ i) :
    let n := 4 * i - 1
    HasLaw (fun ω ↦ empiricalRightFence (fun j ↦ X j ω) n (1 / 4))
      (((betaMeasure (3 * i : ℝ) (i : ℝ)).prod (betaMeasure (i : ℝ) (2 * i : ℝ))).map
        (fun z ↦ 4 * (-Real.log z.2) + (-Real.log z.1))) P := by
  intro n
  have hpi : HasLaw (fun ω (j : Fin n) ↦ X j ω) (Measure.pi fun _ : Fin n ↦ expMeasure 1) P :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun j ↦ hlaw j
  have hcomp := (hasLaw_empiricalRightFence_expMeasure hi).comp hpi
  refine hcomp.congr (ae_of_all P fun ω ↦ ?_)
  simp only [Function.comp_apply, empiricalRightFence_def, empiricalQuantile_def]
  have hfl1 : ⌊((n : ℝ) + 1) * (1 / 4 : ℝ)⌋₊ = i := by
    have hn4 : (4 * i - 1 + 1 : ℕ) = 4 * i := by omega
    have : ((n : ℝ) + 1) * (1 / 4 : ℝ) = (i : ℝ) := by
      have hnR : (n : ℝ) + 1 = 4 * (i : ℝ) := by exact_mod_cast hn4
      rw [hnR]; ring
    rw [this, Nat.floor_natCast]
  have hfl3 : ⌊((n : ℝ) + 1) * (1 - 1 / 4 : ℝ)⌋₊ = 3 * i := by
    have hn4 : (4 * i - 1 + 1 : ℕ) = 4 * i := by omega
    have : ((n : ℝ) + 1) * (1 - 1 / 4 : ℝ) = ((3 * i : ℕ) : ℝ) := by
      have hnR : (n : ℝ) + 1 = 4 * (i : ℝ) := by exact_mod_cast hn4
      rw [hnR]; push_cast; ring
    rw [this, Nat.floor_natCast]
  rw [hfl1, hfl3, seqOrderStatistic_of_mem _ ⟨hi, by omega⟩,
    seqOrderStatistic_of_mem _ ⟨hi, by omega⟩,
    seqOrderStatistic_of_mem _ ⟨by omega, by omega⟩,
    seqOrderStatistic_of_mem _ ⟨by omega, by omega⟩]
  have hfin : (fun j : Fin n ↦ finToSeq (fun k : Fin n ↦ X k ω) j) = fun j : Fin n ↦ X j ω :=
    funext fun j ↦ dite_eq_left j.isLt
  rw [hfin]

/-- Section 3 (Exponential quartile fence variance):
for `i ≥ 1` and `n = 4i - 1` i.i.d. unit exponential observations `X`, the empirical right quartile
fence `R_{4i-1}(X, 1/4)` has exact variance
`16 * ψ^{(1)}(i) - ψ^{(1)}(4i) - 15 * ψ^{(1)}(3i)`. -/
theorem empiricalRightFence_expMeasure_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure (1 : ℝ)) P) {i : ℕ} (hi : 1 ≤ i) :
    let n := 4 * i - 1
    Var[fun ω ↦ empiricalRightFence (fun j ↦ X j ω) n (1 / 4); P] =
      16 * Real.polygamma 1 (i : ℝ) - Real.polygamma 1 ((4 * i : ℕ) : ℝ) -
        15 * Real.polygamma 1 ((3 * i : ℕ) : ℝ) := by
  intro n
  have hl := hasLaw_empiricalRightFence_expMeasure_iid hindep hlaw hi
  let _ : IsProbabilityMeasure (betaMeasure (3 * i : ℝ) (i : ℝ)) :=
    isProbabilityMeasureBeta (by positivity) (by positivity)
  let _ : IsProbabilityMeasure (betaMeasure (i : ℝ) (2 * i : ℝ)) :=
    isProbabilityMeasureBeta (by positivity) (by positivity)
  have hst1 := stats_neg_log_betaMeasure_nat (a := (3 * i : ℝ)) (by positivity) hi
  have hst2_raw := stats_neg_log_betaMeasure_nat (a := (i : ℝ)) (by positivity) (b := 2 * i)
    (by omega)
  have hcast : ((2 * i : ℕ) : ℝ) = (2 * i : ℝ) := by push_cast; rfl
  rw [hcast] at hst2_raw
  let P_beta := (betaMeasure (3 * i : ℝ) (i : ℝ)).prod (betaMeasure (i : ℝ) (2 * i : ℝ))
  have hm_prod : Measurable (fun z : ℝ × ℝ ↦ 4 * (-Real.log z.2) + (-Real.log z.1)) := by fun_prop
  have hl_ord : HasLaw (fun z : ℝ × ℝ ↦ (-Real.log z.1) + 4 * (-Real.log z.2))
      (P_beta.map (fun z ↦ 4 * (-Real.log z.2) + (-Real.log z.1))) P_beta := by
    refine ⟨by fun_prop, ?_⟩
    congr 1; ext z; ring
  rw [hl.variance_eq, ← hl_ord.variance_eq,
    variance_add_prod hst1.1 (hst2_raw.1.const_mul 4), variance_const_mul, hst1.2.2,
    hst2_raw.2.2]
  have hsum_Ico1 :
      (∑ r ∈ Finset.range (2 * i), 1 / ((i : ℝ) + r) ^ 2) =
        ∑ k ∈ Finset.Ico i (3 * i), ((k : ℝ) ^ 2)⁻¹ := by
    have hIco : Finset.Ico i (3 * i) = Finset.image (i + ·) (Finset.range (2 * i)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun hk ↦ ⟨k - i, by omega, by omega⟩, fun ⟨r, hr, h⟩ ↦ by omega⟩
    rw [hIco, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [one_div, Nat.cast_add]
  have hsum_Ico2 :
      (∑ r ∈ Finset.range i, 1 / ((3 * i : ℝ) + r) ^ 2) =
        ∑ k ∈ Finset.Ico (3 * i) (4 * i), ((k : ℝ) ^ 2)⁻¹ := by
    have hIco : Finset.Ico (3 * i) (4 * i) = Finset.image (3 * i + ·) (Finset.range i) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun hk ↦ ⟨k - 3 * i, by omega, by omega⟩, fun ⟨r, hr, h⟩ ↦ by omega⟩
    rw [hIco, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_div]
    congr 1
    push_cast
    ring
  rw [hsum_Ico1, hsum_Ico2,
    ← polygamma_one_sub_polygamma_one hi (by omega : i ≤ 3 * i),
    ← polygamma_one_sub_polygamma_one (by omega : 1 ≤ 3 * i) (by omega : 3 * i ≤ 4 * i)]
  push_cast
  ring

/-- Section 3 (Exponential empirical right fence mean): exact expectation
`E[R_{4i-1}(X, 1/4)] = 4 * ∑_{k=i}^{3i-1} 1/k + ∑_{k=3i}^{4i-1} 1/k`, which converges to
`4 * log 3 + log (4/3) = log 108 = R(Exp(1), 1/4)` as `i → ∞`. -/
theorem empiricalRightFence_expMeasure_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure (1 : ℝ)) P) {i : ℕ} (hi : 1 ≤ i) :
    let n := 4 * i - 1
    ∫ ω, empiricalRightFence (fun j ↦ X j ω) n (1 / 4) ∂P =
      4 * (∑ k ∈ Finset.Ico i (3 * i), ((k : ℝ)⁻¹)) +
        ∑ k ∈ Finset.Ico (3 * i) (4 * i), ((k : ℝ)⁻¹) := by
  intro n
  have hl := hasLaw_empiricalRightFence_expMeasure_iid hindep hlaw hi
  let _ : IsProbabilityMeasure (betaMeasure (3 * i : ℝ) (i : ℝ)) :=
    isProbabilityMeasureBeta (by positivity) (by positivity)
  let _ : IsProbabilityMeasure (betaMeasure (i : ℝ) (2 * i : ℝ)) :=
    isProbabilityMeasureBeta (by positivity) (by positivity)
  have hst1 := stats_neg_log_betaMeasure_nat (a := (3 * i : ℝ)) (by positivity) hi
  have hst2_raw := stats_neg_log_betaMeasure_nat (a := (i : ℝ)) (by positivity) (b := 2 * i)
    (by omega)
  have hcast : ((2 * i : ℕ) : ℝ) = (2 * i : ℝ) := by push_cast; rfl
  rw [hcast] at hst2_raw
  let P_beta := (betaMeasure (3 * i : ℝ) (i : ℝ)).prod (betaMeasure (i : ℝ) (2 * i : ℝ))
  have hm_prod : Measurable (fun z : ℝ × ℝ ↦ 4 * (-Real.log z.2) + (-Real.log z.1)) := by fun_prop
  have hl_id : HasLaw (fun z : ℝ × ℝ ↦ 4 * (-Real.log z.2) + (-Real.log z.1))
      (P_beta.map (fun z ↦ 4 * (-Real.log z.2) + (-Real.log z.1))) P_beta :=
    ⟨hm_prod.aemeasurable, rfl⟩
  rw [hl.integral_eq, ← hl_id.integral_eq]
  have hint2 : Integrable (fun z : ℝ × ℝ ↦ 4 * (-Real.log z.2)) P_beta :=
    ((hst2_raw.1.integrable one_le_two).comp_snd _).const_mul 4
  have hint1 : Integrable (fun z : ℝ × ℝ ↦ -Real.log z.1) P_beta :=
    (hst1.1.integrable one_le_two).comp_fst _
  have hm_log : Measurable (fun t : ℝ ↦ -Real.log t) := Real.measurable_log.neg
  have hi2 : ∫ z : ℝ × ℝ, -Real.log z.2 ∂P_beta =
      ∫ t, -Real.log t ∂betaMeasure (i : ℝ) (2 * i : ℝ) := by
    have h := (measurePreserving_snd (μ := betaMeasure (3 * i : ℝ) (i : ℝ))
      (ν := betaMeasure (i : ℝ) (2 * i : ℝ))).hasLaw.integral_comp hm_log.aestronglyMeasurable
    simpa [Function.comp_def] using h
  have hi1 : ∫ z : ℝ × ℝ, -Real.log z.1 ∂P_beta =
      ∫ t, -Real.log t ∂betaMeasure (3 * i : ℝ) (i : ℝ) := by
    have h := (measurePreserving_fst (μ := betaMeasure (3 * i : ℝ) (i : ℝ))
      (ν := betaMeasure (i : ℝ) (2 * i : ℝ))).hasLaw.integral_comp hm_log.aestronglyMeasurable
    simpa [Function.comp_def] using h
  rw [integral_add hint2 hint1, integral_const_mul, hi2, hi1, hst2_raw.2.1, hst1.2.1]
  have hsum_Ico1 :
      (∑ r ∈ Finset.range (2 * i), 1 / ((i : ℝ) + r)) =
        ∑ k ∈ Finset.Ico i (3 * i), (k : ℝ)⁻¹ := by
    have hIco : Finset.Ico i (3 * i) = Finset.image (i + ·) (Finset.range (2 * i)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun hk ↦ ⟨k - i, by omega, by omega⟩, fun ⟨r, hr, h⟩ ↦ by omega⟩
    rw [hIco, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [one_div, Nat.cast_add]
  have hsum_Ico2 :
      (∑ r ∈ Finset.range i, 1 / ((3 * i : ℝ) + r)) =
        ∑ k ∈ Finset.Ico (3 * i) (4 * i), (k : ℝ)⁻¹ := by
    have hIco : Finset.Ico (3 * i) (4 * i) = Finset.image (3 * i + ·) (Finset.range i) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun hk ↦ ⟨k - 3 * i, by omega, by omega⟩, fun ⟨r, hr, h⟩ ↦ by omega⟩
    rw [hIco, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_div]
    congr 1
    push_cast
    ring
  rw [hsum_Ico1, hsum_Ico2]

/-- Section 3 (Exponential empirical right fence limit): both the expectation
`E[R_{4i-1}(X, 1/4)] → log 108 = R(Exp(1), 1/4)` and the variance
`Var(R_{4i-1}(X, 1/4)) = 16 ψ^{(1)}(i) - ψ^{(1)}(4i) - 15 ψ^{(1)}(3i) → 0` as `i → ∞`. -/
theorem tendsto_empiricalRightFence_expMeasure_expectation_and_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (expMeasure (1 : ℝ)) P) :
    Tendsto (fun i : ℕ ↦
      if 1 ≤ i then
        ∫ ω, empiricalRightFence (fun j ↦ X j ω) (4 * i - 1) (1 / 4) ∂P
      else 0) atTop (𝓝 (Real.log 108)) ∧
    Tendsto (fun i : ℕ ↦
      16 * Real.polygamma 1 (i : ℝ) - Real.polygamma 1 ((4 * i : ℕ) : ℝ) -
        15 * Real.polygamma 1 ((3 * i : ℕ) : ℝ)) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · have hsum_hi_eq : ∀ {a b : ℕ}, a ≤ b →
        ∑ k ∈ Finset.Ico a b, ((k + 1 : ℕ) : ℝ)⁻¹ + (a : ℝ)⁻¹ =
          (∑ k ∈ Finset.Ico a b, (k : ℝ)⁻¹) + (b : ℝ)⁻¹ := by
      intro a b hab
      induction hab with
      | refl => simp
      | @step b hle ih =>
        rw [Finset.sum_Ico_succ_top hle, Finset.sum_Ico_succ_top hle, Nat.cast_succ]
        linarith
    have hIco_bound : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
        Real.log ((b : ℝ) / (a : ℝ)) ≤ ∑ k ∈ Finset.Ico a b, (k : ℝ)⁻¹ ∧
          ∑ k ∈ Finset.Ico a b, (k : ℝ)⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) + (a : ℝ)⁻¹ := by
      intro a b ha hab
      have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
      have hlo : ∀ k ∈ Finset.Ico a b,
          Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (k : ℝ)⁻¹ := fun k hk ↦ by
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (le_trans ha (Finset.mem_Ico.mp hk).1)
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
        push_cast; field_simp [hkpos.ne']; ring
      have hhi : ∀ k ∈ Finset.Ico a b,
          ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := fun k hk ↦ by
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (le_trans ha (Finset.mem_Ico.mp hk).1)
        have hpos : 0 < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hpos
        rw [← neg_le_neg_iff, ← Real.log_inv, inv_div] at hlog
        have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
        linarith
      have htel : ∑ k ∈ Finset.Ico a b, Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
          Real.log ((b : ℝ) / (a : ℝ)) := by
        have hdiff : ∀ k ∈ Finset.Ico a b,
            Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
              Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := fun k hk ↦ by
          have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (le_trans ha (Finset.mem_Ico.mp hk).1)
          exact Real.log_div (by positivity) hkpos.ne'
        rw [Finset.sum_congr rfl hdiff, Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) hab,
          Real.log_div (Nat.cast_pos.mpr (le_trans ha hab)).ne' haR.ne']
      refine ⟨htel ▸ Finset.sum_le_sum hlo, ?_⟩
      have hle_sum : ∑ k ∈ Finset.Ico a b, ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
        htel ▸ Finset.sum_le_sum hhi
      have hsum_hi := hsum_hi_eq hab
      have hb_nn : 0 ≤ (b : ℝ)⁻¹ := by positivity
      linarith
    have hval : 4 * Real.log 3 + Real.log (4 / 3) = Real.log 108 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
        ← Real.log_mul (by positivity) (by positivity)]
      congr 1; norm_num
    have hlo : Tendsto (fun i : ℕ ↦
        if 1 ≤ i then 4 * Real.log 3 + Real.log (4 / 3) else 0) atTop (𝓝 (Real.log 108)) := by
      rw [hval]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 1] with i hi; simp [hi])
    have hhi : Tendsto (fun i : ℕ ↦
        if 1 ≤ i then
          4 * (Real.log 3 + (i : ℝ)⁻¹) + (Real.log (4 / 3) + ((3 * i : ℕ) : ℝ)⁻¹)
        else 0) atTop (𝓝 (Real.log 108)) := by
      have hlim : Tendsto (fun i : ℕ ↦
          4 * (Real.log 3 + (i : ℝ)⁻¹) + (Real.log (4 / 3) + ((3 * i : ℕ) : ℝ)⁻¹))
          atTop (𝓝 (Real.log 108)) := by
        have hi1 : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hi3 : Tendsto (fun i : ℕ ↦ ((3 * i : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).congr
              fun i ↦ by push_cast; rfl)
        have htot := ((tendsto_const_nhds (x := Real.log 3)).add hi1).const_mul 4 |>.add
          ((tendsto_const_nhds (x := Real.log (4 / 3))).add hi3)
        convert htot using 2
        rw [← hval]
        ring
      exact hlim.congr' (by
        filter_upwards [eventually_ge_atTop 1] with i hi; simp [hi])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with i hi
      rw [ite_eq_left hi, ite_eq_left hi,
        empiricalRightFence_expMeasure_expectation hindep hlaw hi]
      have hb1 := hIco_bound hi (by omega : i ≤ 3 * i)
      have hb2 := hIco_bound (by omega : 1 ≤ 3 * i) (by omega : 3 * i ≤ 4 * i)
      have hr1 : ((3 * i : ℕ) : ℝ) / (i : ℝ) = 3 := by
        push_cast; field_simp [(Nat.cast_pos.mpr hi).ne']
      have hr2 : ((4 * i : ℕ) : ℝ) / ((3 * i : ℕ) : ℝ) = 4 / 3 := by
        push_cast; field_simp [(Nat.cast_pos.mpr hi).ne']
      rw [hr1] at hb1; rw [hr2] at hb2
      linarith [hb1.1, hb2.1]
    · filter_upwards [eventually_ge_atTop 1] with i hi
      rw [ite_eq_left hi, ite_eq_left hi,
        empiricalRightFence_expMeasure_expectation hindep hlaw hi]
      have hb1 := hIco_bound hi (by omega : i ≤ 3 * i)
      have hb2 := hIco_bound (by omega : 1 ≤ 3 * i) (by omega : 3 * i ≤ 4 * i)
      have hr1 : ((3 * i : ℕ) : ℝ) / (i : ℝ) = 3 := by
        push_cast; field_simp [(Nat.cast_pos.mpr hi).ne']
      have hr2 : ((4 * i : ℕ) : ℝ) / ((3 * i : ℕ) : ℝ) = 4 / 3 := by
        push_cast; field_simp [(Nat.cast_pos.mpr hi).ne']
      rw [hr1] at hb1; rw [hr2] at hb2
      linarith [hb1.2, hb2.2]
  · have h1 : Tendsto (fun i : ℕ ↦ Real.polygamma 1 (i : ℝ)) atTop (𝓝 0) :=
      (tendsto_polygamma_one_atTop (c := 1) le_rfl).congr fun i ↦ by rw [one_mul]
    have h4 := tendsto_polygamma_one_atTop (c := 4) (by norm_num)
    have h3 := tendsto_polygamma_one_atTop (c := 3) (by norm_num)
    simpa using ((h1.const_mul 16).sub h4).sub (h3.const_mul 15)

end ExponentialCase

section GeneralizedParetoCase

/-- Theoretical $p$-left fence for `generalizedParetoMeasure s ξ` (`s > 0`, `ξ ≠ 0`). -/
theorem leftFence_generalizedParetoMeasure {s ξ p : ℝ} (hs : 0 < s) (hξ : ξ ≠ 0)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftFence (generalizedParetoMeasure s ξ) p =
      (s / ξ) * ((1 - p) ^ (-ξ) / p - 1 + p ^ (-ξ) - p ^ (-ξ - 1)) := by
  rw [leftFence_def,
    quantile_generalizedParetoMeasure_of_shape_ne_zero hs hξ ⟨hp0, by linarith⟩,
    quantile_generalizedParetoMeasure_of_shape_ne_zero hs hξ ⟨by linarith, by linarith⟩,
    sub_sub_cancel]
  have hpow : p ^ (-ξ - 1) = p ^ (-ξ) / p := by
    rw [Real.rpow_sub hp0, Real.rpow_one]
  rw [hpow]
  field_simp [hξ, hp0.ne']
  ring

/-- Theoretical $p$-right fence for `generalizedParetoMeasure s ξ` (`s > 0`, `ξ ≠ 0`). -/
theorem rightFence_generalizedParetoMeasure {s ξ p : ℝ} (hs : 0 < s) (hξ : ξ ≠ 0)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightFence (generalizedParetoMeasure s ξ) p =
      (s / ξ) * (((1 - p) / p) * (1 - (1 - p) ^ (-ξ)) - (1 - p ^ (-ξ)) / p) := by
  rw [rightFence_def,
    quantile_generalizedParetoMeasure_of_shape_ne_zero hs hξ ⟨hp0, by linarith⟩,
    quantile_generalizedParetoMeasure_of_shape_ne_zero hs hξ ⟨by linarith, by linarith⟩,
    sub_sub_cancel]
  field_simp [hξ, hp0.ne']
  ring

/-- Section 3 (GPD, `ξ > 0`), left (repaired with nonpositivity condition `L ≤ 0` on the left fence,
since for `p` near `1/2` the left fence is positive and `p_{L,p} > 0`; see `README.md`):
for `s > 0`, `ξ > 0`, `p ∈ (0, 1/2]`,
`leftOutsideProb (generalizedParetoMeasure s ξ) p =
  1 - (1 + ((1 - p)^{-ξ} / p - 1 + p^{-ξ} - p^{-ξ-1}))^{-1/ξ}` when the fence is positive, and `0`
otherwise. In particular, at `p = 1/4`, `leftOutsideProb (generalizedParetoMeasure s ξ) (1/4) = 0`.
-/
theorem leftOutsideProb_generalizedParetoMeasure_of_pos {s ξ p : ℝ} (hs : 0 < s) (hξ : 0 < ξ)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (generalizedParetoMeasure s ξ) p =
      if 0 < (1 - p) ^ (-ξ) / p - 1 + p ^ (-ξ) - p ^ (-ξ - 1) then
        1 - ((1 - p) ^ (-ξ) / p + p ^ (-ξ) - p ^ (-ξ - 1)) ^ (-1 / ξ)
      else 0 := by
  have : IsProbabilityMeasure (generalizedParetoMeasure s ξ) :=
    isProbabilityMeasure_generalizedParetoMeasure hs ξ
  have hcont : Continuous (cdf (generalizedParetoMeasure s ξ)) :=
    continuous_cdf_generalizedParetoMeasure hs ξ
  rw [leftOutsideProb_eq_cdf_of_continuous_cdf _ hcont,
    leftFence_generalizedParetoMeasure hs hξ.ne' hp0 hp1,
    cdf_generalizedParetoMeasure_eq hs ξ]
  have harg : 1 + ξ * ((s / ξ) * ((1 - p) ^ (-ξ) / p - 1 + p ^ (-ξ) - p ^ (-ξ - 1))) / s =
      (1 - p) ^ (-ξ) / p + p ^ (-ξ) - p ^ (-ξ - 1) := by
    field_simp [hs.ne', hξ.ne']; ring
  by_cases hcond : 0 < (1 - p) ^ (-ξ) / p - 1 + p ^ (-ξ) - p ^ (-ξ - 1)
  · have hpos : 0 < (s / ξ) * ((1 - p) ^ (-ξ) / p - 1 + p ^ (-ξ) - p ^ (-ξ - 1)) :=
      mul_pos (div_pos hs hξ) hcond
    have hw : 0 < 1 + ξ * ((s / ξ) * ((1 - p) ^ (-ξ) / p - 1 + p ^ (-ξ) - p ^ (-ξ - 1))) / s := by
      linarith [harg]
    rw [ite_eq_right (not_le.mpr hpos), ite_eq_right hξ.ne', ite_eq_left hw, harg,
      ite_eq_left hcond]
  · have hle : (s / ξ) * ((1 - p) ^ (-ξ) / p - 1 + p ^ (-ξ) - p ^ (-ξ - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_pos hs hξ).le (not_lt.mp hcond)
    rw [ite_eq_left hle, ite_eq_right hcond]

/-- Section 3 (GPD, `ξ > 0`), quartile left specialization: for all `s > 0` and `ξ > 0`,
`leftOutsideProb (generalizedParetoMeasure s ξ) (1 / 4) = 0`. -/
theorem leftOutsideProb_generalizedParetoMeasure_quarter {s ξ : ℝ} (hs : 0 < s) (hξ : 0 < ξ) :
    leftOutsideProb (generalizedParetoMeasure s ξ) (1 / 4) = 0 := by
  rw [leftOutsideProb_generalizedParetoMeasure_of_pos hs hξ (by norm_num) (by norm_num),
    ite_eq_right]
  intro hlt
  exfalso
  have hpow1 : (1 - (1 / 4 : ℝ)) ^ (-ξ) = (4 / 3 : ℝ) ^ ξ := by
    rw [show (1 - (1 / 4 : ℝ)) = (3 / 4 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.inv_rpow (by norm_num)]
    norm_num
  have hpow2 : (1 / 4 : ℝ) ^ (-ξ) = (4 : ℝ) ^ ξ := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
    norm_num
  have hpow3 : (1 / 4 : ℝ) ^ (-ξ - 1) = 4 * (4 : ℝ) ^ ξ := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, hpow2]
    ring
  rw [hpow1, hpow2, hpow3] at hlt
  have hamgm : (4 / 3 : ℝ) ^ ξ ≤ (3 / 4 : ℝ) * (4 : ℝ) ^ ξ + (1 / 4 : ℝ) := by
    have h64 : (4 / 3 : ℝ) ≤ (4 : ℝ) ^ (3 / 4 : ℝ) := by
      have hlt_pow : ((4 / 3 : ℝ) ^ (4 : ℕ)) ≤ ((4 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((4 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 4 ≠ 0)).mp hlt_pow
    have h1 : (4 / 3 : ℝ) ^ ξ ≤ (4 : ℝ) ^ (3 / 4 * ξ) := by
      rw [Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow (by norm_num) h64 hξ.le
    have hyoung : (4 : ℝ) ^ (3 / 4 * ξ) = ((4 : ℝ) ^ ξ) ^ (3 / 4 : ℝ) * (1 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.one_rpow, mul_one, ← Real.rpow_mul (by norm_num), mul_comm ξ (3 / 4)]
    have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 3 / 4) (w₂ := 1 / 4)
      (p₁ := (4 : ℝ) ^ ξ) (p₂ := 1) (by norm_num) (by norm_num) (by positivity) (by norm_num)
      (by norm_num)
    rw [hyoung] at h1
    exact h1.trans (hgm.trans_eq (by ring))
  linarith

/-- Section 3 (GPD, `ξ > 0`), right: for `s > 0`, `ξ > 0`, `p ∈ (0, 1/2]`,
`rightOutsideProb (generalizedParetoMeasure s ξ) p =
  (p ^ (-ξ) / p + (1 - 1 / p) * (1 - p) ^ (-ξ)) ^ (-1 / ξ)`. -/
theorem rightOutsideProb_generalizedParetoMeasure_of_pos {s ξ p : ℝ} (hs : 0 < s) (hξ : 0 < ξ)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (generalizedParetoMeasure s ξ) p =
      (p ^ (-ξ) / p + (1 - 1 / p) * (1 - p) ^ (-ξ)) ^ (-1 / ξ) := by
  have : IsProbabilityMeasure (generalizedParetoMeasure s ξ) :=
    isProbabilityMeasure_generalizedParetoMeasure hs ξ
  have h1p_pos : 0 < 1 - p := by linarith
  have hpow_le : (1 - p) ^ (-ξ) ≤ p ^ (-ξ) := by
    rw [Real.rpow_neg h1p_pos.le, Real.rpow_neg hp0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hp0 ξ)
      (Real.rpow_le_rpow hp0.le (by linarith) hξ.le)
  have h1_lt_p : 1 < p ^ (-ξ) := by
    rw [Real.rpow_neg hp0.le, ← Real.inv_rpow hp0.le]
    exact Real.one_lt_rpow ((one_lt_inv₀ hp0).mpr (by linarith)) hξ
  have hr_pos : 0 < rightFence (generalizedParetoMeasure s ξ) p := by
    rw [rightFence_generalizedParetoMeasure hs hξ.ne' hp0 hp1]
    have hbr : ((1 - p) / p) * (1 - (1 - p) ^ (-ξ)) - (1 - p ^ (-ξ)) / p =
        (p ^ (-ξ) - 1) + ((1 - p) / p) * (p ^ (-ξ) - (1 - p) ^ (-ξ)) := by
      field_simp [hp0.ne']; ring
    rw [hbr]
    have hnn : 0 ≤ ((1 - p) / p) * (p ^ (-ξ) - (1 - p) ^ (-ξ)) :=
      mul_nonneg (div_nonneg h1p_pos.le hp0.le) (sub_nonneg.mpr hpow_le)
    exact mul_pos (div_pos hs hξ) (by linarith)
  have harg : 1 + ξ * rightFence (generalizedParetoMeasure s ξ) p / s =
      p ^ (-ξ) / p + (1 - 1 / p) * (1 - p) ^ (-ξ) := by
    rw [rightFence_generalizedParetoMeasure hs hξ.ne' hp0 hp1]
    field_simp [hs.ne', hξ.ne', hp0.ne']
    ring
  have hw : 0 < 1 + ξ * rightFence (generalizedParetoMeasure s ξ) p / s := by
    have hr_nn : 0 ≤ ξ * rightFence (generalizedParetoMeasure s ξ) p / s :=
      div_nonneg (mul_nonneg hξ.le hr_pos.le) hs.le
    linarith
  rw [rightOutsideProb_eq_one_sub_cdf, cdf_generalizedParetoMeasure_eq hs ξ,
    ite_eq_right (not_le.mpr hr_pos), ite_eq_right hξ.ne', ite_eq_left hw, harg]
  ring

/-- Section 3 (GPD, `ξ > 0`), Pareto quartile formula (Eq. (20)):
for `s > 0` and `α > 0`,
`rightOutsideProb (generalizedParetoMeasure s α⁻¹) (1 / 4) = 3 / (4 * (4 * 3 ^ (1 / α) - 3) ^ α)`.
-/
theorem rightOutsideProb_generalizedParetoMeasure_quarter {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    rightOutsideProb (generalizedParetoMeasure s α⁻¹) (1 / 4) =
      3 / (4 * (4 * (3 : ℝ) ^ (1 / α) - 3) ^ α) := by
  rw [rightOutsideProb_generalizedParetoMeasure_of_pos hs (inv_pos.mpr hα) (by norm_num)
    (by norm_num)]
  have hpow1 : (1 / 4 : ℝ) ^ (-α⁻¹) = (4 : ℝ) ^ (1 / α) := by
    rw [← one_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    norm_num
  have hpow2 : (1 - (1 / 4 : ℝ)) ^ (-α⁻¹) = (4 / 3 : ℝ) ^ (1 / α) := by
    rw [show (1 - (1 / 4 : ℝ)) = (3 / 4 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.inv_rpow (by norm_num), ← one_div]
    norm_num
  have hbase : (1 / 4 : ℝ) ^ (-α⁻¹) / (1 / 4) +
      (1 - 1 / (1 / 4)) * (1 - (1 / 4 : ℝ)) ^ (-α⁻¹) =
      (4 / 3 : ℝ) ^ (1 / α) * (4 * (3 : ℝ) ^ (1 / α) - 3) := by
    rw [hpow1, hpow2]
    have h4 : (4 : ℝ) ^ (1 / α) = (4 / 3 : ℝ) ^ (1 / α) * (3 : ℝ) ^ (1 / α) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; norm_num
    rw [h4]
    ring
  have h3pow : (3 : ℝ) < 4 * (3 : ℝ) ^ (1 / α) := by
    have hge : 1 < (3 : ℝ) ^ (1 / α) := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hα)
    linarith
  have hexp : -1 / α⁻¹ = -α := by field_simp [hα.ne']
  rw [hbase, hexp, Real.mul_rpow (by positivity) (sub_pos.mpr h3pow).le,
    ← Real.rpow_mul (by positivity),
    show (1 / α) * (-α) = -1 by field_simp [hα.ne'], Real.rpow_neg_one, inv_div,
    Real.rpow_neg (sub_pos.mpr h3pow).le]
  ring

/-- Section 3 (GPD, `ξ < 0`), left (repaired with fence positivity guard `L > 0`, since e.g. for
`ξ = -1, p = 1/4` the left fence is `-5/4 < 0` and `p_{L,1/4} = 0`; see `README.md`):
for `s > 0`, `ξ < 0`, `p ∈ (0, 1/2]`,
`leftOutsideProb (generalizedParetoMeasure s ξ) p =
  if (1 - p) ^ (-ξ) / p - 1 + p ^ (-ξ) - p ^ (-ξ - 1) < 0 then
    1 - ((1 - p) ^ (-ξ) / p + p ^ (-ξ) - p ^ (-ξ - 1)) ^ (-1 / ξ)
  else 0`. -/
theorem leftOutsideProb_generalizedParetoMeasure_of_neg {s ξ p : ℝ} (hs : 0 < s) (hξ : ξ < 0)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (generalizedParetoMeasure s ξ) p =
      if (1 - p) ^ (-ξ) / p - 1 + p ^ (-ξ) - p ^ (-ξ - 1) < 0 then
        1 - ((1 - p) ^ (-ξ) / p + p ^ (-ξ) - p ^ (-ξ - 1)) ^ (-1 / ξ)
      else 0 := by
  have : IsProbabilityMeasure (generalizedParetoMeasure s ξ) :=
    isProbabilityMeasure_generalizedParetoMeasure hs ξ
  have hcont : Continuous (cdf (generalizedParetoMeasure s ξ)) :=
    continuous_cdf_generalizedParetoMeasure hs ξ
  have hsξ_neg : s / ξ < 0 := div_neg_of_pos_of_neg hs hξ
  have hupper : 0 < 1 + ξ * leftFence (generalizedParetoMeasure s ξ) p / s := by
    have hle := leftFence_le_quantile (generalizedParetoMeasure s ξ) hp0 hp1
    rw [quantile_generalizedParetoMeasure_of_shape_ne_zero hs hξ.ne ⟨hp0, by linarith⟩] at hle
    have hmul := mul_le_mul_of_nonpos_left hle hξ.le
    have h1 : ξ * (s * ((1 - p) ^ (-ξ) - 1) / ξ) = s * ((1 - p) ^ (-ξ) - 1) := by
      field_simp [hξ.ne]
    rw [h1] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul hs.le
    rw [mul_div_cancel_left₀ _ hs.ne'] at hdiv
    have h1p : 0 < (1 - p) ^ (-ξ) := Real.rpow_pos_of_pos (by linarith) _
    linarith
  have harg : 1 + ξ * leftFence (generalizedParetoMeasure s ξ) p / s =
      (1 - p) ^ (-ξ) / p + p ^ (-ξ) - p ^ (-ξ - 1) := by
    rw [leftFence_generalizedParetoMeasure hs hξ.ne hp0 hp1]
    field_simp [hs.ne', hξ.ne]
    ring
  rw [leftOutsideProb_eq_cdf_of_continuous_cdf _ hcont, cdf_generalizedParetoMeasure_eq hs ξ]
  rw [ite_eq_right hξ.ne, ite_eq_left hupper, harg,
    leftFence_generalizedParetoMeasure hs hξ.ne hp0 hp1]
  by_cases hcond : (1 - p) ^ (-ξ) / p - 1 + p ^ (-ξ) - p ^ (-ξ - 1) < 0
  · have hpos : 0 < (s / ξ) * ((1 - p) ^ (-ξ) / p - 1 + p ^ (-ξ) - p ^ (-ξ - 1)) :=
      mul_pos_of_neg_of_neg hsξ_neg hcond
    rw [ite_eq_right (not_le.mpr hpos), ite_eq_left hcond]
  · have hle : (s / ξ) * ((1 - p) ^ (-ξ) / p - 1 + p ^ (-ξ) - p ^ (-ξ - 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hsξ_neg.le (not_lt.mp hcond)
    rw [ite_eq_left hle, ite_eq_right hcond]

/-- Section 3 (GPD, `ξ < 0`), right: for `s > 0`, `ξ < 0`, `p ∈ (0, 1/2]`,
`rightOutsideProb (generalizedParetoMeasure s ξ) p` equals
`(p ^ (-ξ) / p + (1 - 1 / p) * (1 - p) ^ (-ξ)) ^ (-1 / ξ)` when the upper-endpoint factor is
positive, and `0` otherwise. -/
theorem rightOutsideProb_generalizedParetoMeasure_of_neg {s ξ p : ℝ} (hs : 0 < s) (hξ : ξ < 0)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (generalizedParetoMeasure s ξ) p =
      if 0 < p ^ (-ξ) / p + (1 - 1 / p) * (1 - p) ^ (-ξ) then
        (p ^ (-ξ) / p + (1 - 1 / p) * (1 - p) ^ (-ξ)) ^ (-1 / ξ)
      else 0 := by
  have : IsProbabilityMeasure (generalizedParetoMeasure s ξ) :=
    isProbabilityMeasure_generalizedParetoMeasure hs ξ
  have h1p_lt1 : 1 - p < 1 := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hr_pos : 0 < rightFence (generalizedParetoMeasure s ξ) p := by
    have hq_pos : 0 < (generalizedParetoMeasure s ξ).quantile (1 - p) := by
      rw [quantile_generalizedParetoMeasure_of_shape_ne_zero hs hξ.ne ⟨h1p_pos, by linarith⟩,
        show 1 - (1 - p) = p by ring]
      have hp_pow : p ^ (-ξ) < 1 := Real.rpow_lt_one hp0.le (by linarith) (neg_pos.mpr hξ)
      exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hs (by linarith)) hξ
    exact hq_pos.trans_le (quantile_le_rightFence _ hp0 hp1)
  have harg : 1 + ξ * rightFence (generalizedParetoMeasure s ξ) p / s =
      p ^ (-ξ) / p + (1 - 1 / p) * (1 - p) ^ (-ξ) := by
    rw [rightFence_generalizedParetoMeasure hs hξ.ne hp0 hp1]
    field_simp [hs.ne', hξ.ne, hp0.ne']
    ring
  rw [rightOutsideProb_eq_one_sub_cdf, cdf_generalizedParetoMeasure_eq hs ξ,
    ite_eq_right (not_le.mpr hr_pos), ite_eq_right hξ.ne, harg]
  split_ifs with hpos <;> simp

/-- Section 3 (GPD, `ξ < 0`) boundary threshold for `p ∈ (0, 1/2)`:
`0 < p ^ (-ξ) / p + (1 - 1 / p) * (1 - p) ^ (-ξ)` iff `log (1 - p) / log ((1 - p) / p) < ξ`
(extending the paper's strict `<` boundary to `≤` at the endpoint where `rightOutsideProb = 0`). -/
theorem rightOutsideProb_generalizedParetoMeasure_of_neg_threshold {s ξ p : ℝ} (hs : 0 < s)
    (hξ : ξ < 0) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    rightOutsideProb (generalizedParetoMeasure s ξ) p =
      if Real.log (1 - p) / Real.log ((1 - p) / p) < ξ then
        (p ^ (-ξ) / p + (1 - 1 / p) * (1 - p) ^ (-ξ)) ^ (-1 / ξ)
      else 0 := by
  rw [rightOutsideProb_generalizedParetoMeasure_of_neg hs hξ hp0 hp1.le]
  have h1p_pos : 0 < 1 - p := by linarith
  have hratio_gt1 : 1 < (1 - p) / p := (one_lt_div hp0).mpr (by linarith)
  have hlog_pos : 0 < Real.log ((1 - p) / p) := Real.log_pos hratio_gt1
  have hiff : 0 < p ^ (-ξ) / p + (1 - 1 / p) * (1 - p) ^ (-ξ) ↔
      Real.log (1 - p) / Real.log ((1 - p) / p) < ξ := by
    have hmul_p : 0 < p ^ (-ξ) / p + (1 - 1 / p) * (1 - p) ^ (-ξ) ↔
        (1 - p) * (1 - p) ^ (-ξ) < p ^ (-ξ) := by
      have hid : p ^ (-ξ) / p + (1 - 1 / p) * (1 - p) ^ (-ξ) =
          (p ^ (-ξ) - (1 - p) * (1 - p) ^ (-ξ)) / p := by
        field_simp [hp0.ne']; ring
      rw [hid, div_pos_iff_of_pos_right hp0, sub_pos]
    have hpow_comb : (1 - p) * (1 - p) ^ (-ξ) = (1 - p) ^ ((1 : ℝ) + -ξ) := by
      rw [Real.rpow_add h1p_pos, Real.rpow_one]
    have hdiv_rpow : (1 - p) ^ ((1 : ℝ) + -ξ) < p ^ (-ξ) ↔ 1 - p < ((1 - p) / p) ^ ξ := by
      rw [← hpow_comb, Real.div_rpow h1p_pos.le hp0.le, Real.rpow_neg h1p_pos.le,
        Real.rpow_neg hp0.le, ← div_eq_mul_inv (1 - p),
        div_lt_iff₀ (Real.rpow_pos_of_pos h1p_pos ξ),
        mul_comm (p ^ ξ)⁻¹ ((1 - p) ^ ξ), ← div_eq_mul_inv ((1 - p) ^ ξ)]
    have hlog_iff : 1 - p < ((1 - p) / p) ^ ξ ↔
        Real.log (1 - p) < ξ * Real.log ((1 - p) / p) := by
      rw [← Real.log_lt_log_iff h1p_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hratio_gt1) _),
        Real.log_rpow (zero_lt_one.trans hratio_gt1)]
    rw [hmul_p, hpow_comb, hdiv_rpow, hlog_iff, div_lt_iff₀ hlog_pos]
  by_cases hcond : 0 < p ^ (-ξ) / p + (1 - 1 / p) * (1 - p) ^ (-ξ)
  · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
  · rw [ite_eq_right hcond, ite_eq_right (mt hiff.mpr hcond)]

end GeneralizedParetoCase

section ParetoCase

/-- Identification of `paretoMeasure δ α` (`δ, α > 0`) as the location shift of
`generalizedParetoMeasure (δ / α) α⁻¹` by `δ`. -/
theorem paretoMeasure_eq_map_add_generalizedParetoMeasure {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    paretoMeasure δ α = (generalizedParetoMeasure (δ / α) α⁻¹).map (· + δ) := by
  have hs : 0 < δ / α := div_pos hδ hα
  have hξ : α⁻¹ ≠ 0 := inv_ne_zero hα.ne'
  have : IsProbabilityMeasure (paretoMeasure δ α) := isProbabilityMeasure_paretoMeasure hδ hα
  have : IsProbabilityMeasure (generalizedParetoMeasure (δ / α) α⁻¹) :=
    isProbabilityMeasure_generalizedParetoMeasure hs α⁻¹
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_paretoMeasure_eq hδ hα, cdf_eq_real,
    map_measureReal_apply (measurable_add_const δ) measurableSet_Iic]
  have hpre : (fun t : ℝ ↦ t + δ) ⁻¹' Iic x = Iic (x - δ) := by
    ext t; simp [le_sub_iff_add_le]
  rw [hpre, ← cdf_eq_real, cdf_generalizedParetoMeasure_eq hs α⁻¹ (x - δ)]
  rcases lt_trichotomy x δ with hlt | hx_eq | hgt
  · rw [ite_eq_left hlt, ite_eq_left (sub_nonpos.mpr hlt.le)]
  · rw [hx_eq, ite_eq_right (lt_irrefl δ), ite_eq_left (sub_nonpos.mpr le_rfl), div_self hδ.ne',
      Real.one_rpow, sub_self]
  · rw [ite_eq_right hgt.not_gt, ite_eq_right (not_le.mpr (sub_pos.mpr hgt)), ite_eq_right hξ]
    have hw : 1 + α⁻¹ * (x - δ) / (δ / α) = x / δ := by
      field_simp [hα.ne', hδ.ne']; ring
    have hw_pos : 0 < x / δ := div_pos (hδ.trans hgt) hδ
    have hexp : -1 / α⁻¹ = -α := by field_simp [hα.ne']
    rw [hw, ite_eq_left hw_pos, hexp, Real.rpow_neg hw_pos.le, ← Real.inv_rpow hw_pos.le, inv_div]

/-- Section 3 (Pareto), left: `leftOutsideProb (paretoMeasure δ α) p` matches the GPD formula with
shape `ξ = α⁻¹`. -/
theorem leftOutsideProb_paretoMeasure {δ α p : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    leftOutsideProb (paretoMeasure δ α) p =
      if 0 < (1 - p) ^ (-α⁻¹) / p - 1 + p ^ (-α⁻¹) - p ^ (-α⁻¹ - 1) then
        1 - ((1 - p) ^ (-α⁻¹) / p + p ^ (-α⁻¹) - p ^ (-α⁻¹ - 1)) ^ (-α)
      else 0 := by
  have hs : 0 < δ / α := div_pos hδ hα
  have : IsProbabilityMeasure (generalizedParetoMeasure (δ / α) α⁻¹) :=
    isProbabilityMeasure_generalizedParetoMeasure hs α⁻¹
  rw [paretoMeasure_eq_map_add_generalizedParetoMeasure hδ hα,
    leftOutsideProb_map_add_const δ hp0 hp1,
    leftOutsideProb_generalizedParetoMeasure_of_pos hs (inv_pos.mpr hα) hp0 hp1]
  congr 2; field_simp [hα.ne']

/-- Section 3 (Pareto), quartile left specialization:
`leftOutsideProb (paretoMeasure δ α) (1 / 4) = 0`. -/
theorem leftOutsideProb_paretoMeasure_quarter {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    leftOutsideProb (paretoMeasure δ α) (1 / 4) = 0 := by
  have hs : 0 < δ / α := div_pos hδ hα
  have : IsProbabilityMeasure (generalizedParetoMeasure (δ / α) α⁻¹) :=
    isProbabilityMeasure_generalizedParetoMeasure hs α⁻¹
  rw [paretoMeasure_eq_map_add_generalizedParetoMeasure hδ hα,
    leftOutsideProb_map_add_const δ (by norm_num) (by norm_num),
    leftOutsideProb_generalizedParetoMeasure_quarter hs (inv_pos.mpr hα)]

/-- Section 3 (Pareto), right:
`rightOutsideProb (paretoMeasure δ α) p = (p ^ (-α⁻¹) / p + (1 - 1 / p) * (1 - p) ^ (-α⁻¹)) ^ (-α)`.
-/
theorem rightOutsideProb_paretoMeasure {δ α p : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    rightOutsideProb (paretoMeasure δ α) p =
      (p ^ (-α⁻¹) / p + (1 - 1 / p) * (1 - p) ^ (-α⁻¹)) ^ (-α) := by
  have hs : 0 < δ / α := div_pos hδ hα
  have : IsProbabilityMeasure (generalizedParetoMeasure (δ / α) α⁻¹) :=
    isProbabilityMeasure_generalizedParetoMeasure hs α⁻¹
  rw [paretoMeasure_eq_map_add_generalizedParetoMeasure hδ hα,
    rightOutsideProb_map_add_const δ hp0 hp1,
    rightOutsideProb_generalizedParetoMeasure_of_pos hs (inv_pos.mpr hα) hp0 hp1]
  congr 1; field_simp [hα.ne']

/-- Section 3 (Pareto), quartile right formula (Eq. (20)):
`rightOutsideProb (paretoMeasure δ α) (1 / 4) = 3 / (4 * (4 * 3 ^ (1 / α) - 3) ^ α)`. -/
theorem rightOutsideProb_paretoMeasure_quarter {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    rightOutsideProb (paretoMeasure δ α) (1 / 4) =
      3 / (4 * (4 * (3 : ℝ) ^ (1 / α) - 3) ^ α) := by
  have hs : 0 < δ / α := div_pos hδ hα
  have : IsProbabilityMeasure (generalizedParetoMeasure (δ / α) α⁻¹) :=
    isProbabilityMeasure_generalizedParetoMeasure hs α⁻¹
  rw [paretoMeasure_eq_map_add_generalizedParetoMeasure hδ hα,
    rightOutsideProb_map_add_const δ (by norm_num) (by norm_num),
    rightOutsideProb_generalizedParetoMeasure_quarter hs hα]

end ParetoCase

end Papers.arxiv_1902_03810

