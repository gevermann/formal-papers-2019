module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijin Pan, Cunhua Pan, Zhaohui Yang, Ming
   Chen, Jiangzhou Wang, "A Caching Strategy Towards Maximal D2D Assisted Offloading Gain",
   arXiv:1908.00786 (v1), https://arxiv.org/abs/1908.00786. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_1908_00786.Model
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.MeasureTheory.OptimalTransport.RadialConcentration
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Stochastic Geometry Derivations of D2D Offloading Metrics

Planar homogeneous Poisson point process (PPP) derivations of the D2D group association
probability, the Voronoi-cell active user transmitter ratio, the co-channel D2D and underlaid
cellular interference Laplace functionals, and the conditional SIR coverage probability.

## Main declarations

- `Papers.arxiv_1908_00786.voidProb_planarDisk_eq`,
  `Papers.arxiv_1908_00786.voidProb_scaledTrustDisk_toReal`: planar 2D PPP void probabilities.
- `Papers.arxiv_1908_00786.nearestDistPDF`,
  `Papers.arxiv_1908_00786.intervalIntegral_nearestDistPDF`,
  `Papers.arxiv_1908_00786.integral_Ioi_nearestDistPDF`,
  `Papers.arxiv_1908_00786.assocProb_eq_integral`: nearest-UT PDF and association probability.
- `Papers.arxiv_1908_00786.voronoiAreaPDF`,
  `Papers.arxiv_1908_00786.activeRatio_eq_voronoi_integral`: Voronoi area PDF and active ratio.
- `Papers.arxiv_1908_00786.integral_Ioi_exp_neg_mul_exp_neg`,
  `Papers.arxiv_1908_00786.d2dInterference_radial_integral`,
  `Papers.arxiv_1908_00786.bsInterference_radial_integral`,
  `Papers.arxiv_1908_00786.laplaceFunctional_d2dInterference_poissonLaw`,
  `Papers.arxiv_1908_00786.laplaceFunctional_bsInterference_poissonLaw`: fading and PPP PGFLs.
- `Papers.arxiv_1908_00786.condServingDistPDF`,
  `Papers.arxiv_1908_00786.integral_condServingDistPDF`,
  `Papers.arxiv_1908_00786.integral_Ioi_condServingDistPDF`,
  `Papers.arxiv_1908_00786.condSuccessProb_eq_integral`: conditional serving PDF and SIR coverage.
- `Papers.arxiv_1908_00786.errata_condServingDist_upperLimit_counterexample`: counterexample to
  the infinite upper integration limit in the Proof of Proposition 3 (Eq. (26), lines 422–423).

## Source correspondence

Formalizes Section III derivations from `arXiv:1908.00786v1` (`2018_07_18_TMC_Version.tex`,
lines 294–442) under standard Lean axioms:
- Proposition 1 (Eqs. (7)–(13), lines 294–326): `voidProb_scaledTrustDisk_toReal`,
  `nearestDistPDF`, `assocProb_eq_integral`.
- Proposition 2 (Eqs. (14)–(20), lines 336–370): `voronoiAreaPDF`,
  `activeRatio_eq_voronoi_integral`.
- Proposition 3 (Eqs. (21)–(28), lines 374–442): `expMeasure_one_sir_threshold_prob`,
  `integral_Ioi_exp_neg_mul_exp_neg`, `d2dInterference_radial_integral`,
  `laplaceFunctional_d2dInterference_poissonLaw`, `bsInterference_radial_integral`,
  `laplaceFunctional_bsInterference_poissonLaw`, `condServingDistPDF`,
  `condSuccessProb_eq_integral`.

## Formalization notes

In the proof of Proposition 3 (`arXiv:1908.00786v1`, Eq. (26), lines 422–423), the upper limit
of the integral defining `ℙ[R_m > x]` is written as `∞` instead of `R` (the maximum D2D
distance); with upper limit `∞`, `∫_0^∞ f_{R_m}(r) dr > 1` and `∫_R^∞ f_{R_m}(r) dr > 0`, as shown
in `integral_Ioi_condServingDistPDF` and `errata_condServingDist_upperLimit_counterexample`. See
`README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_1908_00786

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

public section

/-! ### Planar 2D PPP Void Probabilities and Group Association Probability -/

private lemma expNeg_ofReal_eq {t : ℝ} (ht : 0 ≤ t) :
    (ENNReal.expNeg (ENNReal.ofReal t) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-t)) := by
  have hcoe : ENNReal.ofReal t = ((Real.toNNReal t : ℝ≥0) : ℝ≥0∞) := rfl
  rw [hcoe, ENNReal.expNeg_coe, Real.coe_toNNReal t ht]; rfl

/-- Intensity measure of an open disk of radius `r ≥ 0` in `ℝ²` under `c • volume` (`c ≥ 0`). -/
theorem planarDisk_measure (x : EuclideanSpace ℝ (Fin 2)) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (ENNReal.ofReal c • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (Metric.ball x r) =
      ENNReal.ofReal (Real.pi * c * r ^ 2) := by
  rw [smul_apply, smul_eq_mul, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_mul hc]; congr 1; ring

/-- Void probability of a planar 2D PPP of intensity `c • volume` on an open disk of radius `r`. -/
theorem voidProb_planarDisk_eq {Ω : Type*} [MeasurableSpace Ω] {P_prob : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_prob N
      (ENNReal.ofReal c • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    P_prob.voidProb N (Metric.ball x r) = ENNReal.ofReal (Real.exp (-Real.pi * c * r ^ 2)) := by
  rw [hN.voidProb_eq measurableSet_ball, planarDisk_measure x hc hr,
    expNeg_ofReal_eq (by positivity)]; congr 2; ring

/-- Void probability of a planar 2D PPP of intensity `c • volume` on a closed disk of radius `r`. -/
theorem voidProb_planarClosedDisk_eq {Ω : Type*} [MeasurableSpace Ω] {P_prob : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_prob N
      (ENNReal.ofReal c • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    P_prob.voidProb N (Metric.closedBall x r) =
      ENNReal.ofReal (Real.exp (-Real.pi * c * r ^ 2)) := by
  rw [hN.voidProb_eq measurableSet_closedBall, smul_apply, smul_eq_mul,
    EuclideanSpace.volume_closedBall_fin_two, ← EuclideanSpace.volume_ball_fin_two x r,
    ← smul_eq_mul, ← smul_apply, planarDisk_measure x hc hr, expNeg_ofReal_eq (by positivity)]
  congr 2; ring

/-- Real-valued planar 2D PPP void probability on the trust-scaled disk of radius
`(B_i / B_m)^{1/α} r` around the origin. -/
theorem voidProb_scaledTrustDisk_toReal {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P_prob : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    (P : SystemParams M) (c : Fin M → ℝ) (i m : Fin M) {r : ℝ} (hc : 0 ≤ c i) (hr : 0 ≤ r)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_prob N
      (ENNReal.ofReal (c i) • (volume : Measure (EuclideanSpace ℝ (Fin 2))))) :
    (P_prob.voidProb N (Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
        ((P.trustBias i / P.trustBias m) ^ ((1 : ℝ) / P.pathLossExp) * r))).toReal =
      Real.exp (-Real.pi * c i *
        (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) * r ^ 2) := by
  have hratio : 0 ≤ P.trustBias i / P.trustBias m :=
    div_nonneg (P.trustBias_pos i).le (P.trustBias_pos m).le
  rw [voidProb_planarDisk_eq hc (mul_nonneg (Real.rpow_nonneg hratio _) hr) hN,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]; congr 1
  rw [mul_pow, ← Real.rpow_natCast ((P.trustBias i / P.trustBias m) ^ _), ← Real.rpow_mul hratio,
    show (1 : ℝ) / P.pathLossExp * (2 : ℕ) = (2 : ℝ) / P.pathLossExp by push_cast; ring]; ring

/-- Canonical `poissonLaw` witness for the planar 2D PPP void probability on the trust-scaled
exclusion disk `Metric.ball 0 ((B_i / B_m)^{1/α} r)`. -/
theorem poissonLaw_voidProb_scaledTrustDisk_toReal {M : ℕ} (P : SystemParams M)
    (c : Fin M → ℝ) (i m : Fin M) {r : ℝ} (hc : 0 ≤ c i) (hr : 0 ≤ r) :
    (((Real.toNNReal (c i) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).poissonLaw).voidProb
      id (Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
        ((P.trustBias i / P.trustBias m) ^ ((1 : ℝ) / P.pathLossExp) * r))).toReal =
      Real.exp (-Real.pi * c i *
        (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) * r ^ 2) := by
  refine voidProb_scaledTrustDisk_toReal P c i m hc hr ?_
  convert TauCeti.Probability.isPoissonRandomMeasure_poissonLaw
    (Real.toNNReal (c i) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) using 1
  exact (ENNReal.smul_def _ _).symm

/-- Radial probability density function `f_{d_m}(r) = 2 π c_m r exp(-π c_m r^2)` of the distance
to the nearest group-`m` transmitter in a 2D PPP of density `c_m`. -/
noncomputable def nearestDistPDF (c_m r : ℝ) : ℝ :=
  2 * Real.pi * c_m * r * Real.exp (-Real.pi * c_m * r ^ 2)

theorem nearestDistPDF_apply (c_m r : ℝ) :
    nearestDistPDF c_m r = 2 * Real.pi * c_m * r * Real.exp (-Real.pi * c_m * r ^ 2) := by
  rw [nearestDistPDF]

private lemma hasDerivAt_one_sub_exp_neg_quad (a r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-a * x ^ 2)) (2 * a * r * Real.exp (-a * r ^ 2)) r := by
  have hquad : HasDerivAt (fun x : ℝ ↦ -a * x ^ 2) (-a * (2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_mul (-a)
  convert (hasDerivAt_const r (1 : ℝ)).sub hquad.exp using 1; ring

private lemma integral_two_mul_r_exp_neg_quad (a R : ℝ) :
    ∫ r in (0 : ℝ)..R, 2 * a * r * Real.exp (-a * r ^ 2) = 1 - Real.exp (-a * R ^ 2) := by
  have hcont : Continuous fun r : ℝ ↦ 2 * a * r * Real.exp (-a * r ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_one_sub_exp_neg_quad a r) (hcont.intervalIntegrable 0 R)]
  simp

private lemma integral_two_pi_mul_r_exp_neg_pi_mul {c_m A R : ℝ} (hA : A ≠ 0) :
    ∫ r in (0 : ℝ)..R, 2 * Real.pi * c_m * r * Real.exp (-Real.pi * A * r ^ 2) =
      (c_m / A) * (1 - Real.exp (-Real.pi * A * R ^ 2)) := by
  have hcongr : (fun r : ℝ ↦ 2 * Real.pi * c_m * r * Real.exp (-Real.pi * A * r ^ 2)) =
      fun r : ℝ ↦ (c_m / A) * (2 * (Real.pi * A) * r * Real.exp (-(Real.pi * A) * r ^ 2)) := by
    ext r; field_simp [hA]
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_two_mul_r_exp_neg_quad (Real.pi * A) R]
  congr 3; ring

/-- Derivative of `1 - exp(-π c_m r^2)` equals `nearestDistPDF c_m r`. -/
theorem hasDerivAt_one_sub_voidProb_planarDisk (c_m r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-Real.pi * c_m * x ^ 2)) (nearestDistPDF c_m r) r := by
  simpa [nearestDistPDF_apply, mul_assoc] using
    hasDerivAt_one_sub_exp_neg_quad (Real.pi * c_m) r

/-- Finite-horizon integral of `nearestDistPDF c_m` over `[0, R]`. -/
theorem intervalIntegral_nearestDistPDF (c_m R : ℝ) :
    ∫ r in (0 : ℝ)..R, nearestDistPDF c_m r = 1 - Real.exp (-Real.pi * c_m * R ^ 2) := by
  simpa [nearestDistPDF_apply, mul_assoc] using
    integral_two_mul_r_exp_neg_quad (Real.pi * c_m) R

/-- Total probability normalization of `nearestDistPDF c_m` on `(0, ∞)` for `c_m > 0`. -/
theorem integral_Ioi_nearestDistPDF {c_m : ℝ} (hcm : 0 < c_m) :
    ∫ r in Ioi (0 : ℝ), nearestDistPDF c_m r = 1 := by
  have ha : 0 < Real.pi * c_m := mul_pos Real.pi_pos hcm
  have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ nearestDistPDF c_m r := fun r hr ↦ by
    rw [nearestDistPDF_apply]; have hr0 : 0 < r := hr; positivity
  have htend_neg : Tendsto (fun x : ℝ ↦ -Real.pi * c_m * x ^ 2) atTop atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop ha
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).congr fun x ↦ by
        dsimp only [Function.comp_apply]; ring
  have htend : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-Real.pi * c_m * x ^ 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp htend_neg)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun r _ ↦ hasDerivAt_one_sub_voidProb_planarDisk c_m r) hnonneg htend]
  simp

private lemma sum_trustRatio_eq_inv_biasWeight_mul_weightedCacheDensity {M : ℕ}
    (P : SystemParams M) (c : Fin M → ℝ) (m : Fin M) :
    ∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) =
      (P.biasWeight m)⁻¹ * P.weightedCacheDensity c := by
  rw [SystemParams.weightedCacheDensity_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.div_rpow (P.trustBias_pos i).le (P.trustBias_pos m).le,
    ← SystemParams.biasWeight_def, ← SystemParams.biasWeight_def]; ring

private lemma weightedCacheDensity_pos_of_nonneg {M : ℕ} (P : SystemParams M) {c : Fin M → ℝ}
    {m : Fin M} (hc : ∀ i, 0 ≤ c i) (hcm : 0 < c m) : 0 < P.weightedCacheDensity c := by
  rw [SystemParams.weightedCacheDensity_def]
  exact lt_of_lt_of_le (mul_pos (P.biasWeight_pos m) hcm)
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (P.biasWeight_pos i).le (hc i))
      (Finset.mem_univ m))

private lemma assocProb_pos_of_nonneg {M : ℕ} (P : SystemParams M) {c : Fin M → ℝ} {m : Fin M}
    (hc : ∀ i, 0 ≤ c i) (hcm : 0 < c m) : 0 < P.assocProb c m := by
  rw [SystemParams.assocProb_def]
  have hy : 0 < P.weightedCacheDensity c := weightedCacheDensity_pos_of_nonneg P hc hcm
  have hv : 0 < P.biasWeight m := P.biasWeight_pos m
  refine mul_pos (div_pos (mul_pos hv hcm) hy) ?_
  have hexp : -Real.pi * (P.biasWeight m)⁻¹ * P.weightedCacheDensity c * P.maxDist ^ 2 < 0 := by
    nlinarith [mul_pos (mul_pos Real.pi_pos (inv_pos.2 hv))
      (mul_pos hy (sq_pos_of_pos P.maxDist_pos))]
  linarith [Real.exp_lt_one_iff.2 hexp]

/-- Combined exponential integral representation of `P.assocProb c m` over `[0, R]`. -/
theorem assocProb_eq_integral_sum_exp {M : ℕ} (P : SystemParams M) {c : Fin M → ℝ}
    (hc : ∀ i, 0 ≤ c i) (m : Fin M) :
    ∫ r in (0 : ℝ)..P.maxDist,
      2 * Real.pi * c m * r *
        Real.exp (-Real.pi *
          (∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp)) * r ^ 2) =
      P.assocProb c m := by
  by_cases hcm0 : c m = 0
  · simp [SystemParams.assocProb_def, hcm0]
  · have hcm : 0 < c m := lt_of_le_of_ne (hc m) (Ne.symm hcm0)
    have hy : 0 < P.weightedCacheDensity c := weightedCacheDensity_pos_of_nonneg P hc hcm
    have hv : 0 < P.biasWeight m := P.biasWeight_pos m
    rw [sum_trustRatio_eq_inv_biasWeight_mul_weightedCacheDensity,
      integral_two_pi_mul_r_exp_neg_pi_mul (mul_pos (inv_pos.2 hv) hy).ne',
      SystemParams.assocProb_def]
    have hcoeff : c m / ((P.biasWeight m)⁻¹ * P.weightedCacheDensity c) =
        P.biasWeight m * c m / P.weightedCacheDensity c := by field_simp [hv.ne', hy.ne']
    rw [hcoeff]; congr 3; ring

/-- Integral derivation of the group-`m` D2D association probability by integrating the product
of planar PPP exclusion probabilities against `nearestDistPDF` on `[0, R]`. -/
theorem assocProb_eq_integral {M : ℕ} (P : SystemParams M) {c : Fin M → ℝ}
    (hc : ∀ i, 0 ≤ c i) (m : Fin M) :
    ∫ r in (0 : ℝ)..P.maxDist,
      (∏ i ∈ Finset.univ.erase m,
        Real.exp (-Real.pi * c i *
          (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) * r ^ 2)) *
        (2 * Real.pi * c m * r * Real.exp (-Real.pi * c m * r ^ 2)) =
      P.assocProb c m := by
  rw [← assocProb_eq_integral_sum_exp P hc m]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hm_self : -Real.pi * c m * r ^ 2 =
      -Real.pi * c m * (P.trustBias m / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) * r ^ 2 := by
    rw [div_self (P.trustBias_pos m).ne', Real.one_rpow, mul_one]
  have hprod :
      (∏ i ∈ Finset.univ.erase m, Real.exp (-Real.pi * c i *
          (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) * r ^ 2)) *
        Real.exp (-Real.pi * c m * r ^ 2) =
      Real.exp (-Real.pi *
        (∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp)) * r ^ 2) := by
    rw [hm_self, mul_comm, Finset.mul_prod_erase Finset.univ
      (fun i ↦ Real.exp (-Real.pi * c i *
        (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) * r ^ 2))
      (Finset.mem_univ m), ← Real.exp_sum]
    congr 1; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linear_combination 2 * Real.pi * c m * r * hprod

/-! ### Poisson Voronoi Cell Area Density and Active Transmitter Ratio -/

/-- Ferenc–Néda probability density function of a planar Poisson Voronoi cell area `s` with mean
cell area `S_hat`. -/
noncomputable def voronoiAreaPDF (S_hat s : ℝ) : ℝ :=
  (7 / 2 : ℝ) ^ (7 / 2 : ℝ) / Real.Gamma (7 / 2 : ℝ) * S_hat ^ (-(7 / 2 : ℝ)) *
    s ^ (5 / 2 : ℝ) * Real.exp (-(7 / 2 : ℝ) * s / S_hat)

theorem voronoiAreaPDF_apply (S_hat s : ℝ) :
    voronoiAreaPDF S_hat s =
      (7 / 2 : ℝ) ^ (7 / 2 : ℝ) / Real.Gamma (7 / 2 : ℝ) * S_hat ^ (-(7 / 2 : ℝ)) *
        s ^ (5 / 2 : ℝ) * Real.exp (-(7 / 2 : ℝ) * s / S_hat) := by
  rw [voronoiAreaPDF]

/-- Truncated Laplace-weighted integral of `voronoiAreaPDF S_hat` over `[0, b]`. -/
theorem integral_exp_neg_mul_voronoiAreaPDF {S_hat q b : ℝ}
    (hS : 0 < S_hat) (hq : 0 ≤ q) (hb : 0 ≤ b) :
    ∫ s in (0 : ℝ)..b, Real.exp (-s * q) * voronoiAreaPDF S_hat s =
      (Real.Gamma (7 / 2 : ℝ))⁻¹ * (1 + S_hat * q / (7 / 2 : ℝ)) ^ (-(7 / 2 : ℝ)) *
        TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) ((q + (7 / 2 : ℝ) / S_hat) * b) := by
  set β := q + (7 / 2 : ℝ) / S_hat
  have hβ0 : 0 < (7 / 2 : ℝ) / S_hat := div_pos (by norm_num) hS
  have hβ : 0 < β := add_pos_of_nonneg_of_pos hq hβ0
  set C₀ := (7 / 2 : ℝ) ^ (7 / 2 : ℝ) / Real.Gamma (7 / 2 : ℝ) * S_hat ^ (-(7 / 2 : ℝ))
  have hcongr : ∫ s in (0 : ℝ)..b, Real.exp (-s * q) * voronoiAreaPDF S_hat s =
      C₀ * (β ^ (5 / 2 : ℝ))⁻¹ *
        ∫ s in (0 : ℝ)..b, (β * s) ^ ((7 / 2 : ℝ) - 1) * Real.exp (-(β * s)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hb] at hs
    rw [voronoiAreaPDF_apply, show (7 / 2 : ℝ) - 1 = (5 / 2 : ℝ) by norm_num,
      Real.mul_rpow hβ.le hs.1]
    have hexp : Real.exp (-s * q) * Real.exp (-(7 / 2 : ℝ) * s / S_hat) =
        Real.exp (-(β * s)) := by rw [← Real.exp_add]; congr 1; dsimp only [β]; ring
    have hpow_ne : β ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
    have hmul :
        Real.exp (-s * q) * (C₀ * s ^ (5 / 2 : ℝ) * Real.exp (-(7 / 2 : ℝ) * s / S_hat)) =
          C₀ * s ^ (5 / 2 : ℝ) * Real.exp (-(β * s)) := by
      linear_combination C₀ * s ^ (5 / 2 : ℝ) * hexp
    rw [hmul]; field_simp [hpow_ne]
  have hcomp : ∫ s in (0 : ℝ)..b, (β * s) ^ ((7 / 2 : ℝ) - 1) * Real.exp (-(β * s)) =
      β⁻¹ * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) (β * b) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral (mul_nonneg hβ.le hb)]
    simpa [smul_eq_mul, mul_zero] using intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ t ^ ((7 / 2 : ℝ) - 1) * Real.exp (-t)) hβ.ne' (a := (0 : ℝ)) (b := b)
  have hcoeff : C₀ * (β ^ (5 / 2 : ℝ))⁻¹ * β⁻¹ =
      (Real.Gamma (7 / 2 : ℝ))⁻¹ * (1 + S_hat * q / (7 / 2 : ℝ)) ^ (-(7 / 2 : ℝ)) := by
    have hβ_pow : (β ^ (5 / 2 : ℝ))⁻¹ * β⁻¹ = β ^ (-(7 / 2 : ℝ)) := by
      rw [← mul_inv, ← Real.rpow_add_one hβ.ne', show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num,
        Real.rpow_neg hβ.le]
    have hβ_fact : β = ((7 / 2 : ℝ) / S_hat) * (1 + S_hat * q / (7 / 2 : ℝ)) := by
      dsimp only [β]; field_simp [hS.ne']; ring
    have h72_pos : (0 : ℝ) < (7 / 2 : ℝ) ^ (7 / 2 : ℝ) := by positivity
    have hS_pow : 0 < S_hat ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hS _
    have hG_pos : 0 < Real.Gamma (7 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    rw [mul_assoc, hβ_pow, hβ_fact, Real.mul_rpow hβ0.le (by positivity), ← mul_assoc]
    congr 1; dsimp only [C₀]
    rw [Real.rpow_neg hβ0.le, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 7 / 2) hS.le,
      Real.rpow_neg hS.le]
    field_simp [h72_pos.ne', hS_pow.ne', hG_pos.ne']
  rw [hcongr, hcomp, ← mul_assoc, hcoeff]

/-- Cumulative integral of `voronoiAreaPDF S_hat` on `[0, b]` equals `P(3.5, 3.5 b / S_hat)`. -/
theorem integral_voronoiAreaPDF {S_hat b : ℝ} (hS : 0 < S_hat) (hb : 0 ≤ b) :
    ∫ s in (0 : ℝ)..b, voronoiAreaPDF S_hat s =
      TauCeti.regularizedGamma (7 / 2 : ℝ) (((7 / 2 : ℝ) / S_hat) * b) := by
  have h0 := integral_exp_neg_mul_voronoiAreaPDF hS le_rfl hb
  simp only [mul_zero, Real.exp_zero, one_mul, zero_div, add_zero, Real.one_rpow, mul_one,
    zero_add] at h0
  rw [h0, TauCeti.regularizedGamma_eq_div]; ring

/-- Truncated Poisson Voronoi cell integral derivation of `P.activeRatio c m` conditioned on cell
area `S ≤ π R^2`. -/
theorem activeRatio_eq_voronoi_integral {M : ℕ} (P : SystemParams M) {c : Fin M → ℝ}
    {m : Fin M} (hc : ∀ i, 0 ≤ c i) (hcm : 0 < c m)
    (hur : 0 ≤ ∑ k, (P.userDensity k - c k)) :
    1 - (∫ s in (0 : ℝ)..(Real.pi * P.maxDist ^ 2),
          Real.exp (-s * ∑ k, (P.userDensity k - c k)) *
            voronoiAreaPDF (P.assocProb c m / c m) s) /
        (∫ s in (0 : ℝ)..(Real.pi * P.maxDist ^ 2),
          voronoiAreaPDF (P.assocProb c m / c m) s) =
      P.activeRatio c m := by
  have hpm : 0 < P.assocProb c m := assocProb_pos_of_nonneg P hc hcm
  have hS : 0 < P.assocProb c m / c m := div_pos hpm hcm
  have hb : 0 < Real.pi * P.maxDist ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos)
  have hnum := integral_exp_neg_mul_voronoiAreaPDF hS hur hb.le
  have hden := integral_exp_neg_mul_voronoiAreaPDF hS le_rfl hb.le
  simp only [mul_zero, Real.exp_zero, one_mul, zero_div, add_zero, Real.one_rpow, mul_one,
    zero_add] at hden
  rw [hnum, hden, SystemParams.activeRatio_def]; dsimp only
  have hgam_inv_ne : (Real.Gamma (7 / 2 : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have harg0 : ((7 / 2 : ℝ) / (P.assocProb c m / c m)) * (Real.pi * P.maxDist ^ 2) =
      ((7 / 2 : ℝ) * c m / P.assocProb c m) * Real.pi * P.maxDist ^ 2 := by
    field_simp [hpm.ne', hcm.ne']
  have harg1 : ((∑ k, (P.userDensity k - c k)) + (7 / 2 : ℝ) / (P.assocProb c m / c m)) *
      (Real.pi * P.maxDist ^ 2) =
      ((∑ k, (P.userDensity k - c k)) + (7 / 2 : ℝ) * c m / P.assocProb c m) *
        Real.pi * P.maxDist ^ 2 := by field_simp [hpm.ne', hcm.ne']
  have hbase_eq : (P.assocProb c m / c m) * (∑ k, (P.userDensity k - c k)) / (7 / 2 : ℝ) =
      P.assocProb c m * (∑ k, (P.userDensity k - c k)) / ((7 / 2 : ℝ) * c m) := by
    field_simp [hcm.ne']
  rw [harg0, harg1, hbase_eq, mul_assoc ((Real.Gamma (7 / 2 : ℝ))⁻¹),
    mul_div_mul_left _ _ hgam_inv_ne, mul_div_assoc]

private lemma activeRatio_nonneg_of_nonneg {M : ℕ} (P : SystemParams M) {c : Fin M → ℝ}
    {m : Fin M} (hc : ∀ i, 0 ≤ c i) (hcm : 0 < c m)
    (hur : 0 ≤ ∑ k, (P.userDensity k - c k)) : 0 ≤ P.activeRatio c m := by
  rw [← activeRatio_eq_voronoi_integral P hc hcm hur]
  set S_hat := P.assocProb c m / c m
  set b := Real.pi * P.maxDist ^ 2
  have hS : 0 < S_hat := div_pos (assocProb_pos_of_nonneg P hc hcm) hcm
  have hb : 0 < b := mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos)
  have hden_pos : 0 < ∫ s in (0 : ℝ)..b, voronoiAreaPDF S_hat s := by
    rw [integral_voronoiAreaPDF hS hb.le]
    exact TauCeti.regularizedGamma_pos (by norm_num) (mul_pos (div_pos (by norm_num) hS) hb)
  have hcont_den : ContinuousOn (voronoiAreaPDF S_hat) (Icc 0 b) := fun _ _ ↦
    ((continuousWithinAt_const.mul
      (ContinuousWithinAt.rpow_const continuousWithinAt_id (Or.inr (by norm_num)))).mul
      (by fun_prop))
  have hcont_num : ContinuousOn
      (fun s : ℝ ↦ Real.exp (-s * ∑ k, (P.userDensity k - c k)) * voronoiAreaPDF S_hat s)
      (Icc 0 b) := (by fun_prop : ContinuousOn _ (Icc 0 b)).mul hcont_den
  have hle : (∫ s in (0 : ℝ)..b,
      Real.exp (-s * ∑ k, (P.userDensity k - c k)) * voronoiAreaPDF S_hat s) ≤
      ∫ s in (0 : ℝ)..b, voronoiAreaPDF S_hat s := by
    refine intervalIntegral.integral_mono_on hb.le (hcont_num.intervalIntegrable_of_Icc hb.le)
      (hcont_den.intervalIntegrable_of_Icc hb.le) fun s hs ↦ ?_
    have hv_nonneg : 0 ≤ voronoiAreaPDF S_hat s := by
      rw [voronoiAreaPDF_apply]
      have hG : 0 < Real.Gamma (7 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      have hSp : 0 < S_hat ^ (-(7 / 2 : ℝ)) := Real.rpow_pos_of_pos hS _
      have hsp : 0 ≤ s ^ (5 / 2 : ℝ) := Real.rpow_nonneg hs.1 _
      positivity
    exact mul_le_of_le_one_left hv_nonneg (Real.exp_le_one_iff.2 (by nlinarith [hs.1, hur]))
  linarith [(div_le_one hden_pos).2 hle]

/-! ### Interference Laplace Functionals and Conditional SIR Coverage Probability -/

/-- Under unit-mean Rayleigh fading `|h_m|^2 ~ Exp(1)`, the conditional SIR coverage probability
at serving distance `x > 0` factors into the product of D2D and cellular interference Laplace
exponential terms. -/
theorem expMeasure_one_sir_threshold_prob {p_t p_B α x I_ut I_bs γ_th : ℝ}
    (hpt : 0 < p_t) (hpB : 0 < p_B) (hx : 0 < x) (hγ : 0 ≤ γ_th)
    (hI_ut : 0 ≤ I_ut) (hI_bs : 0 ≤ I_bs) (hden : 0 < p_t * I_ut + p_B * I_bs) :
    (expMeasure 1).real {h_m : ℝ | γ_th < receivedSIR p_t p_B α h_m x I_ut I_bs} =
      Real.exp (-γ_th * x ^ α * I_ut) * Real.exp (-(p_B / p_t) * γ_th * x ^ α * I_bs) := by
  have hset : {h_m : ℝ | γ_th < receivedSIR p_t p_B α h_m x I_ut I_bs} =
      Ioi (γ_th * x ^ α * (I_ut + (p_B / p_t) * I_bs)) := by
    ext h_m; exact receivedSIR_gt_iff hpt hx hden
  have hthresh : 0 ≤ γ_th * x ^ α * (I_ut + (p_B / p_t) * I_bs) := by
    have hxα : 0 ≤ x ^ α := Real.rpow_nonneg hx.le α; positivity
  rw [hset, TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one,
    ite_eq_left_iff.mpr fun h ↦ absurd hthresh h, ← Real.exp_add]
  congr 1; ring

/-- Laplace transform of unit-mean exponential fading `ProbabilityTheory.expMeasure 1`
at `s ≥ 0`. -/
theorem integral_expMeasure_one_exp_neg_mul {s : ℝ} (hs : 0 ≤ s) :
    ∫ y, Real.exp (-s * y) ∂expMeasure 1 = (1 + s)⁻¹ := by
  have hmgf := TauCeti.Probability.mgf_id_expMeasure zero_lt_one (by linarith : -s < 1)
  rw [ProbabilityTheory.mgf] at hmgf; dsimp only [id] at hmgf; rw [hmgf]; ring

/-- Explicit Lebesgue integral form of the `Exp(1)` Laplace transform on `(0, ∞)` for `s ≥ 0`. -/
theorem integral_Ioi_exp_neg_mul_exp_neg {s : ℝ} (hs : 0 ≤ s) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-s * y) * Real.exp (-y) = (1 + s)⁻¹ := by
  rw [← integral_expMeasure_one_exp_neg_mul hs,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [smul_eq_mul, mul_comm]

/-- Complement of the `Exp(1)` fading Laplace transform at distance `v > 0` from a link `x > 0`. -/
theorem one_sub_rayleigh_laplace_dist {γ_th α x v : ℝ}
    (hγ : 0 ≤ γ_th) (hx : 0 < x) (hv : 0 < v) :
    1 - (∫ y, Real.exp (-(γ_th * x ^ α * v ^ (-α)) * y) ∂expMeasure 1) =
      γ_th / (γ_th + (v / x) ^ α) := by
  have hs : 0 ≤ γ_th * x ^ α * v ^ (-α) :=
    mul_nonneg (mul_nonneg hγ (Real.rpow_nonneg hx.le α)) (Real.rpow_nonneg hv.le (-α))
  rw [integral_expMeasure_one_exp_neg_mul hs, Real.rpow_neg hv.le, Real.div_rpow hv.le hx.le]
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hvα : 0 < v ^ α := Real.rpow_pos_of_pos hv α
  field_simp [hxα.ne', hvα.ne', (by positivity : 1 + γ_th * x ^ α * (v ^ α)⁻¹ ≠ 0),
    (by positivity : γ_th + v ^ α / x ^ α ≠ 0)]; ring

private lemma radial_interference_change_of_variables {κ α x a : ℝ}
    (hκ : 0 < κ) (hα : 0 < α) (hx : 0 < x) (ha : 0 ≤ a) :
    2 * (∫ v in Ioi a, (κ / (κ + (v / x) ^ α)) * v) =
      x ^ 2 * κ ^ ((2 : ℝ) / α) *
        ∫ u in Ioi ((a / (x * κ ^ ((1 : ℝ) / α))) ^ (2 : ℝ)), (1 + u ^ (α / 2))⁻¹ := by
  set s := x * κ ^ ((1 : ℝ) / α)
  have hs : 0 < s := mul_pos hx (Real.rpow_pos_of_pos hκ _)
  have hstep1 : ∫ v in Ioi a, (κ / (κ + (v / x) ^ α)) * v =
      s ^ 2 * ∫ w in Ioi (a / s), w * (1 + w ^ α)⁻¹ := by
    have hmul := MeasureTheory.integral_comp_mul_left_Ioi
      (fun v : ℝ ↦ (κ / (κ + (v / x) ^ α)) * v) (a / s) hs
    rw [← (by field_simp [hs.ne'] : a = s * (a / s)), smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ hs.ne'] at hmul
    rw [← hmul]
    have hcongr : ∫ w in Ioi (a / s), (κ / (κ + (s * w / x) ^ α)) * (s * w) =
        s * ∫ w in Ioi (a / s), w * (1 + w ^ α)⁻¹ := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      have hw0 : 0 < w := lt_of_le_of_lt (div_nonneg ha hs.le) hw
      have hswx : s * w / x = κ ^ ((1 : ℝ) / α) * w := by dsimp only [s]; field_simp [hx.ne']
      have hpow : (κ ^ ((1 : ℝ) / α) * w) ^ α = κ * w ^ α := by
        rw [Real.mul_rpow (Real.rpow_nonneg hκ.le _) hw0.le, ← Real.rpow_mul hκ.le,
          one_div_mul_cancel hα.ne', Real.rpow_one]
      rw [hswx, hpow]
      field_simp [hκ.ne', (by linarith [Real.rpow_pos_of_pos hw0 α] : 0 < 1 + w ^ α).ne']
    rw [hcongr]; ring
  set c := (a / s) ^ (2 : ℝ)
  have hc : 0 ≤ c := Real.rpow_nonneg (div_nonneg ha hs.le) 2
  have hc_sqrt : c ^ (2 : ℝ)⁻¹ = a / s := by
    dsimp only [c]; rw [← Real.rpow_mul (div_nonneg ha hs.le),
      mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
  have hstep2 :
      ∫ w in Ioi (a / s), (2 * w) * (1 + w ^ α)⁻¹ = ∫ u in Ioi c, (1 + u ^ (α / 2))⁻¹ := by
    rw [← hc_sqrt, ← MeasureTheory.integral_comp_rpow_Ioi_of_pos' (by norm_num : (0 : ℝ) < 2) hc]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    rw [hc_sqrt] at hw
    have hw0 : 0 < w := lt_of_le_of_lt (div_nonneg ha hs.le) hw
    simp only [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [← Real.rpow_mul hw0.le, show (2 : ℝ) * (α / 2) = α by ring]
  have hs2 : s ^ 2 = x ^ 2 * κ ^ ((2 : ℝ) / α) := by
    dsimp only [s]; rw [mul_pow, ← Real.rpow_natCast (κ ^ _), ← Real.rpow_mul hκ.le]
    congr 2; push_cast; ring
  have h2int : 2 * ∫ w in Ioi (a / s), w * (1 + w ^ α)⁻¹ =
      ∫ w in Ioi (a / s), (2 * w) * (1 + w ^ α)⁻¹ := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hstep1, show 2 * (s ^ 2 * ∫ w in Ioi (a / s), w * (1 + w ^ α)⁻¹) =
      s ^ 2 * (2 * ∫ w in Ioi (a / s), w * (1 + w ^ α)⁻¹) by ring, h2int, hstep2, hs2]

/-- Radial substitution `u = (v / (x γ_{th}^{1/α}))^2` transforming the active co-channel D2D
interference integral on `(x, ∞)` into `π c_m ρ_m x^2 θ_I`. -/
theorem d2dInterference_radial_integral {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ)
    (m : Fin M) {x : ℝ} (hx : 0 < x) :
    2 * Real.pi * c m * P.activeRatio c m *
        (∫ v in Ioi x, (P.sirThreshold / (P.sirThreshold + (v / x) ^ P.pathLossExp)) * v) =
      Real.pi * c m * P.activeRatio c m * x ^ 2 * thetaI P.sirThreshold P.pathLossExp := by
  have hcov := radial_interference_change_of_variables P.sirThreshold_pos
    (by linarith [P.two_lt_pathLossExp] : 0 < P.pathLossExp) hx hx.le
  have hlower : (x / (x * P.sirThreshold ^ ((1 : ℝ) / P.pathLossExp))) ^ (2 : ℝ) =
      P.sirThreshold ^ (-(2 : ℝ) / P.pathLossExp) := by
    have hdiv : x / (x * P.sirThreshold ^ ((1 : ℝ) / P.pathLossExp)) =
        P.sirThreshold ^ (-(1 : ℝ) / P.pathLossExp) := by
      rw [neg_div, Real.rpow_neg P.sirThreshold_pos.le]; field_simp [hx.ne']
    rw [hdiv, ← Real.rpow_mul P.sirThreshold_pos.le]; congr 1; ring
  rw [hlower] at hcov; rw [thetaI_def]
  linear_combination Real.pi * c m * P.activeRatio c m * hcov

/-- Radial substitution transforming the cellular base-station interference integral on `(0, ∞)`
into `π λ_B x^2 θ_B`. -/
theorem bsInterference_radial_integral {M : ℕ} (P : SystemParams M) {x : ℝ} (hx : 0 < x) :
    2 * Real.pi * P.bsDensity *
        (∫ v in Ioi (0 : ℝ), ((P.sirThreshold * (P.bsPower / P.d2dPower)) /
            (P.sirThreshold * (P.bsPower / P.d2dPower) + (v / x) ^ P.pathLossExp)) * v) =
      Real.pi * P.bsDensity * x ^ 2 *
        thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp := by
  have hκ : 0 < P.sirThreshold * (P.bsPower / P.d2dPower) :=
    mul_pos P.sirThreshold_pos (div_pos P.bsPower_pos P.d2dPower_pos)
  have hcov := radial_interference_change_of_variables hκ
    (by linarith [P.two_lt_pathLossExp] : 0 < P.pathLossExp) hx le_rfl
  rw [zero_div, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)] at hcov; rw [thetaB_def]
  linear_combination Real.pi * P.bsDensity * hcov

private lemma toSphere_univ_plane2D :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere univ =
      ENNReal.ofReal (2 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace, Fintype.card_fin,
    EuclideanSpace.volume_ball_fin_two]
  simp only [Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

private lemma integrableOn_radial_interference {κ α x a : ℝ}
    (hκ : 0 < κ) (hα : 2 < α) (hx : 0 < x) (ha : 0 ≤ a) :
    IntegrableOn (fun v : ℝ ↦ (κ / (κ + (v / x) ^ α)) * v) (Ioi a) volume := by
  have h1 : IntegrableOn (fun v : ℝ ↦ (κ / (κ + (v / x) ^ α)) * v) (Ioc 0 x) volume := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    refine (continuousOn_const.div (continuousOn_const.add ?_)
      fun v (hv : v ∈ Icc 0 x) ↦ (add_pos_of_pos_of_nonneg hκ
        (Real.rpow_nonneg (div_nonneg hv.1 hx.le) α)).ne').mul continuousOn_id
    exact ContinuousOn.rpow_const (continuousOn_id.div_const x) fun _ _ ↦ Or.inr (by linarith)
  have h2 : IntegrableOn (fun v : ℝ ↦ (κ / (κ + (v / x) ^ α)) * v) (Ioi x) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : 1 - α < -1) hx).const_mul
      (κ * x ^ α)).mono' (((measurable_const.div (measurable_const.add
        ((measurable_id.div_const x).pow_const α))).mul measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hx.trans hv
    have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
    have hvα : 0 < v ^ α := Real.rpow_pos_of_pos hv0 α
    have hvx : 0 < (v / x) ^ α := Real.rpow_pos_of_pos (div_pos hv0 hx) α
    rw [Real.norm_of_nonneg (by positivity), Real.div_rpow hv0.le hx.le]
    calc (κ / (κ + v ^ α / x ^ α)) * v ≤ (κ / (v ^ α / x ^ α)) * v := by gcongr; linarith
      _ = κ * x ^ α * (v * (v ^ α)⁻¹) := by field_simp [hxα.ne', hvα.ne']
      _ = κ * x ^ α * v ^ (1 - α) := by
          rw [sub_eq_add_neg, Real.rpow_add hv0, Real.rpow_one, Real.rpow_neg hv0.le]
  exact ((Ioc_union_Ioi_eq_Ioi hx.le) ▸ h1.union h2).mono_set (Ioi_subset_Ioi ha)

private lemma one_sub_expNeg_log_interference {κ α x v : ℝ}
    (hκ : 0 < κ) (hx : 0 < x) (hv : 0 < v) :
    1 - (ENNReal.expNeg (ENNReal.ofReal (Real.log (1 + κ * x ^ α * v ^ (-α)))) : ℝ≥0∞) =
      ENNReal.ofReal (κ / (κ + (v / x) ^ α)) := by
  set s := κ * x ^ α * v ^ (-α)
  have hs : 0 ≤ s :=
    mul_nonneg (mul_nonneg hκ.le (Real.rpow_nonneg hx.le α)) (Real.rpow_nonneg hv.le (-α))
  rw [expNeg_ofReal_eq (Real.log_nonneg (by linarith)), Real.exp_neg, Real.exp_log (by linarith),
    show (1 : ℝ≥0∞) - ENNReal.ofReal (1 + s)⁻¹ = ENNReal.ofReal (1 - (1 + s)⁻¹) by
      simpa using (ENNReal.ofReal_sub 1 (inv_nonneg.2 (by linarith))).symm]
  congr 1; dsimp only [s]; rw [Real.rpow_neg hv.le, Real.div_rpow hv.le hx.le]
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hvα : 0 < v ^ α := Real.rpow_pos_of_pos hv α
  field_simp [hxα.ne', hvα.ne', (by positivity : 1 + κ * x ^ α * (v ^ α)⁻¹ ≠ 0),
    (by positivity : κ + v ^ α / x ^ α ≠ 0)]; ring

private lemma lintegral_planar_interference_exterior {lam κ α x a : ℝ}
    (hlam : 0 ≤ lam) (hκ : 0 < κ) (hα : 2 < α) (hx : 0 < x) (ha : 0 ≤ a) :
    (∫⁻ z in {z : EuclideanSpace ℝ (Fin 2) | a < ‖z‖},
      1 - (ENNReal.expNeg (ENNReal.ofReal (Real.log (1 + κ * x ^ α * ‖z‖ ^ (-α)))) : ℝ≥0∞)
      ∂(Real.toNNReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2))))) =
      ENNReal.ofReal (2 * Real.pi * lam * ∫ v in Ioi a, (κ / (κ + (v / x) ^ α)) * v) := by
  let g : ℝ → ℝ≥0∞ := fun v ↦
    1 - (ENNReal.expNeg (ENNReal.ofReal (Real.log (1 + κ * x ^ α * v ^ (-α)))) : ℝ≥0∞)
  have hg_meas : Measurable g :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (ENNReal.measurable_ofReal.comp (Measurable.log
        (measurable_const.add ((measurable_id.pow_const (-α)).const_mul _))))))
  rw [Measure.restrict_smul, ENNReal.smul_def, lintegral_smul_measure]
  change ENNReal.ofReal lam * ∫⁻ z in (norm : EuclideanSpace ℝ (Fin 2) → ℝ) ⁻¹' Ioi a, g ‖z‖ = _
  rw [MeasureTheory.setLIntegral_preimage_norm_radial (E := EuclideanSpace ℝ (Fin 2))
    hg_meas measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi ha), toSphere_univ_plane2D,
    finrank_euclideanSpace, Fintype.card_fin]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi a)] fun v : ℝ ↦ (κ / (κ + (v / x) ^ α)) * v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := lt_of_le_of_lt ha hv
    have : 0 ≤ (v / x) ^ α := Real.rpow_nonneg (div_nonneg hv0.le hx.le) α; positivity
  have hrad_int : ∫⁻ v in Ioi a, ENNReal.ofReal (v ^ (2 - 1)) * g v =
      ENNReal.ofReal (∫ v in Ioi a, (κ / (κ + (v / x) ^ α)) * v) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrableOn_radial_interference hκ hα hx ha) hnonneg]
    refine setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := lt_of_le_of_lt ha hv
    dsimp only [g]
    rw [pow_one, one_sub_expNeg_log_interference hκ hx hv0, ← ENNReal.ofReal_mul hv0.le, mul_comm]
  rw [hrad_int, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ← ENNReal.ofReal_mul hlam]; congr 1; ring

/-- Planar 2D PPP Laplace functional evaluation for active co-channel group-`m` interference on
`{z : ℝ² | x < ‖z‖}` (`x > 0`), recovering `exp(-π c_m ρ_m x^2 θ_I)`. -/
theorem laplaceFunctional_d2dInterference_poissonLaw {M : ℕ} (P : SystemParams M)
    {c : Fin M → ℝ} {m : Fin M} {x : ℝ} (hc : ∀ i, 0 ≤ c i) (hcm : 0 < c m)
    (hur : 0 ≤ ∑ k, (P.userDensity k - c k)) (hx : 0 < x) :
    let Λ_I : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (Real.toNNReal (c m * P.activeRatio c m) •
        (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict
        {z : EuclideanSpace ℝ (Fin 2) | x < ‖z‖}
    let f_I : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun z ↦
      ENNReal.ofReal (Real.log (1 + P.sirThreshold * x ^ P.pathLossExp * ‖z‖ ^ (-P.pathLossExp)))
    (Λ_I.poissonLaw.laplaceFunctional id f_I).toReal =
      Real.exp (-Real.pi * c m * P.activeRatio c m * x ^ 2 *
        thetaI P.sirThreshold P.pathLossExp) := by
  intro Λ_I f_I
  have hf_meas : Measurable f_I :=
    ENNReal.measurable_ofReal.comp (Measurable.log (measurable_const.add
      (((continuous_norm.measurable).pow_const (-P.pathLossExp)).const_mul _)))
  have hact : 0 ≤ P.activeRatio c m := activeRatio_nonneg_of_nonneg P hc hcm hur
  have htheta : 0 < thetaI P.sirThreshold P.pathLossExp :=
    thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp
  rw [Measure.laplaceFunctional_poissonLaw Λ_I hf_meas]; dsimp only [Λ_I, f_I]
  rw [lintegral_planar_interference_exterior (mul_nonneg hcm.le hact) P.sirThreshold_pos
      P.two_lt_pathLossExp hx hx.le,
    show 2 * Real.pi * (c m * P.activeRatio c m) *
        (∫ v in Ioi x, (P.sirThreshold / (P.sirThreshold + (v / x) ^ P.pathLossExp)) * v) =
      2 * Real.pi * c m * P.activeRatio c m *
        ∫ v in Ioi x, (P.sirThreshold / (P.sirThreshold + (v / x) ^ P.pathLossExp)) * v by ring,
    d2dInterference_radial_integral P c m hx, expNeg_ofReal_eq (by positivity),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]; congr 1; ring

/-- Planar 2D PPP Laplace functional evaluation for cellular base-station interference across `ℝ²`,
recovering `exp(-π λ_B x^2 θ_B)`. -/
theorem laplaceFunctional_bsInterference_poissonLaw {M : ℕ} (P : SystemParams M)
    {x : ℝ} (hx : 0 < x) :
    let Λ_B : Measure (EuclideanSpace ℝ (Fin 2)) :=
      Real.toNNReal P.bsDensity • (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    let f_B : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun z ↦
      ENNReal.ofReal (Real.log (1 + P.sirThreshold * (P.bsPower / P.d2dPower) *
        x ^ P.pathLossExp * ‖z‖ ^ (-P.pathLossExp)))
    (Λ_B.poissonLaw.laplaceFunctional id f_B).toReal =
      Real.exp (-Real.pi * P.bsDensity * x ^ 2 *
        thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp) := by
  intro Λ_B f_B
  have hf_meas : Measurable f_B :=
    ENNReal.measurable_ofReal.comp (Measurable.log (measurable_const.add
      (((continuous_norm.measurable).pow_const (-P.pathLossExp)).const_mul _)))
  have hκ : 0 < P.sirThreshold * (P.bsPower / P.d2dPower) :=
    mul_pos P.sirThreshold_pos (div_pos P.bsPower_pos P.d2dPower_pos)
  have hthetaB : 0 < thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp :=
    thetaB_pos P.sirThreshold_pos P.bsPower_pos P.d2dPower_pos P.two_lt_pathLossExp
  have hcompl : {z : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < ‖z‖} =
      {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ := by ext z; simp [norm_pos_iff]
  have hrest : Λ_B.restrict {z : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < ‖z‖} = Λ_B := by
    dsimp only [Λ_B]; rw [hcompl, Measure.restrict_smul, restrict_compl_singleton]
  rw [Measure.laplaceFunctional_poissonLaw Λ_B hf_meas, ← hrest]; dsimp only [Λ_B, f_B]
  rw [lintegral_planar_interference_exterior P.bsDensity_nonneg hκ P.two_lt_pathLossExp hx le_rfl,
    bsInterference_radial_integral P hx,
    expNeg_ofReal_eq (by have := P.bsDensity_nonneg; positivity),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]; congr 1; ring

/-- Conditional probability density function `f_{R_m}(x)` on `(0, R)` of the distance `x` to the
serving transmitter given that the serving transmitter belongs to group `m`. -/
noncomputable def condServingDistPDF {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ)
    (m : Fin M) (x : ℝ) : ℝ :=
  (P.assocProb c m)⁻¹ * (2 * Real.pi * c m * x *
    Real.exp (-Real.pi *
      (∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp)) * x ^ 2))

theorem condServingDistPDF_apply {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ)
    (m : Fin M) (x : ℝ) :
    condServingDistPDF P c m x = (P.assocProb c m)⁻¹ * (2 * Real.pi * c m * x *
      Real.exp (-Real.pi *
        (∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp)) * x ^ 2)) := by
  rw [condServingDistPDF]

/-- Interval integral normalization of `condServingDistPDF P c m` on `[0, R]`. -/
theorem integral_condServingDistPDF {M : ℕ} (P : SystemParams M) {c : Fin M → ℝ}
    {m : Fin M} (hc : ∀ i, 0 ≤ c i) (hcm : 0 < c m) :
    ∫ x in (0 : ℝ)..P.maxDist, condServingDistPDF P c m x = 1 := by
  simp only [condServingDistPDF_apply]
  rw [intervalIntegral.integral_const_mul, assocProb_eq_integral_sum_exp P hc m,
    inv_mul_cancel₀ (assocProb_pos_of_nonneg P hc hcm).ne']

/-- Open-interval set-integral normalization of `condServingDistPDF P c m` on `(0, R)`. -/
theorem setIntegral_Ioo_condServingDistPDF {M : ℕ} (P : SystemParams M) {c : Fin M → ℝ}
    {m : Fin M} (hc : ∀ i, 0 ≤ c i) (hcm : 0 < c m) :
    ∫ x in Ioo (0 : ℝ) P.maxDist, condServingDistPDF P c m x = 1 := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le P.maxDist_pos.le]
  exact integral_condServingDistPDF P hc hcm

/-- Integral derivation of `P.condSuccessProb c m` by averaging the product of D2D and cellular
interference Laplace transforms against `condServingDistPDF` over `[0, R]`. -/
theorem condSuccessProb_eq_integral {M : ℕ} (P : SystemParams M) {c : Fin M → ℝ}
    {m : Fin M} (hc : ∀ i, 0 ≤ c i) (hcm : 0 < c m)
    (hur : 0 ≤ ∑ k, (P.userDensity k - c k)) :
    ∫ x in (0 : ℝ)..P.maxDist,
      Real.exp (-Real.pi * c m * P.activeRatio c m * x ^ 2 *
          thetaI P.sirThreshold P.pathLossExp) *
        Real.exp (-Real.pi * P.bsDensity * x ^ 2 *
          thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp) *
        condServingDistPDF P c m x =
      P.condSuccessProb c m := by
  have hpm : 0 < P.assocProb c m := assocProb_pos_of_nonneg P hc hcm
  set K := ∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) +
    P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp +
    c m * P.activeRatio c m * thetaI P.sirThreshold P.pathLossExp
  have hsum_pos : 0 < ∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) :=
    lt_of_lt_of_le (mul_pos hcm (Real.rpow_pos_of_pos
        (div_pos (P.trustBias_pos m) (P.trustBias_pos m)) _))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hc i)
        (Real.rpow_nonneg (div_nonneg (P.trustBias_pos i).le (P.trustBias_pos m).le) _))
        (Finset.mem_univ m))
  have hB_nonneg : 0 ≤ P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp :=
    mul_nonneg P.bsDensity_nonneg
      (thetaB_pos P.sirThreshold_pos P.bsPower_pos P.d2dPower_pos P.two_lt_pathLossExp).le
  have hI_nonneg : 0 ≤ c m * P.activeRatio c m * thetaI P.sirThreshold P.pathLossExp :=
    mul_nonneg (mul_nonneg hcm.le (activeRatio_nonneg_of_nonneg P hc hcm hur))
      (thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp).le
  have hK : 0 < K := by dsimp only [K]; linarith
  have hcongr : (fun x : ℝ ↦
      Real.exp (-Real.pi * c m * P.activeRatio c m * x ^ 2 *
          thetaI P.sirThreshold P.pathLossExp) *
        Real.exp (-Real.pi * P.bsDensity * x ^ 2 *
          thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp) *
        condServingDistPDF P c m x) =
      fun x : ℝ ↦ (P.assocProb c m)⁻¹ *
        (2 * Real.pi * c m * x * Real.exp (-Real.pi * K * x ^ 2)) := by
    ext x; rw [condServingDistPDF_apply]
    have hexp :
        Real.exp (-Real.pi * c m * P.activeRatio c m * x ^ 2 *
            thetaI P.sirThreshold P.pathLossExp) *
          Real.exp (-Real.pi * P.bsDensity * x ^ 2 *
            thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp) *
          Real.exp (-Real.pi *
            (∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp)) * x ^ 2) =
        Real.exp (-Real.pi * K * x ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [K]; ring
    linear_combination (P.assocProb c m)⁻¹ * (2 * Real.pi * c m * x) * hexp
  rw [hcongr, intervalIntegral.integral_const_mul, integral_two_pi_mul_r_exp_neg_pi_mul hK.ne',
    SystemParams.condSuccessProb_def, SystemParams.phiTerm_def, ← mul_assoc]
  have hcoeff : (P.assocProb c m)⁻¹ * (c m / K) =
      Real.pi * P.maxDist ^ 2 * c m / (P.assocProb c m * (Real.pi * P.maxDist ^ 2 * K)) := by
    field_simp [hpm.ne', hK.ne', Real.pi_ne_zero, P.maxDist_pos.ne']
  rw [hcoeff]; congr 3; ring

/-- Improper tail integral of `condServingDistPDF P c m` over `(x, ∞)` for `x ≥ 0`, showing why the
upper integration limit `\infty` in `arXiv:1908.00786v1` (Proof of Proposition 3, lines 422–423)
yields a value strictly exceeding `1` at `x = 0` and strictly positive beyond `P.maxDist`. -/
theorem integral_Ioi_condServingDistPDF {M : ℕ} (P : SystemParams M) {c : Fin M → ℝ}
    {m : Fin M} (hc : ∀ i, 0 ≤ c i) (hcm : 0 < c m) {x : ℝ} (hx : 0 ≤ x) :
    ∫ r in Ioi x, condServingDistPDF P c m r =
      (1 - Real.exp (-Real.pi * (P.biasWeight m)⁻¹ * P.weightedCacheDensity c *
          P.maxDist ^ 2))⁻¹ *
        Real.exp (-Real.pi *
          (∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp)) * x ^ 2) := by
  set A := ∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp)
  have hA_eq : A = (P.biasWeight m)⁻¹ * P.weightedCacheDensity c :=
    sum_trustRatio_eq_inv_biasWeight_mul_weightedCacheDensity P c m
  have hy : 0 < P.weightedCacheDensity c := weightedCacheDensity_pos_of_nonneg P hc hcm
  have hv : 0 < P.biasWeight m := P.biasWeight_pos m
  have hA_pos : 0 < A := by rw [hA_eq]; exact mul_pos (inv_pos.2 hv) hy
  have hpiA : 0 < Real.pi * A := mul_pos Real.pi_pos hA_pos
  have hpm : 0 < P.assocProb c m := assocProb_pos_of_nonneg P hc hcm
  set K := (P.assocProb c m)⁻¹ * (c m / A)
  have hF : ∀ r : ℝ,
      HasDerivAt (fun t : ℝ ↦ -K * Real.exp (-Real.pi * A * t ^ 2))
        (condServingDistPDF P c m r) r := fun r ↦ by
    have hp := ((hasDerivAt_pow 2 r).const_mul (-Real.pi * A)).exp.const_mul (-K)
    convert hp using 1
    have hA_def : (∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp)) = A :=
      rfl
    rw [condServingDistPDF_apply, hA_def]
    rw [show ((2 : ℕ) : ℝ) * r ^ (2 - 1) = 2 * r by norm_num]
    dsimp only [K]
    field_simp [hpm.ne', hA_pos.ne']
  have hnonneg : ∀ r ∈ Ioi x, 0 ≤ condServingDistPDF P c m r := fun r hr ↦ by
    have hr0 : 0 < r := lt_of_le_of_lt hx hr
    rw [condServingDistPDF_apply]; positivity
  have htend_neg : Tendsto (fun t : ℝ ↦ -Real.pi * A * t ^ 2) atTop atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hpiA
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).congr fun t ↦ by
        dsimp only [Function.comp_apply]; ring
  have htend : Tendsto (fun t : ℝ ↦ -K * Real.exp (-Real.pi * A * t ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := -K)).mul (Real.tendsto_exp_atBot.comp htend_neg)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ ↦ hF r) hnonneg htend]
  have hK_eq : K = (1 - Real.exp (-Real.pi * (P.biasWeight m)⁻¹ * P.weightedCacheDensity c *
      P.maxDist ^ 2))⁻¹ := by
    dsimp only [K]; rw [SystemParams.assocProb_def, hA_eq]
    have hexp_pos : 0 < 1 - Real.exp (-Real.pi * (P.biasWeight m)⁻¹ * P.weightedCacheDensity c *
        P.maxDist ^ 2) := by
      have hn : -Real.pi * (P.biasWeight m)⁻¹ * P.weightedCacheDensity c * P.maxDist ^ 2 < 0 := by
        nlinarith [mul_pos (mul_pos Real.pi_pos (inv_pos.2 hv))
          (mul_pos hy (sq_pos_of_pos P.maxDist_pos))]
      linarith [Real.exp_lt_one_iff.2 hn]
    have hc_eq : c m / ((P.biasWeight m)⁻¹ * P.weightedCacheDensity c) =
        P.biasWeight m * c m / P.weightedCacheDensity c := by field_simp [hv.ne', hy.ne']
    rw [hc_eq]
    field_simp [(div_pos (mul_pos hv hcm) hy).ne', hexp_pos.ne']
  have hsub : 0 - (-K * Real.exp (-Real.pi * A * x ^ 2)) = K * Real.exp (-Real.pi * A * x ^ 2) :=
    by ring
  rw [hsub, hK_eq]

/-- Compiling counterexample on `M = 2` (`arXiv:1908.00786v1`, Fig. 5 parameters) showing that the
infinite upper integration limit in the Proof of Proposition 3 (lines 422–423) yields
`∫_{0}^∞ f_{R_0}(r) dr > 1` and `∫_{R}^∞ f_{R_0}(r) dr > 0`, whereas `R_0 ∈ (0, R]` requires
upper limit `R` (`∫_{0}^R f_{R_0}(r) dr = 1`). -/
theorem errata_condServingDist_upperLimit_counterexample :
    ∃ (P : SystemParams 2) (c : Fin 2 → ℝ),
      (∀ i, 0 < c i) ∧ P.IsFeasibleCache c ∧
      (∫ r in (0 : ℝ)..P.maxDist, condServingDistPDF P c 0 r = 1) ∧
      1 < (∫ r in Ioi (0 : ℝ), condServingDistPDF P c 0 r) ∧
      0 < (∫ r in Ioi P.maxDist, condServingDistPDF P c 0 r) := by
  let P : SystemParams 2 :=
    { userDensity := ![0.02, 0.02], trustBias := ![0.1, 0.9], d2dPower := 0.0316, bsPower := 0.1
      bsDensity := 0.0001, pathLossExp := 3, maxDist := 15, sirThreshold := 2
      userDensity_pos := by intro m; fin_cases m <;> norm_num
      trustBias_pos := by intro m; fin_cases m <;> norm_num
      sum_trustBias_eq_one := by simp [Fin.sum_univ_two]; norm_num
      d2dPower_pos := by norm_num, bsPower_pos := by norm_num, bsDensity_nonneg := by norm_num
      two_lt_pathLossExp := by norm_num, maxDist_pos := by norm_num
      sirThreshold_pos := by norm_num }
  let c : Fin 2 → ℝ := ![0.01, 0.01]
  have hc_pos : ∀ i, 0 < c i := by intro i; fin_cases i <;> norm_num [c]
  have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ (hc_pos i).le
  have hc_feas : P.IsFeasibleCache c :=
    (P.isFeasibleCache_iff c).2 fun i ↦ by fin_cases i <;> constructor <;> norm_num [P, c]
  have hy : 0 < P.weightedCacheDensity c := weightedCacheDensity_pos_of_nonneg P hc_nn (hc_pos 0)
  have hv : 0 < P.biasWeight 0 := P.biasWeight_pos 0
  have hneg : -Real.pi * (P.biasWeight 0)⁻¹ * P.weightedCacheDensity c * P.maxDist ^ 2 < 0 := by
    nlinarith [mul_pos (mul_pos Real.pi_pos (inv_pos.2 hv))
      (mul_pos hy (sq_pos_of_pos P.maxDist_pos))]
  have hexp_pos : 0 < Real.exp (-Real.pi * (P.biasWeight 0)⁻¹ * P.weightedCacheDensity c *
      P.maxDist ^ 2) := Real.exp_pos _
  have hexp_lt : Real.exp (-Real.pi * (P.biasWeight 0)⁻¹ * P.weightedCacheDensity c *
      P.maxDist ^ 2) < 1 := Real.exp_lt_one_iff.2 hneg
  have hden_pos : 0 < 1 - Real.exp (-Real.pi * (P.biasWeight 0)⁻¹ * P.weightedCacheDensity c *
      P.maxDist ^ 2) := by linarith
  have hden_lt : 1 - Real.exp (-Real.pi * (P.biasWeight 0)⁻¹ * P.weightedCacheDensity c *
      P.maxDist ^ 2) < 1 := by linarith
  refine ⟨P, c, hc_pos, hc_feas, integral_condServingDistPDF P hc_nn (hc_pos 0), ?_, ?_⟩
  · rw [integral_Ioi_condServingDistPDF P hc_nn (hc_pos 0) le_rfl]
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), Real.exp_zero, mul_one]
    exact one_lt_inv_iff₀.2 ⟨hden_pos, hden_lt⟩
  · rw [integral_Ioi_condServingDistPDF P hc_nn (hc_pos 0) P.maxDist_pos.le]
    exact mul_pos (inv_pos.2 hden_pos) (Real.exp_pos _)

end

end Papers.arxiv_1908_00786
