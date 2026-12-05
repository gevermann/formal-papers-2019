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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1908_00786.Model

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Asymptotic Caching Optimization and Dinkelbach-Type Iterative Algorithm

Large-range (`R → ∞`) asymptotic D2D success probability, linear-programming active-ratio upper
bound, lower-bound subproblem reformulation, KKT optimality equivalence (Proposition 4), and
modified-Newton / Armijo-damped iterative optimization (Algorithm 2) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_00786.asympActiveRatio`, `Papers.arxiv_1908_00786.asympD2DSuccessProb`,
  `Papers.arxiv_1908_00786.tendsto_assocProb_atTop_maxDist`,
  `Papers.arxiv_1908_00786.tendsto_activeRatio_atTop_maxDist`,
  `Papers.arxiv_1908_00786.tendsto_d2dSuccessProb_atTop_maxDist`: `R → ∞` asymptotic limits
  (`arXiv:1908.00786v1`, Eqs. (56)–(57)).
- `Papers.arxiv_1908_00786.yMinLP`, `Papers.arxiv_1908_00786.exists_isMinOn_yMinLP`,
  `Papers.arxiv_1908_00786.activeRatioUpperBound`,
  `Papers.arxiv_1908_00786.asympActiveRatio_le_activeRatioUpperBound`,
  `Papers.arxiv_1908_00786.asympSuccessProbLowerBound`,
  `Papers.arxiv_1908_00786.asympSuccessProbLowerBound_le_asympD2DSuccessProb`: LP active-ratio
  upper bound and asymptotic success probability lower bound (Eqs. (58)–(61)).
- `Papers.arxiv_1908_00786.asympSubObj`, `Papers.arxiv_1908_00786.epigraph_P32_equiv_P41`,
  `Papers.arxiv_1908_00786.epigraph_P41_iff_exists_P32`,
  `Papers.arxiv_1908_00786.asympDinkelbachObj`, `Papers.arxiv_1908_00786.IsP32KKT`,
  `Papers.arxiv_1908_00786.proposition4_dinkelbach_kkt_optimality`: subproblem `𝒫4.1`,
  epigraph form, and Proposition 4 (Eqs. (62)–(65)).
- `Papers.arxiv_1908_00786.alg2Armijo_holds_one`,
  `Papers.arxiv_1908_00786.alg2Step_dinkelbach_nonneg`,
  `Papers.arxiv_1908_00786.alg2StoppingPoint_isKKT`,
  `Papers.arxiv_1908_00786.exists_p32KKT`,
  `Papers.arxiv_1908_00786.exists_biased_p32KKT_fin2`: Algorithm 2 (Eqs. (76)–(83)) Armijo
  damping, surrogate nonnegativity, KKT convergence, KKT existence, and biased `M = 2` witness.
- `Papers.arxiv_1908_00786.errata_KT1_missing_activeRatio_counterexample`,
  `Papers.arxiv_1908_00786.errata_KT1_literal_counterexample`,
  `Papers.arxiv_1908_00786.errata_KT5_sign_counterexample`: genuine-carrier counterexamples to
  the KKT display discrepancies in Eqs. (68) and (72).

## Source correspondence

Formalizes Section IV-C (`arXiv:1908.00786v1`, `2018_07_18_TMC_Version.tex`, lines 716–889):
Eqs. (56)–(65), Proposition 4 (lines 782–833, KKT system Eqs. (68)–(74)), and Algorithm 2
(lines 835–889, Eqs. (76)–(83)).

## Formalization notes

In intermediate KKT stationarity display Eq. (68) (line 813), the first sum writes `v_i` instead
of `v_m` and `\overline{\rho}_m` multiplying `u_m^* \beta_m^* v_m \theta_I` is omitted, while
Eq. (72) (line 817) reverses `≥ 0` to `≤ 0`. Proposition 4 holds with the exact KKT system, and
compiling counterexamples to the literal displays are proved in
`errata_KT1_missing_activeRatio_counterexample`, `errata_KT1_literal_counterexample`, and
`errata_KT5_sign_counterexample`. See `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_1908_00786

open Filter Set Topology

public section

/-! ### 1. Asymptotic (`R → ∞`) Active Ratio and D2D Success Probability -/

/-- Asymptotic active transmitter ratio `ρ_m^∞ = 1 - (1 + v_m (λ_0 - x) / (3.5 ∑_i v_i c_i))^{-3.5}`
(`arXiv:1908.00786v1`, Eq. (57), line 728). -/
noncomputable def asympActiveRatio {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) (m : Fin M) : ℝ :=
  1 - (1 + P.biasWeight m * (P.totalUserDensity - totalCacheDensity c) /
    ((7 / 2 : ℝ) * P.weightedCacheDensity c)) ^ (-(7 / 2 : ℝ))

theorem asympActiveRatio_def {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) (m : Fin M) :
    asympActiveRatio P c m =
      1 - (1 + P.biasWeight m * (P.totalUserDensity - totalCacheDensity c) /
        ((7 / 2 : ℝ) * P.weightedCacheDensity c)) ^ (-(7 / 2 : ℝ)) := by
  rw [asympActiveRatio]

/-- Bounds `0 ≤ ρ_m^∞ < 1`, with strict positivity `0 < ρ_m^∞` when `∑_k c_k < λ_0`. -/
theorem asympActiveRatio_bounds {M : ℕ} (P : SystemParams M) {c : Fin M → ℝ}
    (hy : 0 < P.weightedCacheDensity c) (hx : totalCacheDensity c ≤ P.totalUserDensity)
    (m : Fin M) :
    0 ≤ asympActiveRatio P c m ∧ asympActiveRatio P c m < 1 ∧
      (totalCacheDensity c < P.totalUserDensity → 0 < asympActiveRatio P c m) := by
  rw [asympActiveRatio_def]
  set q := P.biasWeight m * (P.totalUserDensity - totalCacheDensity c) /
    ((7 / 2 : ℝ) * P.weightedCacheDensity c)
  have hq : 0 ≤ q := div_nonneg (mul_nonneg (P.biasWeight_pos m).le (sub_nonneg.2 hx))
    (by positivity)
  have hbase : 1 ≤ 1 + q := by linarith
  have hpow_pos : 0 < (1 + q) ^ (-(7 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hpow_le : (1 + q) ^ (-(7 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hbase (by norm_num))
  refine ⟨by linarith, by linarith, fun hlt => ?_⟩
  have hq_pos : 0 < q := div_pos (mul_pos (P.biasWeight_pos m) (sub_pos.2 hlt)) (by positivity)
  have hpow_lt : (1 + q) ^ (-(7 / 2 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
  linarith

/-- Asymptotic D2D success probability `ℙ_s^∞` in the large-range limit `R → ∞`
(`arXiv:1908.00786v1`, Eq. (56), line 722). -/
noncomputable def asympD2DSuccessProb {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) : ℝ :=
  ∑ m, (c m * P.biasWeight m) /
    (P.weightedCacheDensity c +
      P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp * P.biasWeight m +
      c m * asympActiveRatio P c m * thetaI P.sirThreshold P.pathLossExp * P.biasWeight m)

theorem asympD2DSuccessProb_def {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ) :
    asympD2DSuccessProb P c =
      ∑ m, (c m * P.biasWeight m) /
        (P.weightedCacheDensity c +
          P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp *
            P.biasWeight m +
          c m * asympActiveRatio P c m * thetaI P.sirThreshold P.pathLossExp *
            P.biasWeight m) := by
  rw [asympD2DSuccessProb]

/-- Bounds `0 ≤ ℙ_s^∞ ≤ 1` for nonnegative caching densities with `∑_k c_k ≤ λ_0`. -/
theorem asympD2DSuccessProb_nonneg_and_le_one {M : ℕ} (P : SystemParams M) {c : Fin M → ℝ}
    (hc : ∀ m, 0 ≤ c m) (hy : 0 < P.weightedCacheDensity c)
    (hx : totalCacheDensity c ≤ P.totalUserDensity) :
    0 ≤ asympD2DSuccessProb P c ∧ asympD2DSuccessProb P c ≤ 1 := by
  rw [asympD2DSuccessProb_def]
  have hB : 0 ≤ P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp :=
    mul_nonneg P.bsDensity_nonneg
      (thetaB_pos P.sirThreshold_pos P.bsPower_pos P.d2dPower_pos P.two_lt_pathLossExp).le
  have hthI := thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp
  refine ⟨Finset.sum_nonneg fun m _ => ?_, ?_⟩
  · have hρ := (asympActiveRatio_bounds P hy hx m).1
    have hv := P.biasWeight_pos m
    exact div_nonneg (mul_nonneg (hc m) hv.le)
      (by nlinarith [mul_nonneg hB hv.le,
        mul_nonneg (mul_nonneg (hc m) hρ) (mul_nonneg hthI.le hv.le)])
  · have hle : ∀ m ∈ Finset.univ, (c m * P.biasWeight m) /
        (P.weightedCacheDensity c +
          P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp *
            P.biasWeight m +
          c m * asympActiveRatio P c m * thetaI P.sirThreshold P.pathLossExp *
            P.biasWeight m) ≤
        (c m * P.biasWeight m) / P.weightedCacheDensity c := fun m _ => by
      have hρ := (asympActiveRatio_bounds P hy hx m).1
      have hv := P.biasWeight_pos m
      exact div_le_div_of_nonneg_left (mul_nonneg (hc m) hv.le) hy (by
        nlinarith [mul_nonneg hB hv.le,
          mul_nonneg (mul_nonneg (hc m) hρ) (mul_nonneg hthI.le hv.le)])
    calc ∑ m, (c m * P.biasWeight m) /
          (P.weightedCacheDensity c +
            P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp *
              P.biasWeight m +
            c m * asympActiveRatio P c m * thetaI P.sirThreshold P.pathLossExp *
              P.biasWeight m)
        ≤ ∑ m, (c m * P.biasWeight m) / P.weightedCacheDensity c := Finset.sum_le_sum hle
      _ = 1 := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hy.ne', P.weightedCacheDensity_def]
          exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- Parameter record obtained by varying the maximum D2D range `R > 0`. -/
def SystemParams.withMaxDist {M : ℕ} (P : SystemParams M) {R : ℝ} (hR : 0 < R) :
    SystemParams M where
  userDensity := P.userDensity
  trustBias := P.trustBias
  d2dPower := P.d2dPower
  bsPower := P.bsPower
  bsDensity := P.bsDensity
  pathLossExp := P.pathLossExp
  maxDist := R
  sirThreshold := P.sirThreshold
  userDensity_pos := P.userDensity_pos
  trustBias_pos := P.trustBias_pos
  sum_trustBias_eq_one := P.sum_trustBias_eq_one
  d2dPower_pos := P.d2dPower_pos
  bsPower_pos := P.bsPower_pos
  bsDensity_nonneg := P.bsDensity_nonneg
  two_lt_pathLossExp := P.two_lt_pathLossExp
  maxDist_pos := hR
  sirThreshold_pos := P.sirThreshold_pos

private lemma tendsto_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ => Real.exp (-a * R ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => -a * R ^ 2) atTop atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop ha (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).congr
      fun R => by dsimp only [Function.comp_apply]; ring
  exact Real.tendsto_exp_atBot.comp h1

private lemma tendsto_const_mul_sq_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ => a * R ^ 2) atTop atTop :=
  Filter.Tendsto.const_mul_atTop ha (tendsto_pow_atTop (by norm_num : 2 ≠ 0))

/-- Large-range limit `lim_{R → ∞} 𝒫_m(R) = v_m c_m / ∑_i v_i c_i` of the group association
probability (`arXiv:1908.00786v1`, Section IV-C). -/
theorem tendsto_assocProb_atTop_maxDist {M : ℕ} [NeZero M] (P : SystemParams M) {c : Fin M → ℝ}
    (hc : ∀ i, 0 < c i) (m : Fin M) :
    Tendsto (fun R : ℝ => if hR : 0 < R then (P.withMaxDist hR).assocProb c m else 0)
      atTop (𝓝 (P.biasWeight m * c m / P.weightedCacheDensity c)) := by
  have hy := P.weightedCacheDensity_pos hc
  have hv := P.biasWeight_pos m
  have ha : 0 < Real.pi * (P.biasWeight m)⁻¹ * P.weightedCacheDensity c :=
    mul_pos (mul_pos Real.pi_pos (inv_pos.2 hv)) hy
  have hlim : Tendsto (fun R : ℝ => (P.biasWeight m * c m / P.weightedCacheDensity c) *
      (1 - Real.exp (-(Real.pi * (P.biasWeight m)⁻¹ * P.weightedCacheDensity c) * R ^ 2)))
      atTop (𝓝 (P.biasWeight m * c m / P.weightedCacheDensity c)) := by
    simpa using (tendsto_const_nhds (x := P.biasWeight m * c m / P.weightedCacheDensity c)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_exp_neg_mul_sq ha))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hbw : ∀ k, (P.withMaxDist hR).biasWeight k = P.biasWeight k := fun k => by
    simp only [SystemParams.biasWeight_def, SystemParams.withMaxDist]
  have hwcd : (P.withMaxDist hR).weightedCacheDensity c = P.weightedCacheDensity c := by
    simp only [SystemParams.weightedCacheDensity_def, hbw]
  rw [dite_eq_left hR, SystemParams.assocProb_def, hbw, hwcd]
  dsimp only [SystemParams.withMaxDist]
  ring_nf

/-- Large-range limit `lim_{R → ∞} ρ_m(R) = ρ_m^∞` of the active transmitter ratio
(`arXiv:1908.00786v1`, Eq. (57)). -/
theorem tendsto_activeRatio_atTop_maxDist {M : ℕ} [NeZero M] (P : SystemParams M) {c : Fin M → ℝ}
    (hc : ∀ i, 0 < c i) (hx : totalCacheDensity c ≤ P.totalUserDensity) (m : Fin M) :
    Tendsto (fun R : ℝ => if hR : 0 < R then (P.withMaxDist hR).activeRatio c m else 0)
      atTop (𝓝 (asympActiveRatio P c m)) := by
  have hy := P.weightedCacheDensity_pos hc
  have hv := P.biasWeight_pos m
  have hcm := hc m
  set ur := P.totalUserDensity - totalCacheDensity c
  have hur : 0 ≤ ur := sub_nonneg.2 hx
  set pInf := P.biasWeight m * c m / P.weightedCacheDensity c
  have hpInf : 0 < pInf := div_pos (mul_pos hv hcm) hy
  have hp_lim := tendsto_assocProb_atTop_maxDist P hc m
  set pFn : ℝ → ℝ := fun R => if hR : 0 < R then (P.withMaxDist hR).assocProb c m else 0
  have hbase_lim : Tendsto (fun R : ℝ => 1 + pFn R * ur / ((7 / 2 : ℝ) * c m))
      atTop (𝓝 (1 + pInf * ur / ((7 / 2 : ℝ) * c m))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).add
      ((hp_lim.mul (tendsto_const_nhds (x := ur))).div_const _)
  have hbase_pos : 0 < 1 + pInf * ur / ((7 / 2 : ℝ) * c m) := by
    have : 0 ≤ pInf * ur / ((7 / 2 : ℝ) * c m) :=
      div_nonneg (mul_nonneg hpInf.le hur) (by positivity)
    linarith
  have hpow_lim : Tendsto (fun R : ℝ => (1 + pFn R * ur / ((7 / 2 : ℝ) * c m)) ^ (-(7 / 2 : ℝ)))
      atTop (𝓝 ((1 + pInf * ur / ((7 / 2 : ℝ) * c m)) ^ (-(7 / 2 : ℝ)))) :=
    hbase_lim.rpow_const (Or.inl hbase_pos.ne')
  have hcoeff_lim : Tendsto (fun R : ℝ => (7 / 2 : ℝ) * c m / pFn R)
      atTop (𝓝 ((7 / 2 : ℝ) * c m / pInf)) :=
    (tendsto_const_nhds (x := (7 / 2 : ℝ) * c m)).div hp_lim hpInf.ne'
  have harg0_lim : Tendsto (fun R : ℝ => ((7 / 2 : ℝ) * c m / pFn R) * Real.pi * R ^ 2)
      atTop atTop := by
    have hpos : 0 < ((7 / 2 : ℝ) * c m / pInf) * Real.pi :=
      mul_pos (div_pos (by positivity) hpInf) Real.pi_pos
    have hmul1 := Filter.Tendsto.pos_mul_atTop hpos
      (hcoeff_lim.mul (tendsto_const_nhds (x := Real.pi)))
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    exact hmul1.congr fun R => by ring
  have harg1_lim : Tendsto (fun R : ℝ => (ur + (7 / 2 : ℝ) * c m / pFn R) * Real.pi * R ^ 2)
      atTop atTop := by
    have hpos : 0 < (ur + (7 / 2 : ℝ) * c m / pInf) * Real.pi :=
      mul_pos (add_pos_of_nonneg_of_pos hur (div_pos (by positivity) hpInf)) Real.pi_pos
    have hmul1 := Filter.Tendsto.pos_mul_atTop hpos
      (((tendsto_const_nhds (x := ur)).add hcoeff_lim).mul (tendsto_const_nhds (x := Real.pi)))
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    exact hmul1.congr fun R => by ring
  have hgam_pos : 0 < Real.Gamma (7 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hgam0_lim :=
    (TauCeti.tendsto_lowerIncompleteGamma_atTop (by norm_num : (0 : ℝ) < 7 / 2)).comp harg0_lim
  have hgam1_lim :=
    (TauCeti.tendsto_lowerIncompleteGamma_atTop (by norm_num : (0 : ℝ) < 7 / 2)).comp harg1_lim
  have hratio_lim : Tendsto (fun R : ℝ =>
      TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
          ((ur + (7 / 2 : ℝ) * c m / pFn R) * Real.pi * R ^ 2) /
        TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
          (((7 / 2 : ℝ) * c m / pFn R) * Real.pi * R ^ 2))
      atTop (𝓝 1) := by
    have hdiv : Tendsto (fun R : ℝ =>
        TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
            ((ur + (7 / 2 : ℝ) * c m / pFn R) * Real.pi * R ^ 2) /
          TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
            (((7 / 2 : ℝ) * c m / pFn R) * Real.pi * R ^ 2))
        atTop (𝓝 (Real.Gamma (7 / 2 : ℝ) / Real.Gamma (7 / 2 : ℝ))) :=
      hgam1_lim.div hgam0_lim hgam_pos.ne'
    simpa [div_self hgam_pos.ne'] using hdiv
  have hfull_lim : Tendsto (fun R : ℝ =>
      1 - (1 + pFn R * ur / ((7 / 2 : ℝ) * c m)) ^ (-(7 / 2 : ℝ)) *
        (TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
            ((ur + (7 / 2 : ℝ) * c m / pFn R) * Real.pi * R ^ 2) /
          TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
            (((7 / 2 : ℝ) * c m / pFn R) * Real.pi * R ^ 2)))
      atTop (𝓝 (asympActiveRatio P c m)) := by
    have heq : 1 - (1 + pInf * ur / ((7 / 2 : ℝ) * c m)) ^ (-(7 / 2 : ℝ)) * 1 =
        asympActiveRatio P c m := by
      rw [mul_one, asympActiveRatio_def]; dsimp only [pInf, ur]
      congr 3; field_simp [hy.ne', hcm.ne']
    rw [← heq]
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub (hpow_lim.mul hratio_lim)
  refine hfull_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  simp only [pFn, dite_eq_left hR, SystemParams.activeRatio_def, SystemParams.withMaxDist, ur]
  rw [SystemParams.totalUserDensity_def, totalCacheDensity_def]
  have hur' : ∑ k, (P.userDensity k - c k) = ∑ k, P.userDensity k - ∑ k, c k :=
    Finset.sum_sub_distrib P.userDensity c
  rw [hur']

/-- Large-range limit `lim_{R → ∞} ℙ_s(R) = ℙ_s^∞` of the D2D success probability
(`arXiv:1908.00786v1`, Eq. (56)). -/
theorem tendsto_d2dSuccessProb_atTop_maxDist {M : ℕ} [NeZero M] (P : SystemParams M)
    {c : Fin M → ℝ} (hc : ∀ i, 0 < c i) (hc_le : ∀ i, c i ≤ P.userDensity i) :
    Tendsto (fun R : ℝ => if hR : 0 < R then (P.withMaxDist hR).d2dSuccessProb c else 0)
      atTop (𝓝 (asympD2DSuccessProb P c)) := by
  have hx : totalCacheDensity c ≤ P.totalUserDensity := by
    rw [totalCacheDensity_def, P.totalUserDensity_def]
    exact Finset.sum_le_sum fun i _ => hc_le i
  have hy := P.weightedCacheDensity_pos hc
  have hB : 0 ≤ P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp :=
    mul_nonneg P.bsDensity_nonneg
      (thetaB_pos P.sirThreshold_pos P.bsPower_pos P.d2dPower_pos P.two_lt_pathLossExp).le
  have hthI := thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp
  rw [asympD2DSuccessProb_def]
  have hterm : ∀ m ∈ Finset.univ, Tendsto (fun R : ℝ =>
      if hR : 0 < R then
        Real.pi * R ^ 2 * (c m * successKernel ((P.withMaxDist hR).phiTerm c m))
      else 0) atTop
      (𝓝 ((c m * P.biasWeight m) /
        (P.weightedCacheDensity c +
          P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp *
            P.biasWeight m +
          c m * asympActiveRatio P c m * thetaI P.sirThreshold P.pathLossExp *
            P.biasWeight m))) := fun m _ => by
    have hv := P.biasWeight_pos m
    have hcm := hc m
    set D0 := P.weightedCacheDensity c / P.biasWeight m +
      P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp +
      c m * asympActiveRatio P c m * thetaI P.sirThreshold P.pathLossExp
    have hD0 : 0 < D0 := by
      have hρ := (asympActiveRatio_bounds P hy hx m).1
      have : 0 < P.weightedCacheDensity c / P.biasWeight m := div_pos hy hv
      nlinarith [mul_nonneg (mul_nonneg hcm.le hρ) hthI.le]
    set ρFn : ℝ → ℝ := fun R => if hR : 0 < R then (P.withMaxDist hR).activeRatio c m else 0
    set DFn : ℝ → ℝ := fun R => P.weightedCacheDensity c / P.biasWeight m +
      P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp +
      c m * ρFn R * thetaI P.sirThreshold P.pathLossExp
    have hDFn_lim : Tendsto DFn atTop (𝓝 D0) :=
      (tendsto_const_nhds (x := P.weightedCacheDensity c / P.biasWeight m +
        P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp)).add
        (((tendsto_const_nhds (x := c m)).mul
          (tendsto_activeRatio_atTop_maxDist P hc hx m)).mul
          (tendsto_const_nhds (x := thetaI P.sirThreshold P.pathLossExp)))
    have hphi_atTop : Tendsto (fun R : ℝ => Real.pi * R ^ 2 * DFn R) atTop atTop := by
      have hpos : 0 < Real.pi * D0 := mul_pos Real.pi_pos hD0
      have hmul := Filter.Tendsto.pos_mul_atTop hpos
        ((tendsto_const_nhds (x := Real.pi)).mul hDFn_lim)
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      exact hmul.congr fun R => by ring
    have hexp_lim : Tendsto (fun R : ℝ => 1 - Real.exp (-(Real.pi * R ^ 2 * DFn R)))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hphi_atTop))
    have hquot_lim : Tendsto (fun R : ℝ =>
        (c m / DFn R) * (1 - Real.exp (-(Real.pi * R ^ 2 * DFn R))))
        atTop (𝓝 (c m / D0)) := by
      simpa using ((tendsto_const_nhds (x := c m)).div hDFn_lim hD0.ne').mul hexp_lim
    have hval_eq : c m / D0 = (c m * P.biasWeight m) /
        (P.weightedCacheDensity c +
          P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp *
            P.biasWeight m +
          c m * asympActiveRatio P c m * thetaI P.sirThreshold P.pathLossExp *
            P.biasWeight m) := by
      dsimp only [D0]; field_simp [hv.ne']
    rw [← hval_eq]
    refine hquot_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hDFn_lim.eventually (Ioi_mem_nhds hD0)] with R hR hDFn_pos
    rw [dite_eq_left hR]
    have hphi_eq : (P.withMaxDist hR).phiTerm c m = Real.pi * R ^ 2 * DFn R := by
      rw [SystemParams.phiTerm_def]; dsimp only [DFn, ρFn, SystemParams.withMaxDist]
      rw [dite_eq_left hR]
      have hsum : ∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) =
          P.weightedCacheDensity c / P.biasWeight m := by
        rw [P.weightedCacheDensity_def, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.div_rpow (P.trustBias_pos i).le (P.trustBias_pos m).le,
          ← P.biasWeight_def, ← P.biasWeight_def]; ring
      rw [hsum]
    have hphi_pos : 0 < (P.withMaxDist hR).phiTerm c m := by
      rw [hphi_eq]; exact mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos hR)) hDFn_pos
    rw [hphi_eq] at hphi_pos
    rw [hphi_eq, successKernel_of_ne_zero hphi_pos.ne']
    field_simp [Real.pi_ne_zero, hR.ne', hDFn_pos.ne']
  have hsum := tendsto_finsetSum Finset.univ hterm
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [dite_eq_left hR, (P.withMaxDist hR).d2dSuccessProb_eq_sum_successKernel hc hc_le,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [dite_eq_left hR]; dsimp only [SystemParams.withMaxDist]

/-! ### 2. LP Active-Ratio Upper Bound and Asymptotic Success Probability Lower Bound -/

/-- Feasible simplex-box set `{c | 0 ≤ c_m ≤ λ_m, ∑_m c_m = x̄}` of LP Problem (59). -/
def lpFeasibleSet {M : ℕ} (P : SystemParams M) (xbar : ℝ) : Set (Fin M → ℝ) :=
  {c | P.IsFeasibleCache c ∧ ∑ m, c m = xbar}

theorem lpFeasibleSet_iff {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ) :
    c ∈ lpFeasibleSet P xbar ↔ P.IsFeasibleCache c ∧ ∑ m, c m = xbar := by
  rw [lpFeasibleSet, mem_ofPred_eq]

/-- Minimum weighted caching density `y^{\min} = \min_{c} ∑_i v_i c_i` over `lpFeasibleSet P xbar`
(`arXiv:1908.00786v1`, Problem (59), lines 735–741). -/
noncomputable def yMinLP {M : ℕ} (P : SystemParams M) (xbar : ℝ) : ℝ :=
  sInf ((fun c => P.weightedCacheDensity c) '' lpFeasibleSet P xbar)

theorem yMinLP_def {M : ℕ} (P : SystemParams M) (xbar : ℝ) :
    yMinLP P xbar = sInf ((fun c => P.weightedCacheDensity c) '' lpFeasibleSet P xbar) := by
  rw [yMinLP]

/-- Compactness, nonemptiness, attainment, lower-bound property, and positivity of `yMinLP P xbar`
for every `xbar ∈ [0, P.totalUserDensity]`. -/
theorem exists_isMinOn_yMinLP {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    (hx : xbar ∈ Icc 0 P.totalUserDensity) :
    ∃ cMin ∈ lpFeasibleSet P xbar,
      yMinLP P xbar = P.weightedCacheDensity cMin ∧
      (∀ c ∈ lpFeasibleSet P xbar, yMinLP P xbar ≤ P.weightedCacheDensity c) ∧
      (0 < xbar → 0 < yMinLP P xbar) := by
  have hcomp : IsCompact (lpFeasibleSet P xbar) := by
    have hbox : IsCompact (Set.pi Set.univ fun m : Fin M => Icc (0 : ℝ) (P.userDensity m)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have heq : lpFeasibleSet P xbar =
        (Set.pi Set.univ fun m : Fin M => Icc (0 : ℝ) (P.userDensity m)) ∩
          {c : Fin M → ℝ | ∑ m, c m = xbar} := by
      ext c
      simp only [mem_inter_iff, lpFeasibleSet_iff, P.isFeasibleCache_iff, Set.mem_pi,
        Set.mem_univ, forall_true_left, mem_Icc, Set.mem_ofPred_eq]
    rw [heq]
    refine hbox.inter_right (isClosed_eq ?_ continuous_const)
    exact continuous_finsetSum Finset.univ fun m _ => continuous_apply m
  have hne : (lpFeasibleSet P xbar).Nonempty := by
    rcases eq_or_lt_of_le (show 0 ≤ P.totalUserDensity by
      rw [P.totalUserDensity_def]; exact Finset.sum_nonneg fun m _ => (P.userDensity_pos m).le)
      with htot0 | htot_pos
    · have hx0 : xbar = 0 := le_antisymm (hx.2.trans htot0.symm.le) hx.1
      refine ⟨0, (lpFeasibleSet_iff P xbar 0).2 ⟨(P.isFeasibleCache_iff 0).2 fun m =>
        ⟨le_rfl, (P.userDensity_pos m).le⟩, by simp [hx0]⟩⟩
    · let c0 : Fin M → ℝ := fun m => (xbar / P.totalUserDensity) * P.userDensity m
      refine ⟨c0, (lpFeasibleSet_iff P xbar c0).2 ⟨(P.isFeasibleCache_iff c0).2 fun m =>
        ⟨mul_nonneg (div_nonneg hx.1 htot_pos.le) (P.userDensity_pos m).le,
          mul_le_of_le_one_left (P.userDensity_pos m).le ((div_le_one htot_pos).2 hx.2)⟩, ?_⟩⟩
      simp only [c0, ← Finset.mul_sum, ← P.totalUserDensity_def, div_mul_cancel₀ _ htot_pos.ne']
  have hcont : Continuous (fun c : Fin M → ℝ => P.weightedCacheDensity c) := by
    have heq : (fun c : Fin M → ℝ => P.weightedCacheDensity c) =
        fun c => ∑ i, P.biasWeight i * c i := funext P.weightedCacheDensity_def
    rw [heq]; exact continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul (continuous_apply i)
  obtain ⟨cMin, hcMin_mem, hcMin_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hy_eq : yMinLP P xbar = P.weightedCacheDensity cMin :=
    le_antisymm
      (csInf_le ⟨P.weightedCacheDensity cMin, by rintro _ ⟨c, hc, rfl⟩; exact hcMin_min hc⟩
        ⟨cMin, hcMin_mem, rfl⟩)
      (le_csInf (hne.image _) (by rintro _ ⟨c, hc, rfl⟩; exact hcMin_min hc))
  refine ⟨cMin, hcMin_mem, hy_eq, fun c hc => hy_eq ▸ hcMin_min hc, fun hx_pos => ?_⟩
  rw [hy_eq, P.weightedCacheDensity_def]
  have hcb := (P.isFeasibleCache_iff cMin).1 ((lpFeasibleSet_iff P xbar cMin).1 hcMin_mem).1
  have hsum := ((lpFeasibleSet_iff P xbar cMin).1 hcMin_mem).2
  have hex : ∃ m : Fin M, 0 < cMin m := by
    by_contra! hall
    have hzero : ∑ m, cMin m = 0 := Finset.sum_eq_zero fun m _ => le_antisymm (hall m) (hcb m).1
    linarith
  obtain ⟨m₀, hm₀⟩ := hex
  exact Finset.sum_pos' (fun m _ => mul_nonneg (P.biasWeight_pos m).le (hcb m).1)
    ⟨m₀, Finset.mem_univ m₀, mul_pos (P.biasWeight_pos m₀) hm₀⟩

/-- Active transmitter ratio upper bound
`\overline{\rho}_m = 1 - (1 + v_m (λ_0 - x) / (3.5 y^{\min}))^{-3.5}`
(`arXiv:1908.00786v1`, Eq. (58), line 732). -/
noncomputable def activeRatioUpperBound {M : ℕ} (P : SystemParams M) (xbar : ℝ) (m : Fin M) : ℝ :=
  1 - (1 + P.biasWeight m * (P.totalUserDensity - xbar) /
    ((7 / 2 : ℝ) * yMinLP P xbar)) ^ (-(7 / 2 : ℝ))

theorem activeRatioUpperBound_def {M : ℕ} (P : SystemParams M) (xbar : ℝ) (m : Fin M) :
    activeRatioUpperBound P xbar m =
      1 - (1 + P.biasWeight m * (P.totalUserDensity - xbar) /
        ((7 / 2 : ℝ) * yMinLP P xbar)) ^ (-(7 / 2 : ℝ)) := by
  rw [activeRatioUpperBound]

private lemma lpFeasibleSet_pos_and_le {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    {c : Fin M → ℝ} (hx_pos : 0 < xbar) (hc : c ∈ lpFeasibleSet P xbar) :
    (∀ k, 0 ≤ c k ∧ c k ≤ P.userDensity k) ∧ totalCacheDensity c = xbar ∧
      xbar ≤ P.totalUserDensity ∧ 0 < yMinLP P xbar ∧
      yMinLP P xbar ≤ P.weightedCacheDensity c ∧ 0 < P.weightedCacheDensity c := by
  obtain ⟨hc_feas, hc_sum⟩ := (lpFeasibleSet_iff P xbar c).1 hc
  have hcb := (P.isFeasibleCache_iff c).1 hc_feas
  have hx_le : xbar ≤ P.totalUserDensity := by
    rw [← hc_sum, P.totalUserDensity_def]; exact Finset.sum_le_sum fun k _ => (hcb k).2
  obtain ⟨_, _, _, hyMin_le, hyMin_pos_fn⟩ := exists_isMinOn_yMinLP P ⟨hx_pos.le, hx_le⟩
  have hyMin_pos : 0 < yMinLP P xbar := hyMin_pos_fn hx_pos
  have hy_le : yMinLP P xbar ≤ P.weightedCacheDensity c := hyMin_le c hc
  exact ⟨hcb, (totalCacheDensity_def c).trans hc_sum, hx_le, hyMin_pos, hy_le,
    hyMin_pos.trans_le hy_le⟩

/-- Monotone upper bound `ρ_m^∞(c) ≤ \overline{\rho}_m(x̄) < 1` for every feasible `c` with
`∑_m c_m = x̄` (`arXiv:1908.00786v1`, lines 730–734). -/
theorem asympActiveRatio_le_activeRatioUpperBound {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    {c : Fin M → ℝ} (hx_pos : 0 < xbar) (hc : c ∈ lpFeasibleSet P xbar) (m : Fin M) :
    asympActiveRatio P c m ≤ activeRatioUpperBound P xbar m ∧
      0 ≤ activeRatioUpperBound P xbar m ∧ activeRatioUpperBound P xbar m < 1 := by
  obtain ⟨_, htot_eq, hx_le, hyMin_pos, hy_le, hy_pos⟩ := lpFeasibleSet_pos_and_le P hx_pos hc
  have hv := P.biasWeight_pos m
  have hu : 0 ≤ P.totalUserDensity - xbar := sub_nonneg.2 hx_le
  set q1 := P.biasWeight m * (P.totalUserDensity - xbar) / ((7 / 2 : ℝ) * P.weightedCacheDensity c)
  set q2 := P.biasWeight m * (P.totalUserDensity - xbar) / ((7 / 2 : ℝ) * yMinLP P xbar)
  have hq1_nn : 0 ≤ q1 := div_nonneg (mul_nonneg hv.le hu) (by positivity)
  have hq12 : q1 ≤ q2 := by
    dsimp only [q1, q2]
    exact div_le_div_of_nonneg_left (mul_nonneg hv.le hu) (by positivity)
      (mul_le_mul_of_nonneg_left hy_le (by norm_num))
  have hpow12 : (1 + q2) ^ (-(7 / 2 : ℝ)) ≤ (1 + q1) ^ (-(7 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
  have hpow2_pos : 0 < (1 + q2) ^ (-(7 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hpow2_le : (1 + q2) ^ (-(7 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))
  rw [asympActiveRatio_def, activeRatioUpperBound_def, htot_eq]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Asymptotic D2D success probability lower bound `\underline{\mathbb{P}_s^\infty}`
(`arXiv:1908.00786v1`, Eq. (60), line 745). -/
noncomputable def asympSuccessProbLowerBound {M : ℕ} (P : SystemParams M) (xbar : ℝ)
    (c : Fin M → ℝ) : ℝ :=
  ∑ m, (c m * P.biasWeight m) /
    (P.weightedCacheDensity c +
      P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp * P.biasWeight m +
      c m * activeRatioUpperBound P xbar m * thetaI P.sirThreshold P.pathLossExp * P.biasWeight m)

theorem asympSuccessProbLowerBound_def {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ) :
    asympSuccessProbLowerBound P xbar c =
      ∑ m, (c m * P.biasWeight m) /
        (P.weightedCacheDensity c +
          P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp *
            P.biasWeight m +
          c m * activeRatioUpperBound P xbar m * thetaI P.sirThreshold P.pathLossExp *
            P.biasWeight m) := by
  rw [asympSuccessProbLowerBound]

/-- Lower-bound inequality `\underline{\mathbb{P}_s^\infty}(c) ≤ \mathbb{P}_s^\infty(c)` for
every feasible `c` with `∑_m c_m = x̄ > 0` (`arXiv:1908.00786v1`, lines 743–746). -/
theorem asympSuccessProbLowerBound_le_asympD2DSuccessProb {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    {c : Fin M → ℝ} (hx_pos : 0 < xbar) (hc : c ∈ lpFeasibleSet P xbar) :
    asympSuccessProbLowerBound P xbar c ≤ asympD2DSuccessProb P c := by
  obtain ⟨hcb, hc_sum, hx_le, _, _, hy_pos⟩ := lpFeasibleSet_pos_and_le P hx_pos hc
  have hB := mul_nonneg P.bsDensity_nonneg
    (thetaB_pos P.sirThreshold_pos P.bsPower_pos P.d2dPower_pos P.two_lt_pathLossExp).le
  have hthI := thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp
  rw [asympSuccessProbLowerBound_def, asympD2DSuccessProb_def]
  refine Finset.sum_le_sum fun m _ => ?_
  have hρ_le := (asympActiveRatio_le_activeRatioUpperBound P hx_pos hc m).1
  have hρ_nn := (asympActiveRatio_bounds P hy_pos (hc_sum.symm ▸ hx_le) m).1
  have hv := P.biasWeight_pos m
  have hden_pos : 0 < P.weightedCacheDensity c +
      P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp * P.biasWeight m +
      c m * asympActiveRatio P c m * thetaI P.sirThreshold P.pathLossExp * P.biasWeight m := by
    nlinarith [mul_nonneg hB hv.le,
      mul_nonneg (mul_nonneg (hcb m).1 hρ_nn) (mul_nonneg hthI.le hv.le)]
  exact div_le_div_of_nonneg_left (mul_nonneg (hcb m).1 hv.le) hden_pos (by
    have : c m * asympActiveRatio P c m * thetaI P.sirThreshold P.pathLossExp * P.biasWeight m ≤
        c m * activeRatioUpperBound P xbar m * thetaI P.sirThreshold P.pathLossExp *
          P.biasWeight m := by
      gcongr
      exact (hcb m).1
    linarith)

/-- Asymptotic offloading gain objective
`\mathcal{U}^\infty(c) = (λ_0 - x̄) \underline{\mathbb{P}_s^\infty}(c)` of Problem `𝒫4`
(`arXiv:1908.00786v1`, Eq. (61a), line 751). -/
noncomputable def asympOffloadingGain {M : ℕ} (P : SystemParams M) (xbar : ℝ)
    (c : Fin M → ℝ) : ℝ :=
  (P.totalUserDensity - xbar) * asympSuccessProbLowerBound P xbar c

theorem asympOffloadingGain_def {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ) :
    asympOffloadingGain P xbar c =
      (P.totalUserDensity - xbar) * asympSuccessProbLowerBound P xbar c := by
  rw [asympOffloadingGain]

/-! ### 3. Subproblem `𝒫4.1`, Epigraph Reformulation, and Proposition 4 -/

/-- Denominator function `\phi_m(c) = ∑_i c_i v_i + λ_B θ_B v_m + \overline{\rho}_m c_m θ_I v_m`
(`arXiv:1908.00786v1`, line 766). -/
noncomputable def asympPhiTerm {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ)
    (m : Fin M) : ℝ :=
  P.weightedCacheDensity c +
    P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp * P.biasWeight m +
    activeRatioUpperBound P xbar m * c m * thetaI P.sirThreshold P.pathLossExp * P.biasWeight m

theorem asympPhiTerm_def {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ) (m : Fin M) :
    asympPhiTerm P xbar c m =
      P.weightedCacheDensity c +
        P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp * P.biasWeight m +
        activeRatioUpperBound P xbar m * c m * thetaI P.sirThreshold P.pathLossExp *
          P.biasWeight m := by
  rw [asympPhiTerm]

/-- Strict positivity `\phi_m(c) > 0` for every feasible `c` with `∑_m c_m = x̄ > 0`
(`arXiv:1908.00786v1`, lines 799, 822). -/
theorem asympPhiTerm_pos {M : ℕ} (P : SystemParams M) {xbar : ℝ} {c : Fin M → ℝ}
    (hx_pos : 0 < xbar) (hc : c ∈ lpFeasibleSet P xbar) (m : Fin M) :
    0 < asympPhiTerm P xbar c m := by
  obtain ⟨hcb, _, _, _, _, hy_pos⟩ := lpFeasibleSet_pos_and_le P hx_pos hc
  have hρ_nn := (asympActiveRatio_le_activeRatioUpperBound P hx_pos hc m).2.1
  have hB := mul_nonneg P.bsDensity_nonneg
    (thetaB_pos P.sirThreshold_pos P.bsPower_pos P.d2dPower_pos P.two_lt_pathLossExp).le
  have hthI := thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp
  have hv := P.biasWeight_pos m
  rw [asympPhiTerm_def]
  nlinarith [mul_nonneg hB hv.le,
    mul_nonneg (mul_nonneg hρ_nn (hcb m).1) (mul_nonneg hthI.le hv.le)]

/-- Fixed-sum sum-of-ratios objective `∑_m c_m v_m / \phi_m(c)` of Problem `𝒫4.1`
(`arXiv:1908.00786v1`, Eq. (62a), line 761). -/
noncomputable def asympSubObj {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ) : ℝ :=
  ∑ m, (c m * P.biasWeight m) / asympPhiTerm P xbar c m

theorem asympSubObj_def {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ) :
    asympSubObj P xbar c = ∑ m, (c m * P.biasWeight m) / asympPhiTerm P xbar c m := by
  rw [asympSubObj]

theorem asympSubObj_eq_asympSuccessProbLowerBound {M : ℕ} (P : SystemParams M) (xbar : ℝ)
    (c : Fin M → ℝ) :
    asympSubObj P xbar c = asympSuccessProbLowerBound P xbar c := by
  rw [asympSubObj_def, asympSuccessProbLowerBound_def]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [asympPhiTerm_def]; ring

/-- Epigraph equivalence between Problem (63) and Problem `𝒫4.1`
(`arXiv:1908.00786v1`, Eqs. (62)–(63), lines 760–779): for any `c* ∈ lpFeasibleSet P xbar`,
`(c*, β*)` is globally optimal for Problem (63) if and only if
`β*_m = c*_m v_m / \phi_m(c*)` for all `m` and `c*` is globally optimal for Problem `𝒫4.1`
(`0 < xbar` guarantees positive denominators via `asympPhiTerm_pos`). -/
theorem epigraph_P32_equiv_P41 {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    {cStar βStar : Fin M → ℝ} (_hx_pos : 0 < xbar)
    (hcStar : cStar ∈ lpFeasibleSet P xbar) :
    ((∀ m, βStar m ≤ (cStar m * P.biasWeight m) / asympPhiTerm P xbar cStar m) ∧
      (∀ c β : Fin M → ℝ, c ∈ lpFeasibleSet P xbar →
        (∀ m, β m ≤ (c m * P.biasWeight m) / asympPhiTerm P xbar c m) →
        ∑ m, β m ≤ ∑ m, βStar m)) ↔
    ((∀ m, βStar m = (cStar m * P.biasWeight m) / asympPhiTerm P xbar cStar m) ∧
      (∀ c ∈ lpFeasibleSet P xbar, asympSubObj P xbar c ≤ asympSubObj P xbar cStar)) := by
  constructor
  · rintro ⟨hβStar_le, hopt⟩
    let βExact : Fin M → ℝ :=
      fun m => (cStar m * P.biasWeight m) / asympPhiTerm P xbar cStar m
    have hexact_le := hopt cStar βExact hcStar (fun _ => le_rfl)
    have heq : ∀ m, βStar m = βExact m := fun m => by
      by_contra hne
      have hlt : βStar m < βExact m := lt_of_le_of_ne (hβStar_le m) hne
      have hsum_lt : ∑ i, βStar i < ∑ i, βExact i :=
        Finset.sum_lt_sum (fun i _ => hβStar_le i) ⟨m, Finset.mem_univ m, hlt⟩
      linarith
    refine ⟨heq, fun c hc => ?_⟩
    let βc : Fin M → ℝ := fun m => (c m * P.biasWeight m) / asympPhiTerm P xbar c m
    have h1 := hopt c βc hc (fun _ => le_rfl)
    rw [asympSubObj_def, asympSubObj_def]
    calc ∑ m, (c m * P.biasWeight m) / asympPhiTerm P xbar c m
        = ∑ m, βc m := rfl
      _ ≤ ∑ m, βStar m := h1
      _ = ∑ m, βExact m := Finset.sum_congr rfl fun m _ => heq m
  · rintro ⟨hβStar_eq, hopt41⟩
    refine ⟨fun m => (hβStar_eq m).le, fun c β hc hβ => ?_⟩
    have hsum_le : ∑ m, β m ≤ asympSubObj P xbar c := by
      rw [asympSubObj_def]
      exact Finset.sum_le_sum fun m _ => hβ m
    have hsum_star : asympSubObj P xbar cStar = ∑ m, βStar m := by
      rw [asympSubObj_def]
      exact Finset.sum_congr rfl fun m _ => (hβStar_eq m).symm
    linarith [hopt41 c hc]

/-- Existence formulation of the epigraph equivalence between Problem `𝒫4.1` and Problem (63):
`c* ∈ lpFeasibleSet P xbar` is globally optimal for Problem `𝒫4.1` if and only if there exists
`β*` such that `(c*, β*)` is globally optimal for Problem (63). -/
theorem epigraph_P41_iff_exists_P32 {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    {cStar : Fin M → ℝ} (hx_pos : 0 < xbar) (hcStar : cStar ∈ lpFeasibleSet P xbar) :
    (∀ c ∈ lpFeasibleSet P xbar, asympSubObj P xbar c ≤ asympSubObj P xbar cStar) ↔
      ∃ βStar : Fin M → ℝ,
        (∀ m, βStar m ≤ (cStar m * P.biasWeight m) / asympPhiTerm P xbar cStar m) ∧
        (∀ c β : Fin M → ℝ, c ∈ lpFeasibleSet P xbar →
          (∀ m, β m ≤ (c m * P.biasWeight m) / asympPhiTerm P xbar c m) →
          ∑ m, β m ≤ ∑ m, βStar m) := by
  constructor
  · intro hopt
    let βStar : Fin M → ℝ := fun m => (cStar m * P.biasWeight m) / asympPhiTerm P xbar cStar m
    exact ⟨βStar, (epigraph_P32_equiv_P41 P hx_pos hcStar).2 ⟨fun _ => rfl, hopt⟩⟩
  · rintro ⟨βStar, hβStar⟩
    exact ((epigraph_P32_equiv_P41 P hx_pos hcStar).1 hβStar).2

/-- Dinkelbach-type linear-program objective `\mathcal{G}(c) = ∑_m u_m (c_m v_m - β_m \phi_m(c))`
of Problem (64) (`arXiv:1908.00786v1`, Eq. (64a), line 787). -/
noncomputable def asympDinkelbachObj {M : ℕ} (P : SystemParams M) (xbar : ℝ)
    (u β c : Fin M → ℝ) : ℝ :=
  ∑ m, u m * (c m * P.biasWeight m - β m * asympPhiTerm P xbar c m)

theorem asympDinkelbachObj_def {M : ℕ} (P : SystemParams M) (xbar : ℝ) (u β c : Fin M → ℝ) :
    asympDinkelbachObj P xbar u β c =
      ∑ m, u m * (c m * P.biasWeight m - β m * asympPhiTerm P xbar c m) := by
  rw [asympDinkelbachObj]

/-- Affinity of `c ↦ \mathcal{G}(c)` on `Fin M → ℝ`, establishing that Problem (64) is a
linear program (`arXiv:1908.00786v1`, line 830). -/
theorem asympDinkelbachObj_affine {M : ℕ} (P : SystemParams M) (xbar : ℝ) (u β c₁ c₂ : Fin M → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    asympDinkelbachObj P xbar u β (a • c₁ + b • c₂) =
      a * asympDinkelbachObj P xbar u β c₁ + b * asympDinkelbachObj P xbar u β c₂ := by
  have hphi_aff : ∀ m, asympPhiTerm P xbar (a • c₁ + b • c₂) m =
      a * asympPhiTerm P xbar c₁ m + b * asympPhiTerm P xbar c₂ m := fun m => by
    rw [asympPhiTerm_def, asympPhiTerm_def, asympPhiTerm_def, P.weightedCacheDensity_def,
      P.weightedCacheDensity_def, P.weightedCacheDensity_def]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ i, P.biasWeight i * (a * c₁ i + b * c₂ i) =
        a * (∑ i, P.biasWeight i * c₁ i) + b * (∑ i, P.biasWeight i * c₂ i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    set C := P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp * P.biasWeight m
    set I := activeRatioUpperBound P xbar m * thetaI P.sirThreshold P.pathLossExp * P.biasWeight m
    have hI1 : activeRatioUpperBound P xbar m * c₁ m * thetaI P.sirThreshold P.pathLossExp *
        P.biasWeight m = I * c₁ m := by dsimp only [I]; ring
    have hI2 : activeRatioUpperBound P xbar m * c₂ m * thetaI P.sirThreshold P.pathLossExp *
        P.biasWeight m = I * c₂ m := by dsimp only [I]; ring
    have hI12 : activeRatioUpperBound P xbar m * (a * c₁ m + b * c₂ m) *
        thetaI P.sirThreshold P.pathLossExp * P.biasWeight m = I * (a * c₁ m + b * c₂ m) := by
      dsimp only [I]; ring
    rw [hI1, hI2, hI12]
    linear_combination C * hab.symm
  rw [asympDinkelbachObj_def, asympDinkelbachObj_def, asympDinkelbachObj_def, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hphi_aff m]; ring

/-- KKT optimality conditions for Problem (63) with exact partial derivatives
(`arXiv:1908.00786v1`, Eqs. (68)–(74), lines 811–820, with `\overline{\rho}_m` retained in
stationarity). -/
def IsP32KKT {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c β u μ ν : Fin M → ℝ) (ζ : ℝ) : Prop :=
  c ∈ lpFeasibleSet P xbar ∧
    (∀ m, β m * asympPhiTerm P xbar c m ≤ c m * P.biasWeight m) ∧
    (∀ m, 0 ≤ u m ∧ 0 ≤ μ m ∧ 0 ≤ ν m) ∧
    (∀ m, u m * (β m * asympPhiTerm P xbar c m - c m * P.biasWeight m) = 0) ∧
    (∀ m, μ m * c m = 0 ∧ ν m * (P.userDensity m - c m) = 0) ∧
    (∀ m, 1 - u m * asympPhiTerm P xbar c m = 0) ∧
    (∀ m, -(∑ i, β i * u i * P.biasWeight m) -
      u m * β m * activeRatioUpperBound P xbar m * P.biasWeight m *
        thetaI P.sirThreshold P.pathLossExp +
      u m * P.biasWeight m - ζ + μ m - ν m = 0)

/-- **Proposition 4** (`arXiv:1908.00786v1`, Eqs. (64)–(65), lines 782–833): if `(c*, β*)`
satisfies the KKT conditions of Problem (63), then `u*_m = 1 / \phi_m(c*) > 0`,
`c*_m v_m - β*_m \phi_m(c*) = 0`, and `c*` is a global maximizer of Problem (64) for
`u = u*` and `β = β*`. -/
theorem proposition4_dinkelbach_kkt_optimality {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    {cStar βStar uStar μ ν : Fin M → ℝ} {ζ : ℝ}
    (hx_pos : 0 < xbar) (hkkt : IsP32KKT P xbar cStar βStar uStar μ ν ζ) :
    (∀ m, 0 < uStar m) ∧
      (∀ m, uStar m = (asympPhiTerm P xbar cStar m)⁻¹ ∧
        cStar m * P.biasWeight m - βStar m * asympPhiTerm P xbar cStar m = 0) ∧
      (∀ c ∈ lpFeasibleSet P xbar,
        asympDinkelbachObj P xbar uStar βStar c ≤ asympDinkelbachObj P xbar uStar βStar cStar) := by
  rcases hkkt with ⟨hcStar, hprim, hdual, hcomp_ep, hcomp_box, hstat_β, hstat_c⟩
  have hu_eq : ∀ m, uStar m = (asympPhiTerm P xbar cStar m)⁻¹ := fun m => by
    have hphi := (asympPhiTerm_pos P hx_pos hcStar m).ne'
    have h1 := hstat_β m
    exact eq_inv_of_mul_eq_one_left (by linarith)
  have hu_pos : ∀ m, 0 < uStar m := fun m => by
    rw [hu_eq m]; exact inv_pos.2 (asympPhiTerm_pos P hx_pos hcStar m)
  have heq_ep : ∀ m, cStar m * P.biasWeight m - βStar m * asympPhiTerm P xbar cStar m = 0 :=
    fun m => by
      have h0 := (mul_eq_zero.1 (hcomp_ep m)).resolve_left (hu_pos m).ne'
      linarith
  refine ⟨hu_pos, fun m => ⟨hu_eq m, heq_ep m⟩, fun c hc => ?_⟩
  obtain ⟨hc_feas, hc_sum⟩ := (lpFeasibleSet_iff P xbar c).1 hc
  obtain ⟨_, hcStar_sum⟩ := (lpFeasibleSet_iff P xbar cStar).1 hcStar
  have hcb := (P.isFeasibleCache_iff c).1 hc_feas
  have hdiff :
      asympDinkelbachObj P xbar uStar βStar c - asympDinkelbachObj P xbar uStar βStar cStar =
      ∑ m, (-(∑ i, βStar i * uStar i * P.biasWeight m) -
        uStar m * βStar m * activeRatioUpperBound P xbar m * P.biasWeight m *
          thetaI P.sirThreshold P.pathLossExp + uStar m * P.biasWeight m) *
        (c m - cStar m) := by
    rw [asympDinkelbachObj_def, asympDinkelbachObj_def, ← Finset.sum_sub_distrib]
    have hswap : ∑ m, ∑ i, βStar i * uStar i * P.biasWeight m * (c m - cStar m) =
        ∑ m, uStar m * βStar m * (∑ i, P.biasWeight i * (c i - cStar i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hexp : ∑ m, (uStar m * (c m * P.biasWeight m - βStar m * asympPhiTerm P xbar c m) -
        uStar m * (cStar m * P.biasWeight m - βStar m * asympPhiTerm P xbar cStar m)) =
        ∑ m, (-uStar m * βStar m * activeRatioUpperBound P xbar m * P.biasWeight m *
            thetaI P.sirThreshold P.pathLossExp + uStar m * P.biasWeight m) * (c m - cStar m) -
          ∑ m, uStar m * βStar m * (∑ i, P.biasWeight i * (c i - cStar i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hphi_sub : asympPhiTerm P xbar c m - asympPhiTerm P xbar cStar m =
          (∑ i, P.biasWeight i * (c i - cStar i)) +
            activeRatioUpperBound P xbar m * thetaI P.sirThreshold P.pathLossExp *
              P.biasWeight m * (c m - cStar m) := by
        rw [asympPhiTerm_def, asympPhiTerm_def, P.weightedCacheDensity_def,
          P.weightedCacheDensity_def]
        have hsum : ∑ i, P.biasWeight i * c i - ∑ i, P.biasWeight i * cStar i =
            ∑ i, P.biasWeight i * (c i - cStar i) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        linear_combination hsum
      linear_combination -uStar m * βStar m * hphi_sub
    have hsum_m : ∀ m : Fin M,
        ∑ i, βStar i * uStar i * P.biasWeight m * (c m - cStar m) =
          (∑ i, βStar i * uStar i * P.biasWeight m) * (c m - cStar m) := fun m => by
      rw [← Finset.sum_mul]
    rw [hexp, ← hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hsum_m m]; ring
  have hgrad : ∀ m, -(∑ i, βStar i * uStar i * P.biasWeight m) -
      uStar m * βStar m * activeRatioUpperBound P xbar m * P.biasWeight m *
        thetaI P.sirThreshold P.pathLossExp + uStar m * P.biasWeight m =
      ζ - μ m + ν m := fun m => by linarith [hstat_c m]
  rw [← sub_nonpos, hdiff]
  have hrew : ∑ m, (ζ - μ m + ν m) * (c m - cStar m) =
      ζ * (∑ m, c m - ∑ m, cStar m) + ∑ m, (-μ m * (c m - cStar m) + ν m * (c m - cStar m)) := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.sum_congr rfl fun m _ => by rw [hgrad m], hrew, hc_sum, hcStar_sum, sub_self,
    mul_zero, zero_add]
  exact Finset.sum_nonpos fun m _ => by
    nlinarith [(hdual m).2.1, (hdual m).2.2, (hcomp_box m).1, (hcomp_box m).2,
      (hcb m).1, (hcb m).2]

/-! ### 4. Algorithm 2: Modified Newton Damping, Monotonicity, and KKT Limit -/

/-- Dual residual `\chi_m(u_m, c) = -1 + u_m \phi_m(c)` (`arXiv:1908.00786v1`, Eq. (83),
line 880). -/
noncomputable def alg2ChiResidual {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ)
    (m : Fin M) (um : ℝ) : ℝ :=
  -1 + um * asympPhiTerm P xbar c m

theorem alg2ChiResidual_def {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ)
    (m : Fin M) (um : ℝ) :
    alg2ChiResidual P xbar c m um = -1 + um * asympPhiTerm P xbar c m := by
  rw [alg2ChiResidual]

/-- Ratio residual `\kappa_m(\beta_m, c) = \beta_m \phi_m(c) - c_m v_m`
(`arXiv:1908.00786v1`, Eq. (83), line 880). -/
noncomputable def alg2KappaResidual {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ)
    (m : Fin M) (βm : ℝ) : ℝ :=
  βm * asympPhiTerm P xbar c m - c m * P.biasWeight m

theorem alg2KappaResidual_def {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ)
    (m : Fin M) (βm : ℝ) :
    alg2KappaResidual P xbar c m βm = βm * asympPhiTerm P xbar c m - c m * P.biasWeight m := by
  rw [alg2KappaResidual]

/-- Initial multiplier `u_m^{(0)} = 1 / \phi_m(c^{(0)})`
(`arXiv:1908.00786v1`, Algorithm 2, Eq. (76), line 842). -/
noncomputable def alg2InitU {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c0 : Fin M → ℝ)
    (m : Fin M) : ℝ :=
  (asympPhiTerm P xbar c0 m)⁻¹

/-- Initial ratio multiplier `\beta_m^{(0)} = c_m^{(0)} v_m / \phi_m(c^{(0)})`
(`arXiv:1908.00786v1`, Algorithm 2, Eq. (77), line 843). -/
noncomputable def alg2InitBeta {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c0 : Fin M → ℝ)
    (m : Fin M) : ℝ :=
  (c0 m * P.biasWeight m) / asympPhiTerm P xbar c0 m

theorem alg2Init_residuals_zero {M : ℕ} (P : SystemParams M) {xbar : ℝ} {c0 : Fin M → ℝ}
    (hx_pos : 0 < xbar) (hc0 : c0 ∈ lpFeasibleSet P xbar) (m : Fin M) :
    alg2ChiResidual P xbar c0 m (alg2InitU P xbar c0 m) = 0 ∧
      alg2KappaResidual P xbar c0 m (alg2InitBeta P xbar c0 m) = 0 := by
  have hphi := (asympPhiTerm_pos P hx_pos hc0 m).ne'
  rw [alg2ChiResidual_def, alg2KappaResidual_def, alg2InitU, alg2InitBeta,
    inv_mul_cancel₀ hphi, div_mul_cancel₀ _ hphi]
  exact ⟨by ring, sub_self _⟩

/-- Damped Newton step `u_m - s \chi_m(u_m) / \phi_m(c)` (`arXiv:1908.00786v1`, Eq. (78)). -/
noncomputable def alg2DampedUpdateU {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ)
    (m : Fin M) (um s : ℝ) : ℝ :=
  um - s * (alg2ChiResidual P xbar c m um / asympPhiTerm P xbar c m)

/-- Damped Newton step `\beta_m - s \kappa_m(\beta_m) / \phi_m(c)` (`arXiv:1908.00786v1`,
Eq. (79)). -/
noncomputable def alg2DampedUpdateBeta {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ)
    (m : Fin M) (βm s : ℝ) : ℝ :=
  βm - s * (alg2KappaResidual P xbar c m βm / asympPhiTerm P xbar c m)

/-- Exact affine damping contraction `\chi_m(u_m - s \chi_m / \phi_m) = (1 - s) \chi_m(u_m)` and
`\kappa_m(\beta_m - s \kappa_m / \phi_m) = (1 - s) \kappa_m(\beta_m)`. -/
theorem alg2Residuals_dampedUpdate_eq {M : ℕ} (P : SystemParams M) {xbar : ℝ} {c : Fin M → ℝ}
    (hx_pos : 0 < xbar) (hc : c ∈ lpFeasibleSet P xbar) (m : Fin M) (um βm s : ℝ) :
    alg2ChiResidual P xbar c m (alg2DampedUpdateU P xbar c m um s) =
        (1 - s) * alg2ChiResidual P xbar c m um ∧
      alg2KappaResidual P xbar c m (alg2DampedUpdateBeta P xbar c m βm s) =
        (1 - s) * alg2KappaResidual P xbar c m βm := by
  have hphi := (asympPhiTerm_pos P hx_pos hc m).ne'
  rw [alg2ChiResidual_def, alg2ChiResidual_def, alg2DampedUpdateU, alg2ChiResidual_def,
    alg2KappaResidual_def, alg2KappaResidual_def, alg2DampedUpdateBeta, alg2KappaResidual_def]
  refine ⟨?_, ?_⟩ <;> [field_simp [hphi]; field_simp [hphi]] <;> ring

/-- Armijo-type line-search acceptance predicate in Step 6 of Algorithm 2 (Eq. (80), line 859). -/
noncomputable def alg2ArmijoHolds {M : ℕ} (P : SystemParams M) (xbar : ℝ) (cNext u β : Fin M → ℝ)
    (ζ ε : ℝ) (i : ℕ) : Prop :=
  ∑ m, |alg2ChiResidual P xbar cNext m (alg2DampedUpdateU P xbar cNext m (u m) (ζ ^ i))| ^ 2 +
      ∑ m, |alg2KappaResidual P xbar cNext m
        (alg2DampedUpdateBeta P xbar cNext m (β m) (ζ ^ i))| ^ 2 ≤
    (1 - ε * ζ ^ i) ^ 2 *
      (∑ m, |alg2ChiResidual P xbar cNext m (u m)| ^ 2 +
        ∑ m, |alg2KappaResidual P xbar cNext m (β m)| ^ 2)

/-- For every `\zeta \in (0, 1)` and `\epsilon \in (0, 1)`, the Armijo condition in Step 6 of
Algorithm 2 holds for every `i \ge 1`, and `i = 1` is the smallest positive integer satisfying
it. -/
theorem alg2Armijo_holds_one {M : ℕ} (P : SystemParams M) {xbar : ℝ} {cNext : Fin M → ℝ}
    (u β : Fin M → ℝ) {ζ ε : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (_hε0 : 0 < ε) (hε1 : ε < 1)
    (hx_pos : 0 < xbar) (hcNext : cNext ∈ lpFeasibleSet P xbar) :
    (∀ i : ℕ, 1 ≤ i → alg2ArmijoHolds P xbar cNext u β ζ ε i) ∧
      alg2ArmijoHolds P xbar cNext u β ζ ε 1 ∧
      (∀ i : ℕ, 1 ≤ i → alg2ArmijoHolds P xbar cNext u β ζ ε i → 1 ≤ i) := by
  have hholds : ∀ i : ℕ, 1 ≤ i → alg2ArmijoHolds P xbar cNext u β ζ ε i := fun i hi => by
    rw [alg2ArmijoHolds]
    have hpow_pos : 0 < ζ ^ i := pow_pos hζ0 i
    have hpow_le : ζ ^ i ≤ 1 := pow_le_one₀ hζ0.le hζ1.le
    have h1 : 0 ≤ 1 - ζ ^ i := sub_nonneg.2 hpow_le
    have h2 : 1 - ζ ^ i ≤ 1 - ε * ζ ^ i := by nlinarith
    have hsq : (1 - ζ ^ i) ^ 2 ≤ (1 - ε * ζ ^ i) ^ 2 := by nlinarith
    have hrew1 : ∑ m, |alg2ChiResidual P xbar cNext m
          (alg2DampedUpdateU P xbar cNext m (u m) (ζ ^ i))| ^ 2 =
        (1 - ζ ^ i) ^ 2 * ∑ m, |alg2ChiResidual P xbar cNext m (u m)| ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [(alg2Residuals_dampedUpdate_eq P hx_pos hcNext m (u m) (β m) (ζ ^ i)).1,
        abs_mul, abs_of_nonneg h1, mul_pow]
    have hrew2 : ∑ m, |alg2KappaResidual P xbar cNext m
          (alg2DampedUpdateBeta P xbar cNext m (β m) (ζ ^ i))| ^ 2 =
        (1 - ζ ^ i) ^ 2 * ∑ m, |alg2KappaResidual P xbar cNext m (β m)| ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [(alg2Residuals_dampedUpdate_eq P hx_pos hcNext m (u m) (β m) (ζ ^ i)).2,
        abs_mul, abs_of_nonneg h1, mul_pow]
    rw [hrew1, hrew2, ← mul_add]
    exact mul_le_mul_of_nonneg_right hsq (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact ⟨hholds, hholds 1 le_rfl, fun _ hi _ => hi⟩

/-- Nonnegativity of the Dinkelbach surrogate objective
`\mathcal{G}(c^{(t+1)} | u^{(t)}, β^{(t)}) ≥ 0` whenever
`\beta_m^{(t)} = c_m^{(t)} v_m / \phi_m(c^{(t)})` and `c^{(t+1)}` maximizes
`\mathcal{G}(\cdot | u^{(t)}, β^{(t)})` over `lpFeasibleSet P xbar`. -/
theorem alg2Step_dinkelbach_nonneg {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    {c cNext u β : Fin M → ℝ} (hx_pos : 0 < xbar)
    (hc : c ∈ lpFeasibleSet P xbar)
    (hβ_eq : ∀ m, β m = (c m * P.biasWeight m) / asympPhiTerm P xbar c m)
    (hmax : asympDinkelbachObj P xbar u β c ≤ asympDinkelbachObj P xbar u β cNext) :
    0 ≤ asympDinkelbachObj P xbar u β cNext := by
  have hc_zero : asympDinkelbachObj P xbar u β c = 0 := by
    rw [asympDinkelbachObj_def]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hphi := (asympPhiTerm_pos P hx_pos hc m).ne'
    rw [hβ_eq m, div_mul_cancel₀ _ hphi, sub_self, mul_zero]
  linarith

private lemma asympDinkelbachObj_sub_eq {M : ℕ} (P : SystemParams M) (xbar : ℝ)
    (u β c₁ c₂ : Fin M → ℝ) :
    asympDinkelbachObj P xbar u β c₁ - asympDinkelbachObj P xbar u β c₂ =
      ∑ m, (-(∑ i, β i * u i * P.biasWeight m) -
        u m * β m * activeRatioUpperBound P xbar m * P.biasWeight m *
          thetaI P.sirThreshold P.pathLossExp + u m * P.biasWeight m) *
        (c₁ m - c₂ m) := by
  rw [asympDinkelbachObj_def, asympDinkelbachObj_def, ← Finset.sum_sub_distrib]
  have hswap : ∑ m, ∑ i, β i * u i * P.biasWeight m * (c₁ m - c₂ m) =
      ∑ m, u m * β m * (∑ i, P.biasWeight i * (c₁ i - c₂ i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hexp : ∑ m, (u m * (c₁ m * P.biasWeight m - β m * asympPhiTerm P xbar c₁ m) -
      u m * (c₂ m * P.biasWeight m - β m * asympPhiTerm P xbar c₂ m)) =
      ∑ m, (-u m * β m * activeRatioUpperBound P xbar m * P.biasWeight m *
          thetaI P.sirThreshold P.pathLossExp + u m * P.biasWeight m) * (c₁ m - c₂ m) -
        ∑ m, u m * β m * (∑ i, P.biasWeight i * (c₁ i - c₂ i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hphi_sub : asympPhiTerm P xbar c₁ m - asympPhiTerm P xbar c₂ m =
        (∑ i, P.biasWeight i * (c₁ i - c₂ i)) +
          activeRatioUpperBound P xbar m * thetaI P.sirThreshold P.pathLossExp *
            P.biasWeight m * (c₁ m - c₂ m) := by
      rw [asympPhiTerm_def, asympPhiTerm_def, P.weightedCacheDensity_def,
        P.weightedCacheDensity_def]
      have hsum : ∑ i, P.biasWeight i * c₁ i - ∑ i, P.biasWeight i * c₂ i =
          ∑ i, P.biasWeight i * (c₁ i - c₂ i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linear_combination hsum
    linear_combination -u m * β m * hphi_sub
  have hsum_m : ∀ m : Fin M,
      ∑ i, β i * u i * P.biasWeight m * (c₁ m - c₂ m) =
        (∑ i, β i * u i * P.biasWeight m) * (c₁ m - c₂ m) := fun m => by
    rw [← Finset.sum_mul]
  rw [hexp, ← hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hsum_m m]; ring

private lemma lpFeasibleSet_isMaxOn_kkt {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    {c β u : Fin M → ℝ} (hc : c ∈ lpFeasibleSet P xbar)
    (hmax : IsMaxOn (asympDinkelbachObj P xbar u β) (lpFeasibleSet P xbar) c) :
    ∃ μ ν : Fin M → ℝ, ∃ ζ : ℝ,
      (∀ m, 0 ≤ μ m ∧ 0 ≤ ν m) ∧
      (∀ m, μ m * c m = 0 ∧ ν m * (P.userDensity m - c m) = 0) ∧
      (∀ m, -(∑ i, β i * u i * P.biasWeight m) -
        u m * β m * activeRatioUpperBound P xbar m * P.biasWeight m *
          thetaI P.sirThreshold P.pathLossExp +
        u m * P.biasWeight m - ζ + μ m - ν m = 0) := by
  let g : Fin M → ℝ := fun m =>
    -(∑ i, β i * u i * P.biasWeight m) -
      u m * β m * activeRatioUpperBound P xbar m * P.biasWeight m *
        thetaI P.sirThreshold P.pathLossExp +
      u m * P.biasWeight m
  obtain ⟨hc_feas, hc_sum⟩ := (lpFeasibleSet_iff P xbar c).1 hc
  have hcb := (P.isFeasibleCache_iff c).1 hc_feas
  have hpair : ∀ i j : Fin M, c i < P.userDensity i → 0 < c j → g i ≤ g j := by
    intro i j hi hj
    rcases eq_or_ne i j with rfl | hij
    · exact le_rfl
    · let ε := min (P.userDensity i - c i) (c j) / 2
      have hε_pos : 0 < ε := half_pos (lt_min (sub_pos.2 hi) hj)
      have hε_i : ε ≤ P.userDensity i - c i := by
        dsimp only [ε]
        linarith [min_le_left (P.userDensity i - c i) (c j)]
      have hε_j : ε ≤ c j := by
        dsimp only [ε]
        linarith [min_le_right (P.userDensity i - c i) (c j)]
      let c' : Fin M → ℝ := fun k =>
        c k + (if k = i then ε else 0) - (if k = j then ε else 0)
      have hc'_feas : P.IsFeasibleCache c' := (P.isFeasibleCache_iff c').2 fun k => by
        dsimp only [c']
        by_cases hki : k = i <;> by_cases hkj : k = j
        · subst hki; exact absurd hkj hij
        · subst hki; simp only [ite_true, hkj, ite_false, sub_zero]
          exact ⟨by linarith [(hcb k).1], by linarith⟩
        · subst hkj; simp only [hki, ite_false, add_zero, ite_true]
          exact ⟨by linarith, by linarith [(hcb k).2]⟩
        · simp only [hki, ite_false, add_zero, hkj, sub_zero]
          exact hcb k
      have hc'_sum : ∑ k, c' k = xbar := by
        dsimp only [c']
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        linarith
      have hc'_mem : c' ∈ lpFeasibleSet P xbar :=
        (lpFeasibleSet_iff P xbar c').2 ⟨hc'_feas, hc'_sum⟩
      have hle : asympDinkelbachObj P xbar u β c' - asympDinkelbachObj P xbar u β c ≤ 0 :=
        sub_nonpos.2 (hmax hc'_mem)
      rw [asympDinkelbachObj_sub_eq] at hle
      have hsum : ∑ m, g m * (c' m - c m) = ε * (g i - g j) := by
        have hterm : ∀ m, g m * (c' m - c m) =
            (if m = i then g i * ε else 0) - (if m = j then g j * ε else 0) := fun m => by
          dsimp only [c']
          by_cases hmi : m = i <;> by_cases hmj : m = j
          · exact absurd (hmi.symm.trans hmj) hij
          · subst hmi; simp only [ite_true, hij, ite_false]; ring
          · subst hmj; simp only [hij.symm, ite_false, ite_true]; ring
          · simp only [hmi, hmj, ite_false]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have hle' : ε * (g i - g j) ≤ 0 := by
        rw [← hsum]
        exact hle
      have hsub : g i - g j ≤ 0 := nonpos_of_mul_nonpos_right hle' hε_pos
      linarith
  let U_fin : Finset (Fin M) := Finset.univ.filter fun i : Fin M => c i < P.userDensity i
  let ζ : ℝ :=
    if hU : U_fin.Nonempty then U_fin.sup' hU g
    else if hM : (Finset.univ : Finset (Fin M)).Nonempty then Finset.univ.inf' hM g
    else 0
  let μ : Fin M → ℝ := fun m => max (ζ - g m) 0
  let ν : Fin M → ℝ := fun m => max (g m - ζ) 0
  refine ⟨μ, ν, ζ, fun m => ⟨le_max_right _ _, le_max_right _ _⟩, fun m => ⟨?_, ?_⟩, fun m => ?_⟩
  · rcases eq_or_lt_of_le (hcb m).1 with hm0 | hm_pos
    · rw [← hm0, mul_zero]
    · have hζ_le : ζ ≤ g m := by
        dsimp only [ζ]
        by_cases hU : U_fin.Nonempty
        · rw [dite_eq_left hU]
          exact Finset.sup'_le hU _ fun i hi => hpair i m (Finset.mem_filter.1 hi).2 hm_pos
        · rw [dite_eq_right hU]
          by_cases hM : (Finset.univ : Finset (Fin M)).Nonempty
          · rw [dite_eq_left hM]
            exact Finset.inf'_le g (Finset.mem_univ m)
          · exact absurd ⟨m, Finset.mem_univ m⟩ hM
      rw [show μ m = 0 from max_eq_right (sub_nonpos.2 hζ_le), zero_mul]
  · rcases eq_or_lt_of_le (hcb m).2 with hm_eq | hm_lt
    · rw [hm_eq, sub_self, mul_zero]
    · have hm_mem : m ∈ U_fin := Finset.mem_filter.2 ⟨Finset.mem_univ m, hm_lt⟩
      have hU : U_fin.Nonempty := ⟨m, hm_mem⟩
      have hg_le : g m ≤ ζ := by
        dsimp only [ζ]
        rw [dite_eq_left hU]
        exact Finset.le_sup' g hm_mem
      rw [show ν m = 0 from max_eq_right (sub_nonpos.2 hg_le), zero_mul]
  · dsimp only [μ, ν]
    rcases le_total (g m) ζ with h | h
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
      dsimp only [g]; ring
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      dsimp only [g]; ring

/-- KKT optimality at any stopping point of Algorithm 2 (Eqs. (81)–(82), lines 862–877): if
`c ∈ lpFeasibleSet P xbar` maximizes the LP surrogate `\mathcal{G}(\cdot | u, β)` over
`lpFeasibleSet P xbar` and the Algorithm 2 termination residuals vanish (`\chi_m = 0` and
`\kappa_m = 0`), then there exist box and sum multipliers `(μ, ν, ζ)` such that `(c, β, u, μ, ν, ζ)`
satisfies the full KKT system `IsP32KKT` of Problem (63). -/
theorem alg2StoppingPoint_isKKT {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    {c β u : Fin M → ℝ} (hx_pos : 0 < xbar)
    (hc : c ∈ lpFeasibleSet P xbar)
    (hstop_u : ∀ m, alg2ChiResidual P xbar c m (u m) = 0)
    (hstop_β : ∀ m, alg2KappaResidual P xbar c m (β m) = 0)
    (hmax : IsMaxOn (asympDinkelbachObj P xbar u β) (lpFeasibleSet P xbar) c) :
    ∃ μ ν ζ, IsP32KKT P xbar c β u μ ν ζ := by
  have hstat_β : ∀ m, 1 - u m * asympPhiTerm P xbar c m = 0 := fun m => by
    have h := hstop_u m; rw [alg2ChiResidual_def] at h; linarith
  have heq_ep : ∀ m, β m * asympPhiTerm P xbar c m - c m * P.biasWeight m = 0 := fun m => by
    have h := hstop_β m; rw [alg2KappaResidual_def] at h; exact h
  have hu_pos : ∀ m, 0 ≤ u m := fun m => by
    have hphi := asympPhiTerm_pos P hx_pos hc m
    have hu_eq : u m = (asympPhiTerm P xbar c m)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by linarith [hstat_β m])
    rw [hu_eq]; exact (inv_pos.2 hphi).le
  obtain ⟨μ, ν, ζ, hdual_box, hcomp_box, hlp_stat⟩ := lpFeasibleSet_isMaxOn_kkt P hc hmax
  exact ⟨μ, ν, ζ, hc, fun m => by linarith [heq_ep m],
    fun m => ⟨hu_pos m, (hdual_box m).1, (hdual_box m).2⟩,
    fun m => by rw [heq_ep m, mul_zero], hcomp_box, hstat_β, hlp_stat⟩

/-- Existence of a global maximizer `c* ∈ lpFeasibleSet P xbar` of `asympSubObj P xbar` and
associated Algorithm 2 / KKT multipliers `(β*, u*, μ*, ν*, ζ*)` satisfying `IsMaxOn`, vanishing
Algorithm 2 residuals, and `IsP32KKT` whenever `0 < xbar ≤ P.totalUserDensity`. -/
theorem exists_p32KKT {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    (hx_pos : 0 < xbar) (hx_le : xbar ≤ P.totalUserDensity) :
    ∃ c β u μ ν ζ,
      IsMaxOn (asympDinkelbachObj P xbar u β) (lpFeasibleSet P xbar) c ∧
      (∀ m, alg2ChiResidual P xbar c m (u m) = 0) ∧
      (∀ m, alg2KappaResidual P xbar c m (β m) = 0) ∧
      IsP32KKT P xbar c β u μ ν ζ := by
  have hcomp : IsCompact (lpFeasibleSet P xbar) := by
    have hbox : IsCompact (Set.pi Set.univ fun m : Fin M => Icc (0 : ℝ) (P.userDensity m)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have heq : lpFeasibleSet P xbar =
        (Set.pi Set.univ fun m : Fin M => Icc (0 : ℝ) (P.userDensity m)) ∩
          {c : Fin M → ℝ | ∑ m, c m = xbar} := by
      ext c
      simp only [mem_inter_iff, lpFeasibleSet_iff, P.isFeasibleCache_iff, Set.mem_pi,
        Set.mem_univ, forall_true_left, mem_Icc, Set.mem_ofPred_eq]
    rw [heq]
    refine hbox.inter_right (isClosed_eq ?_ continuous_const)
    exact continuous_finsetSum Finset.univ fun m _ => continuous_apply m
  have htot_pos : 0 < P.totalUserDensity := hx_pos.trans_le hx_le
  have hne : (lpFeasibleSet P xbar).Nonempty := by
    let c0 : Fin M → ℝ := fun m => (xbar / P.totalUserDensity) * P.userDensity m
    refine ⟨c0, (lpFeasibleSet_iff P xbar c0).2 ⟨(P.isFeasibleCache_iff c0).2 fun m =>
      ⟨mul_nonneg (div_nonneg hx_pos.le htot_pos.le) (P.userDensity_pos m).le,
        mul_le_of_le_one_left (P.userDensity_pos m).le ((div_le_one htot_pos).2 hx_le)⟩, ?_⟩⟩
    simp only [c0, ← Finset.mul_sum, ← P.totalUserDensity_def, div_mul_cancel₀ _ htot_pos.ne']
  have hcont_phi : ∀ m, Continuous (fun c : Fin M → ℝ => asympPhiTerm P xbar c m) := fun m => by
    have heq : (fun c : Fin M → ℝ => asympPhiTerm P xbar c m) = fun c =>
        (∑ i, P.biasWeight i * c i) +
          P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp *
            P.biasWeight m +
          activeRatioUpperBound P xbar m * thetaI P.sirThreshold P.pathLossExp *
            P.biasWeight m * c m := by
      ext c; rw [asympPhiTerm_def, P.weightedCacheDensity_def]; ring
    rw [heq]
    exact ((continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul (continuous_apply i)).add continuous_const).add
      (continuous_const.mul (continuous_apply m))
  have hcont : ContinuousOn (asympSubObj P xbar) (lpFeasibleSet P xbar) := by
    have heq : asympSubObj P xbar = fun c =>
        ∑ m, (c m * P.biasWeight m) / asympPhiTerm P xbar c m := funext (asympSubObj_def P xbar)
    rw [heq]
    refine continuousOn_finsetSum Finset.univ fun m _ => ?_
    exact ((continuous_apply m).mul continuous_const).continuousOn.div
      (hcont_phi m).continuousOn fun c hc => (asympPhiTerm_pos P hx_pos hc m).ne'
  obtain ⟨cStar, hcStar, hcStar_max⟩ := hcomp.exists_isMaxOn hne hcont
  let uStar := alg2InitU P xbar cStar
  let βStar := alg2InitBeta P xbar cStar
  have hstop_u : ∀ m, alg2ChiResidual P xbar cStar m (uStar m) = 0 := fun m =>
    (alg2Init_residuals_zero P hx_pos hcStar m).1
  have hstop_β : ∀ m, alg2KappaResidual P xbar cStar m (βStar m) = 0 := fun m =>
    (alg2Init_residuals_zero P hx_pos hcStar m).2
  have hmax_lp : IsMaxOn (asympDinkelbachObj P xbar uStar βStar) (lpFeasibleSet P xbar) cStar := by
    intro c' hc'
    let γ : ℝ → Fin M → ℝ := fun t m => cStar m + t * (c' m - cStar m)
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ lpFeasibleSet P xbar := fun t ht => by
      obtain ⟨hcStar_feas, hcStar_sum⟩ := (lpFeasibleSet_iff P xbar cStar).1 hcStar
      obtain ⟨hc'_feas, hc'_sum⟩ := (lpFeasibleSet_iff P xbar c').1 hc'
      have hcbStar := (P.isFeasibleCache_iff cStar).1 hcStar_feas
      have hcb' := (P.isFeasibleCache_iff c').1 hc'_feas
      refine (lpFeasibleSet_iff P xbar (γ t)).2 ⟨(P.isFeasibleCache_iff (γ t)).2 fun m => ?_, ?_⟩
      · have hrew : γ t m = (1 - t) * cStar m + t * c' m := by dsimp only [γ]; ring
        rw [hrew]
        refine ⟨add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (hcbStar m).1)
            (mul_nonneg ht.1 (hcb' m).1), ?_⟩
        have h1 : (1 - t) * cStar m ≤ (1 - t) * P.userDensity m :=
          mul_le_mul_of_nonneg_left (hcbStar m).2 (sub_nonneg.2 ht.2)
        have h2 : t * c' m ≤ t * P.userDensity m :=
          mul_le_mul_of_nonneg_left (hcb' m).2 ht.1
        linarith
      · have hsum : ∑ m, γ t m = (∑ m, cStar m) + t * (∑ m, c' m - ∑ m, cStar m) := by
          simp only [γ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        rw [hsum, hcStar_sum, hc'_sum, sub_self, mul_zero, add_zero]
    have hphi_lin : ∀ t m, asympPhiTerm P xbar (γ t) m =
        asympPhiTerm P xbar cStar m +
          t * (asympPhiTerm P xbar c' m - asympPhiTerm P xbar cStar m) := fun t m => by
      rw [asympPhiTerm_def, asympPhiTerm_def, asympPhiTerm_def, P.weightedCacheDensity_def,
        P.weightedCacheDensity_def, P.weightedCacheDensity_def]
      have hterm : ∀ i, P.biasWeight i * γ t i =
          P.biasWeight i * cStar i + t * (P.biasWeight i * c' i - P.biasWeight i * cStar i) :=
        fun i => by dsimp only [γ]; ring
      have hsum : ∑ i, P.biasWeight i * γ t i =
          (∑ i, P.biasWeight i * cStar i) +
            t * (∑ i, P.biasWeight i * c' i - ∑ i, P.biasWeight i * cStar i) := by
        simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hsum]
      dsimp only [γ]
      ring
    have hterm_deriv : ∀ m : Fin M,
        HasDerivAt (fun t : ℝ => (γ t m * P.biasWeight m) / asympPhiTerm P xbar (γ t) m)
          (uStar m * (c' m * P.biasWeight m - βStar m * asympPhiTerm P xbar c' m) -
            uStar m * (cStar m * P.biasWeight m - βStar m * asympPhiTerm P xbar cStar m)) 0 :=
      fun m => by
        let a := cStar m * P.biasWeight m
        let b := (c' m - cStar m) * P.biasWeight m
        let d := asympPhiTerm P xbar cStar m
        let e := asympPhiTerm P xbar c' m - asympPhiTerm P xbar cStar m
        have hd_pos : 0 < d := asympPhiTerm_pos P hx_pos hcStar m
        have ha_deriv : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
        have hd_deriv : HasDerivAt (fun t : ℝ => d + t * e) e 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e).const_add d
        have hdiv := ha_deriv.fun_div hd_deriv (by simpa using hd_pos.ne')
        have hfun : (fun t : ℝ => (a + t * b) / (d + t * e)) =
            fun t : ℝ => (γ t m * P.biasWeight m) / asympPhiTerm P xbar (γ t) m := by
          ext t
          rw [hphi_lin t m]
          dsimp only [a, b, d, e, γ]
          ring_nf
        have hphi_ne : asympPhiTerm P xbar cStar m ≠ 0 := hd_pos.ne'
        have hval : (b * (d + 0 * e) - (a + 0 * b) * e) / (d + 0 * e) ^ 2 =
            uStar m * (c' m * P.biasWeight m - βStar m * asympPhiTerm P xbar c' m) -
              uStar m * (cStar m * P.biasWeight m - βStar m * asympPhiTerm P xbar cStar m) := by
          dsimp only [uStar, βStar, alg2InitU, alg2InitBeta, a, b, d, e]
          field_simp [hphi_ne]
          ring
        rw [hfun, hval] at hdiv
        exact hdiv
    have hderiv : HasDerivAt (fun t : ℝ => asympSubObj P xbar (γ t))
        (asympDinkelbachObj P xbar uStar βStar c' -
          asympDinkelbachObj P xbar uStar βStar cStar) 0 := by
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ => hterm_deriv m
      rw [← funext (fun t => asympSubObj_def P xbar (γ t)), Finset.sum_sub_distrib,
        ← asympDinkelbachObj_def, ← asympDinkelbachObj_def] at hsum
      exact hsum
    have htend := hderiv.tendsto_slope_zero_right
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ • (asympSubObj P xbar (γ (0 + t)) - asympSubObj P xbar (γ 0)) ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      have ht_mem : γ (0 + t) ∈ lpFeasibleSet P xbar :=
        hseg (0 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hγ0 : γ 0 = cStar := by ext m; simp [γ]
      have hle : asympSubObj P xbar (γ (0 + t)) - asympSubObj P xbar (γ 0) ≤ 0 := by
        rw [hγ0]; exact sub_nonpos.2 (hcStar_max ht_mem)
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.1.le) hle
    have hdiff_le : asympDinkelbachObj P xbar uStar βStar c' -
        asympDinkelbachObj P xbar uStar βStar cStar ≤ 0 :=
      le_of_tendsto htend hev
    exact sub_nonpos.1 hdiff_le
  obtain ⟨μStar, νStar, ζStar, hkkt⟩ :=
    alg2StoppingPoint_isKKT P hx_pos hcStar hstop_u hstop_β hmax_lp
  exact ⟨cStar, βStar, uStar, μStar, νStar, ζStar, hmax_lp, hstop_u, hstop_β, hkkt⟩

/-! ### 5. Counterexample to Omitted `\overline{\rho}_m` in Eq. (68) -/

private noncomputable def errataFig5Params : SystemParams 2 where
  userDensity := ![0.02, 0.02]
  trustBias := ![0.1, 0.9]
  d2dPower := 0.0316
  bsPower := 0.1
  bsDensity := 0.0001
  pathLossExp := 3
  maxDist := 15
  sirThreshold := 2
  userDensity_pos := by intro m; fin_cases m <;> norm_num
  trustBias_pos := by intro m; fin_cases m <;> norm_num
  sum_trustBias_eq_one := by simp [Fin.sum_univ_two]; norm_num
  d2dPower_pos := by norm_num
  bsPower_pos := by norm_num
  bsDensity_nonneg := by norm_num
  two_lt_pathLossExp := by norm_num
  maxDist_pos := by norm_num
  sirThreshold_pos := by norm_num

private noncomputable def errataFig5Cache : Fin 2 → ℝ := ![0.01, 0.01]

private lemma errataFig5Cache_mem : errataFig5Cache ∈ lpFeasibleSet errataFig5Params 0.02 :=
  (lpFeasibleSet_iff errataFig5Params 0.02 errataFig5Cache).2
    ⟨(errataFig5Params.isFeasibleCache_iff errataFig5Cache).2 fun m => by
        fin_cases m <;> constructor <;> norm_num [errataFig5Params, errataFig5Cache],
      by simp [Fin.sum_univ_two, errataFig5Cache]; norm_num⟩

/-- Compiling counterexample on `M = 2` (`λ = (0.02, 0.02)`, `B = (0.1, 0.9)`, `x̄ = 0.02`) showing
that omitting `\overline{\rho}_m` in intermediate display Eq. (68) (`arXiv:1908.00786v1`, line 813)
disagrees with the true partial derivative of the Lagrangian. -/
theorem errata_KT1_missing_activeRatio_counterexample :
    ∃ (P : SystemParams 2) (c : Fin 2 → ℝ) (xbar ζ : ℝ),
      c ∈ lpFeasibleSet P xbar ∧ 0 < xbar ∧
      (let u : Fin 2 → ℝ := fun m => (asympPhiTerm P xbar c m)⁻¹;
       let β : Fin 2 → ℝ := fun m => (c m * P.biasWeight m) / asympPhiTerm P xbar c m;
       -(∑ i, β i * u i * P.biasWeight 0) -
         u 0 * β 0 * activeRatioUpperBound P xbar 0 * P.biasWeight 0 *
           thetaI P.sirThreshold P.pathLossExp +
         u 0 * P.biasWeight 0 - ζ ≠
       -(∑ i, β i * u i * P.biasWeight 0) -
         u 0 * β 0 * P.biasWeight 0 * thetaI P.sirThreshold P.pathLossExp +
         u 0 * P.biasWeight 0 - ζ) := by
  let P := errataFig5Params
  let c := errataFig5Cache
  have hc : c ∈ lpFeasibleSet P 0.02 := errataFig5Cache_mem
  have hx_pos : (0 : ℝ) < 0.02 := by norm_num
  refine ⟨P, c, 0.02, 0, hc, hx_pos, ?_⟩
  dsimp only
  intro heq
  have hrho_lt : activeRatioUpperBound P 0.02 0 < 1 :=
    (asympActiveRatio_le_activeRatioUpperBound P hx_pos hc 0).2.2
  have hu0 : 0 < (asympPhiTerm P 0.02 c 0)⁻¹ := inv_pos.2 (asympPhiTerm_pos P hx_pos hc 0)
  have hβ0 : 0 < (c 0 * P.biasWeight 0) / asympPhiTerm P 0.02 c 0 :=
    div_pos (mul_pos (by norm_num [c, errataFig5Cache]) (P.biasWeight_pos 0))
      (asympPhiTerm_pos P hx_pos hc 0)
  have hv0 : 0 < P.biasWeight 0 := P.biasWeight_pos 0
  have hthI : 0 < thetaI P.sirThreshold P.pathLossExp :=
    thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp
  have hprod_pos : 0 < (asympPhiTerm P 0.02 c 0)⁻¹ *
      ((c 0 * P.biasWeight 0) / asympPhiTerm P 0.02 c 0) * P.biasWeight 0 *
      thetaI P.sirThreshold P.pathLossExp := by positivity
  nlinarith

/-- Compiling counterexample to the **literal** KKT stationarity display Eq. (68)
(`arXiv:1908.00786v1`, line 813) on the two-group Fig. 5 network
(`λ = (0.02, 0.02)`, `B = (0.1, 0.9)`, `x̄ = 0.02`), showing that both the index mismatch
`v_i` vs `v_m` in `-∑_i β_i u_i v_i` and the omitted `\overline{\rho}_m` factor strictly decrease
the literal LHS below the true Lagrangian partial derivative in `IsP32KKT` for every `ζ : ℝ`. -/
theorem errata_KT1_literal_counterexample :
    ∃ (P : SystemParams 2) (c : Fin 2 → ℝ) (xbar : ℝ),
      c ∈ lpFeasibleSet P xbar ∧ 0 < xbar ∧
      ∀ ζ : ℝ,
        let u : Fin 2 → ℝ := fun m => (asympPhiTerm P xbar c m)⁻¹
        let β : Fin 2 → ℝ := fun m => (c m * P.biasWeight m) / asympPhiTerm P xbar c m
        let literalLine813 :=
          -(∑ i, β i * u i * P.biasWeight i) -
            u 0 * β 0 * P.biasWeight 0 * thetaI P.sirThreshold P.pathLossExp +
            u 0 * P.biasWeight 0 - ζ
        let onlyRhoOmitted :=
          -(∑ i, β i * u i * P.biasWeight 0) -
            u 0 * β 0 * P.biasWeight 0 * thetaI P.sirThreshold P.pathLossExp +
            u 0 * P.biasWeight 0 - ζ
        let onlyIndexMismatch :=
          -(∑ i, β i * u i * P.biasWeight i) -
            u 0 * β 0 * activeRatioUpperBound P xbar 0 * P.biasWeight 0 *
              thetaI P.sirThreshold P.pathLossExp +
            u 0 * P.biasWeight 0 - ζ
        let truePartialDeriv :=
          -(∑ i, β i * u i * P.biasWeight 0) -
            u 0 * β 0 * activeRatioUpperBound P xbar 0 * P.biasWeight 0 *
              thetaI P.sirThreshold P.pathLossExp +
            u 0 * P.biasWeight 0 - ζ
        literalLine813 < onlyRhoOmitted ∧
          onlyRhoOmitted < truePartialDeriv ∧
          literalLine813 < onlyIndexMismatch ∧
          onlyIndexMismatch < truePartialDeriv ∧
          literalLine813 ≠ truePartialDeriv := by
  let P := errataFig5Params
  let c := errataFig5Cache
  have hc : c ∈ lpFeasibleSet P 0.02 := errataFig5Cache_mem
  have hx_pos : (0 : ℝ) < 0.02 := by norm_num
  refine ⟨P, c, 0.02, hc, hx_pos, fun ζ => ?_⟩
  dsimp only
  have hrho_lt : activeRatioUpperBound P 0.02 0 < 1 :=
    (asympActiveRatio_le_activeRatioUpperBound P hx_pos hc 0).2.2
  have hu0 : 0 < (asympPhiTerm P 0.02 c 0)⁻¹ := inv_pos.2 (asympPhiTerm_pos P hx_pos hc 0)
  have hu1 : 0 < (asympPhiTerm P 0.02 c 1)⁻¹ := inv_pos.2 (asympPhiTerm_pos P hx_pos hc 1)
  have hβ0 : 0 < (c 0 * P.biasWeight 0) / asympPhiTerm P 0.02 c 0 :=
    div_pos (mul_pos (by norm_num [c, errataFig5Cache]) (P.biasWeight_pos 0))
      (asympPhiTerm_pos P hx_pos hc 0)
  have hβ1 : 0 < (c 1 * P.biasWeight 1) / asympPhiTerm P 0.02 c 1 :=
    div_pos (mul_pos (by norm_num [c, errataFig5Cache]) (P.biasWeight_pos 1))
      (asympPhiTerm_pos P hx_pos hc 1)
  have hv0 : 0 < P.biasWeight 0 := P.biasWeight_pos 0
  have hv01 : P.biasWeight 0 < P.biasWeight 1 := by
    rw [P.biasWeight_def, P.biasWeight_def]
    exact Real.rpow_lt_rpow (P.trustBias_pos 0).le
      (by norm_num [P, errataFig5Params]) (by norm_num [P, errataFig5Params])
  have hthI : 0 < thetaI P.sirThreshold P.pathLossExp :=
    thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp
  have hsum_lt :
      ∑ i : Fin 2, ((c i * P.biasWeight i) / asympPhiTerm P 0.02 c i) *
          (asympPhiTerm P 0.02 c i)⁻¹ * P.biasWeight 0 <
        ∑ i : Fin 2, ((c i * P.biasWeight i) / asympPhiTerm P 0.02 c i) *
          (asympPhiTerm P 0.02 c i)⁻¹ * P.biasWeight i := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    nlinarith [mul_pos hβ1 hu1]
  have hrho_gap :
      (asympPhiTerm P 0.02 c 0)⁻¹ * ((c 0 * P.biasWeight 0) / asympPhiTerm P 0.02 c 0) *
          activeRatioUpperBound P 0.02 0 * P.biasWeight 0 * thetaI P.sirThreshold P.pathLossExp <
        (asympPhiTerm P 0.02 c 0)⁻¹ * ((c 0 * P.biasWeight 0) / asympPhiTerm P 0.02 c 0) *
          P.biasWeight 0 * thetaI P.sirThreshold P.pathLossExp := by
    have hprod_pos : 0 < (asympPhiTerm P 0.02 c 0)⁻¹ *
        ((c 0 * P.biasWeight 0) / asympPhiTerm P 0.02 c 0) * P.biasWeight 0 *
        thetaI P.sirThreshold P.pathLossExp := by positivity
    nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Compiling counterexample to the reversed primal inequality sign in Eq. (72)
(`arXiv:1908.00786v1`, line 817): `c_m v_m - β_m φ_m(c) ≤ 0` fails strictly at the primal-feasible
point `(c = (0.01, 0.01), β = 0)` of Problem (63). -/
theorem errata_KT5_sign_counterexample :
    ∃ (P : SystemParams 2) (c β : Fin 2 → ℝ) (xbar : ℝ),
      0 < xbar ∧ c ∈ lpFeasibleSet P xbar ∧
      (∀ m, β m ≤ c m * P.biasWeight m / asympPhiTerm P xbar c m) ∧
      (∀ m, 0 < c m * P.biasWeight m - β m * asympPhiTerm P xbar c m) ∧
      (∀ m, ¬ (c m * P.biasWeight m - β m * asympPhiTerm P xbar c m ≤ 0)) := by
  let P := errataFig5Params
  let c := errataFig5Cache
  have hc : c ∈ lpFeasibleSet P 0.02 := errataFig5Cache_mem
  have hpos : ∀ m : Fin 2, 0 < c m * P.biasWeight m := fun m =>
    mul_pos (by fin_cases m <;> norm_num [c, errataFig5Cache]) (P.biasWeight_pos m)
  refine ⟨P, c, 0, 0.02, by norm_num, hc, fun m => ?_, fun m => ?_, fun m => ?_⟩
  · exact (div_pos (hpos m) (asympPhiTerm_pos P (by norm_num) hc m)).le
  · simpa using hpos m
  · simpa using (hpos m).not_ge

/-! ### 6. Joint Non-Degenerate KKT Witness (`M = 2`, Biased Regime) -/

/-- Unconditional non-degenerate joint-hypothesis witness on the biased two-group Fig. 5 network
(`λ = (0.02, 0.02)`, `B = (0.1, 0.9)`, `x̄ = 0.02 ∈ (0, λ_0)`), simultaneously instantiating
`IsMaxOn`, vanishing Algorithm 2 residuals, and `IsP32KKT`. -/
theorem exists_biased_p32KKT_fin2 :
    ∃ (P : SystemParams 2) (xbar : ℝ) (c β u μ ν : Fin 2 → ℝ) (ζ : ℝ),
      P.trustBias 0 ≠ P.trustBias 1 ∧ 0 < xbar ∧ xbar < P.totalUserDensity ∧
      IsMaxOn (asympDinkelbachObj P xbar u β) (lpFeasibleSet P xbar) c ∧
      (∀ m, alg2ChiResidual P xbar c m (u m) = 0) ∧
      (∀ m, alg2KappaResidual P xbar c m (β m) = 0) ∧
      IsP32KKT P xbar c β u μ ν ζ := by
  let P := errataFig5Params
  have hbias_ne : P.trustBias 0 ≠ P.trustBias 1 := by norm_num [P, errataFig5Params]
  have htot : P.totalUserDensity = 0.04 := by
    simp [SystemParams.totalUserDensity_def, Fin.sum_univ_two, P, errataFig5Params]
    norm_num
  have hx_pos : (0 : ℝ) < 0.02 := by norm_num
  have hx_lt : (0.02 : ℝ) < P.totalUserDensity := by rw [htot]; norm_num
  obtain ⟨c, β, u, μ, ν, ζ, hmax, hstop_u, hstop_β, hkkt⟩ :=
    exists_p32KKT P hx_pos hx_lt.le
  exact ⟨P, 0.02, c, β, u, μ, ν, ζ, hbias_ne, hx_pos, hx_lt, hmax, hstop_u, hstop_β, hkkt⟩

end

end Papers.arxiv_1908_00786
