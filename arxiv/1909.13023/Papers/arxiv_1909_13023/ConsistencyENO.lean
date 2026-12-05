module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samala Rathan, G. Naga Raju, Ashlesha A. Bhise, "Simple smoothness indicator WENO-Z scheme for
hyperbolic conservation laws", arXiv:1909.13023, https://arxiv.org/abs/1909.13023 (DOI:
10.1016/j.apnum.2020.06.006). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno5
public import Papers.arxiv_1909_13023.WenoUD5
public import Papers.arxiv_1909_13023.Benchmarks

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ENO Property, Discontinuous Reconstruction, and Theorem 3.1 Consistency Analysis for WENO-UD5

Formalization of Sections 3.1 (ENO property), 3.3 (reconstruction in the discontinuous case), and
3.4 (Theorem 3.1: consistency analysis for `ε = Δx^m` and `p`, including the counterexample and
sharp repair for Part 2), plus benchmark instantiations from
`Papers.arxiv_1909_13023.Benchmarks`, of Samala Rathan, G. Naga Raju, and Ashlesha A. Bhise,
*Simple smoothness indicator WENO-Z scheme for hyperbolic conservation laws* (`arXiv:1909.13023`,
`arXiv:1909.13023v1`).

## Main declarations

* Section 3.1: `wenoUD5Alpha_div_eq`, `wenoUD5_eno_alpha_ratio_isBigO`,
  `wenoUD5_eno_weight_discontinuous`, `wenoUD5_eno_weight_discontinuous_p1`,
  `wenoUD5_eno_weight_discontinuous_p2`, `wenoUD5_eno_sum_smooth_tendsto_one`,
  `wenoUD5_eno_sum_smooth_theta`, `wenoUD5_eno_weight_smooth_theta`.
* Section 3.3: `wenoUD5_discontinuous_recon_isBigO`, `wenoUD5_discontinuous_recon_p1`,
  `wenoUD5_discontinuous_recon_p2`, `weno5Power_discontinuous_weight_isBigO`,
  `weno5Power_discontinuous_recon_isBigO`.
* Section 3.4 (Theorem 3.1, Part 1): `thm3_1_part1_weights`, `thm3_1_part1_weights_p2`,
  `wenoUD5Zeta_cellAvg_isBigO_pow_six`, `thm3_1_part1_weights_cellAvg`, `thm3_1_part1_recon`,
  `thm3_1_part1_flux_diff`.
* Section 3.4 (Theorem 3.1, Part 2): `unitStepFn`, `weno5Stencil_cellAvg_unitStepFn`,
  `erratum_thm3_1_part2_counterexample`, `thm3_1_part2_weights_repaired`, `thm3_1_part2_repaired`,
  `thm3_1_part2_single_jump`.
* Benchmark instantiations: `wenoUD5_case1_fifth_order`,
  `wenoUD5_case2_critical_point_fifth_order`, `wenoUD5_sinCube_critical_point_fifth_order`,
  `wenoUD5_discontinuousTestFn_third_order`.

## Source correspondence

* Section 3.1 (`\label{WLOC}`, lines 402–440): `wenoUD5Alpha_div_eq`,
  `wenoUD5_eno_alpha_ratio_isBigO`, `wenoUD5_eno_weight_discontinuous`,
  `wenoUD5_eno_weight_discontinuous_p1`, `wenoUD5_eno_weight_discontinuous_p2`,
  `wenoUD5_eno_sum_smooth_tendsto_one`, `wenoUD5_eno_sum_smooth_theta`,
  `wenoUD5_eno_weight_smooth_theta`.
* Section 3.3 (lines 550–591): `wenoUD5_discontinuous_recon_isBigO`,
  `wenoUD5_discontinuous_recon_p1`, `wenoUD5_discontinuous_recon_p2`,
  `weno5Power_discontinuous_weight_isBigO`, `weno5Power_discontinuous_recon_isBigO`.
* Section 3.4 (Theorem 3.1, lines 676–705): `thm3_1_part1_weights`, `thm3_1_part1_recon`,
  `thm3_1_part1_flux_diff`, `erratum_thm3_1_part2_counterexample`, `thm3_1_part2_repaired`,
  `thm3_1_part2_single_jump`, `wenoUD5_sinCube_critical_point_fifth_order`.

## Formalization Notes

* Theorem 3.1, Part 2 (`arXiv:1909.13023v1`, lines 678–700): the upper bound `m ≤ 6 - 3 / p` with
  `p = 2` and `m > 0` alone does not guarantee `O(Δx³)` near a discontinuity, because `ε = Δx^m`
  dominates `β_C = O(Δx²)` when `0 < m < 3 / 2`. On `unitStepFn` with `m = 1, p = 2`, the
  discontinuous stencil weight decays only as `O(Δx²)`, refuting `O(Δx³)`
  (`erratum_thm3_1_part2_counterexample`). Adding `3 / p ≤ m` (`3 / 2 ≤ m ≤ 9 / 2` for `p = 2`,
  including `m = 2`) restores `O(Δx³)` (`thm3_1_part2_repaired`, `thm3_1_part2_single_jump`).
-/

@[expose] public section

namespace Papers.arxiv_1909_13023

open NumericalAnalysis Filter Topology

/-! ### Helper Asymptotic Lemmas on `𝓝[>] 0` -/

private lemma eventually_pos_and_lt_one : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < 1 := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with h hh hball
  have hlt : |h| < 1 := by simpa [Real.dist_eq] using hball
  rw [abs_of_pos hh] at hlt; exact ⟨hh, hlt⟩

private lemma isBigO_nhdsGT_pow_of_le {a b : ℕ} (hba : b ≤ a) :
    (fun h : ℝ ↦ h ^ a) =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ b) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [eventually_pos_and_lt_one] with h ⟨h0, h1⟩
  simp only [Real.norm_eq_abs, one_mul, abs_pow, abs_of_pos h0]
  rw [show a = b + (a - b) by omega, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg h0.le b) (pow_le_one₀ h0.le h1.le)

private lemma isBigO_nhdsGT_rpow_of_le {a b : ℝ} (hba : b ≤ a) :
    (fun h : ℝ ↦ h ^ a) =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ b) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [eventually_pos_and_lt_one] with h ⟨h0, h1⟩
  simp only [Real.norm_eq_abs, one_mul, abs_of_pos (Real.rpow_pos_of_pos h0 _)]
  exact Real.rpow_le_rpow_of_exponent_ge h0 h1.le hba

private lemma isBigO_nhdsGT_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ i ∈ s, f i =O[𝓝[>] 0] g) : (fun h ↦ ∑ i ∈ s, f i h) =O[𝓝[>] 0] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Asymptotics.isBigO_zero g (𝓝[>] 0)
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr_left fun h ↦
      (Finset.sum_insert ha (f := fun i ↦ f i h)).symm

private lemma isBigO_nhdsGT_div_of_lower_const {num den g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hnum : num =O[𝓝[>] 0] g) (hden : ∀ᶠ h in 𝓝[>] 0, c ≤ den h) :
    (fun h ↦ num h / den h) =O[𝓝[>] 0] g := by
  rw [Asymptotics.isBigO_iff] at hnum ⊢; obtain ⟨C, hC⟩ := hnum; refine ⟨C / c, ?_⟩
  filter_upwards [hC, hden] with h hh hd
  have hdp : 0 < den h := lt_of_lt_of_le hc hd
  simp only [Real.norm_eq_abs, abs_div, abs_of_pos hdp] at hh ⊢; rw [div_le_iff₀ hdp]
  calc |num h| ≤ C * |g h| := hh
    _ = (C / c) * |g h| * c := by field_simp [hc.ne']
    _ ≤ (C / c) * |g h| * den h := mul_le_mul_of_nonneg_left hd (by
        rw [div_mul_eq_mul_div]; exact div_nonneg ((abs_nonneg _).trans hh) hc.le)

private lemma exists_not_mem_of_ne_univ {K : Finset (Fin 3)} (hK : K ≠ Finset.univ) :
    ∃ C : Fin 3, C ∉ K := by
  by_contra h; push Not at h; exact hK (Finset.eq_univ_iff_forall.mpr h)

private lemma contDiffAt_iteratedDeriv_of_contDiffAt {g : ℝ → ℝ} {x : ℝ} (m k : ℕ)
    (hg : ContDiffAt ℝ ((m + k : ℕ) : WithTop ℕ∞) g x) :
    ContDiffAt ℝ m (iteratedDeriv k g) x := by
  induction k generalizing g m with
  | zero => simpa using hg
  | succ k ih => rw [iteratedDeriv_succ']; exact ih m (hg.derivWithin (by norm_cast))

private lemma wenoUD5Weight_abs_rpow_sub_linear {F : Filter ℝ} {v : ℝ → Fin 5 → ℝ} {m : ℝ} {p : ℕ}
    (hF : F ≤ 𝓝[≠] 0) (hp : 1 ≤ p) (hm : m ≤ 6 - 3 / (p : ℝ))
    (hζ : (fun h : ℝ ↦ wenoUD5Zeta (v h)) =O[F] (fun h ↦ h ^ 6)) (k : Fin 3) :
    (fun h : ℝ ↦ wenoUD5Weight (|h| ^ m) p (v h) k - weno5LinearWeight k)
      =O[F] (fun h ↦ h ^ 3) := by
  have hexp : (3 : ℝ) ≤ (6 - m) * (p : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mp (by linarith)
  rw [Asymptotics.isBigO_iff] at hζ ⊢; obtain ⟨C, hC⟩ := hζ
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  refine ⟨weno5LinearWeight k * (max C 0) ^ p, ?_⟩
  filter_upwards [hC, hF self_mem_nhdsWithin,
    (hF.trans nhdsWithin_le_nhds) (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with h hc hne hball
  have habs_pos : 0 < |h| := abs_pos.mpr hne
  have habs_lt1 : |h| < 1 := by simpa [Real.dist_eq] using hball
  have hε : 0 < |h| ^ m := Real.rpow_pos_of_pos habs_pos m
  have hbd := abs_weno5ZWeight_sub_linear_le_of_le (p := p) hε (wenoUD5Zeta_nonneg (v h)) le_rfl
    (fun l ↦ weno5LocBeta_nonneg l (v h)) k
  rw [zero_add, ← wenoUD5Weight_def] at hbd
  simp only [Real.norm_eq_abs, abs_of_nonneg (wenoUD5Zeta_nonneg (v h)), abs_pow] at hc ⊢
  have hζ_le : wenoUD5Zeta (v h) ≤ max C 0 * |h| ^ 6 :=
    hc.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg habs_pos.le 6))
  have hdiv_le : wenoUD5Zeta (v h) / |h| ^ m ≤ max C 0 * |h| ^ (6 - m) := by
    rw [div_le_iff₀ hε, mul_assoc, ← Real.rpow_add habs_pos,
      show 6 - m + m = (6 : ℕ) by norm_num, Real.rpow_natCast]; exact hζ_le
  have hpow_le : (wenoUD5Zeta (v h) / |h| ^ m) ^ p ≤ (max C 0) ^ p * |h| ^ ((6 - m) * (p : ℝ)) := by
    calc (wenoUD5Zeta (v h) / |h| ^ m) ^ p ≤ (max C 0 * |h| ^ (6 - m)) ^ p :=
          pow_le_pow_left₀ (div_nonneg (wenoUD5Zeta_nonneg (v h)) hε.le) hdiv_le p
      _ = (max C 0) ^ p * |h| ^ ((6 - m) * (p : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast (|h| ^ (6 - m)) p, ← Real.rpow_mul habs_pos.le]
  have hrpow3 : |h| ^ ((6 - m) * (p : ℝ)) ≤ |h| ^ 3 :=
    (Real.rpow_le_rpow_of_exponent_ge habs_pos habs_lt1.le hexp).trans_eq (by norm_cast)
  calc |wenoUD5Weight (|h| ^ m) p (v h) k - weno5LinearWeight k|
      ≤ weno5LinearWeight k * (wenoUD5Zeta (v h) / |h| ^ m) ^ p := hbd
    _ ≤ weno5LinearWeight k * ((max C 0) ^ p * |h| ^ 3) := mul_le_mul_of_nonneg_left
        (hpow_le.trans (mul_le_mul_of_nonneg_left hrpow3 (pow_nonneg hC0 p)))
        (weno5LinearWeight_nonneg k)
    _ = weno5LinearWeight k * (max C 0) ^ p * |h| ^ 3 := by ring

/-! ### 1. Section 3.1 — ENO Property for Proposed WENO-UD5 Weights -/

section ENOProperty

/-- Exact algebraic ratio identity for unnormalized WENO-UD5 weights (Section 3.1):
`α_D / α_C = (d_D / d_C) * (((β_C + ε) / ζ)^p + ((β_C + ε) / (β_D + ε))^p) /
  (1 + ((β_C + ε) / ζ)^p)`. -/
theorem wenoUD5Alpha_div_eq {ε : ℝ} {p : ℕ} {v : Fin 5 → ℝ}
    (hε : 0 < ε) (hζ : 0 < wenoUD5Zeta v) (D C : Fin 3) :
    wenoUD5Alpha ε p v D / wenoUD5Alpha ε p v C =
      (weno5LinearWeight D / weno5LinearWeight C) *
        (((weno5LocBeta C v + ε) / wenoUD5Zeta v) ^ p +
          ((weno5LocBeta C v + ε) / (weno5LocBeta D v + ε)) ^ p) /
        (1 + ((weno5LocBeta C v + ε) / wenoUD5Zeta v) ^ p) := by
  have hbC : 0 < weno5LocBeta C v + ε := add_pos_of_nonneg_of_pos (weno5LocBeta_nonneg C v) hε
  have hbD : 0 < weno5LocBeta D v + ε := add_pos_of_nonneg_of_pos (weno5LocBeta_nonneg D v) hε
  have hdC := weno5LinearWeight_pos C
  have hden1 : 0 < 1 + (wenoUD5Zeta v / (weno5LocBeta C v + ε)) ^ p := by positivity
  have hden2 : 0 < 1 + ((weno5LocBeta C v + ε) / wenoUD5Zeta v) ^ p := by positivity
  rw [wenoUD5Alpha_def, wenoUD5Alpha_def, weno5ZAlpha_def, weno5ZAlpha_def]
  simp only [div_pow]
  field_simp [hbC.ne', hbD.ne', hζ.ne', hdC.ne', hden1.ne', hden2.ne']; ring

private lemma wenoUD5_eno_alpha_ratio_isBigO_general {v : ℝ → Fin 5 → ℝ} {ε g : ℝ → ℝ} {p : ℕ}
    {D C : Fin 3} (hε : ∀ᶠ h in 𝓝[>] 0, 0 < ε h)
    (hC : (fun h ↦ weno5LocBeta C (v h) + ε h) =O[𝓝[>] 0] g)
    (hD : ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta D (v h))
    (hZ : ∃ cZ > 0, ∀ᶠ h in 𝓝[>] 0, cZ ≤ wenoUD5Zeta (v h)) :
    (fun h ↦ wenoUD5Alpha (ε h) p (v h) D / wenoUD5Alpha (ε h) p (v h) C)
      =O[𝓝[>] 0] (fun h ↦ (g h) ^ p) := by
  obtain ⟨cD, hcD, hD_ev⟩ := hD; obtain ⟨cZ, hcZ, hZ_ev⟩ := hZ
  have ht1 := (isBigO_nhdsGT_div_of_lower_const hcZ hC hZ_ev).pow p
  have hD_add : ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta D (v h) + ε h := by
    filter_upwards [hD_ev, hε] with h hd he; linarith
  have ht2 := (isBigO_nhdsGT_div_of_lower_const hcD hC hD_add).pow p
  have hnum := (ht1.add ht2).const_mul_left (weno5LinearWeight D / weno5LinearWeight C)
  have hden : ∀ᶠ h in 𝓝[>] 0,
      (1 : ℝ) ≤ 1 + ((weno5LocBeta C (v h) + ε h) / wenoUD5Zeta (v h)) ^ p := by
    filter_upwards [hε, hZ_ev] with h he hz
    linarith [pow_nonneg (div_nonneg (add_nonneg (weno5LocBeta_nonneg C (v h)) he.le)
      (lt_of_lt_of_le hcZ hz).le) p]
  refine (isBigO_nhdsGT_div_of_lower_const zero_lt_one hnum hden).congr' ?_ EventuallyEq.rfl
  filter_upwards [hε, hZ_ev] with h he hz
  exact (wenoUD5Alpha_div_eq he (lt_of_lt_of_le hcZ hz) D C).symm

/-- Asymptotic ENO ratio for WENO-UD5 unnormalized weights: if `ε = O(h²)`, `β_C = O(h²)`,
`β_D ≥ cD > 0`, and `ζ ≥ cZ > 0`, then `α_D / α_C = O(h^(2p))`. -/
theorem wenoUD5_eno_alpha_ratio_isBigO {v : ℝ → Fin 5 → ℝ} {ε : ℝ → ℝ} {p : ℕ} {D C : Fin 3}
    (hε : ∀ᶠ h in 𝓝[>] 0, 0 < ε h) (hεO : ε =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hC : (fun h ↦ weno5LocBeta C (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hD : ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta D (v h))
    (hZ : ∃ cZ > 0, ∀ᶠ h in 𝓝[>] 0, cZ ≤ wenoUD5Zeta (v h)) :
    (fun h ↦ wenoUD5Alpha (ε h) p (v h) D / wenoUD5Alpha (ε h) p (v h) C)
      =O[𝓝[>] 0] (fun h ↦ h ^ (2 * p)) :=
  (wenoUD5_eno_alpha_ratio_isBigO_general hε (hC.add hεO) hD hZ).congr_right fun h ↦ by
    rw [← pow_mul]

private lemma wenoUD5_eno_weight_discontinuous_general {v : ℝ → Fin 5 → ℝ} {ε g : ℝ → ℝ}
    {p : ℕ} {D C : Fin 3} (hε : ∀ᶠ h in 𝓝[>] 0, 0 < ε h)
    (hC : (fun h ↦ weno5LocBeta C (v h) + ε h) =O[𝓝[>] 0] g)
    (hD : ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta D (v h))
    (hZ : ∃ cZ > 0, ∀ᶠ h in 𝓝[>] 0, cZ ≤ wenoUD5Zeta (v h)) :
    (fun h ↦ wenoUD5Weight (ε h) p (v h) D) =O[𝓝[>] 0] (fun h ↦ (g h) ^ p) := by
  have hrat := wenoUD5_eno_alpha_ratio_isBigO_general (p := p) hε hC hD hZ
  rw [Asymptotics.isBigO_iff] at hrat ⊢; obtain ⟨M, hM⟩ := hrat; refine ⟨M, ?_⟩
  filter_upwards [hM, hε] with h hm he
  have hle : wenoUD5Weight (ε h) p (v h) D ≤
      wenoUD5Alpha (ε h) p (v h) D / wenoUD5Alpha (ε h) p (v h) C := by
    rw [wenoUD5Weight_def, wenoUD5Alpha_def, wenoUD5Alpha_def]
    exact weno5ZWeight_le_div he (wenoUD5Zeta_nonneg (v h)) (fun j ↦ weno5LocBeta_nonneg j (v h))
      D C
  simp only [Real.norm_eq_abs] at hm ⊢; rw [abs_of_nonneg (wenoUD5Weight_nonneg he (v h) D)]
  exact hle.trans ((le_abs_self _).trans hm)

/-- ENO property for WENO-UD5 nonlinear weights (Section 3.1): `ω_D = O(h^(2p))`. -/
theorem wenoUD5_eno_weight_discontinuous {v : ℝ → Fin 5 → ℝ} {ε : ℝ → ℝ} {p : ℕ} {D C : Fin 3}
    (hε : ∀ᶠ h in 𝓝[>] 0, 0 < ε h) (hεO : ε =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hC : (fun h ↦ weno5LocBeta C (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hD : ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta D (v h))
    (hZ : ∃ cZ > 0, ∀ᶠ h in 𝓝[>] 0, cZ ≤ wenoUD5Zeta (v h)) :
    (fun h ↦ wenoUD5Weight (ε h) p (v h) D) =O[𝓝[>] 0] (fun h ↦ h ^ (2 * p)) :=
  (wenoUD5_eno_weight_discontinuous_general hε (hC.add hεO) hD hZ).congr_right fun h ↦ by
    rw [← pow_mul]

/-- Explicit `p = 1` ENO corollary: `ω_D = O(h²)` on a discontinuous substencil. -/
theorem wenoUD5_eno_weight_discontinuous_p1 {v : ℝ → Fin 5 → ℝ} {ε : ℝ → ℝ} {D C : Fin 3}
    (hε : ∀ᶠ h in 𝓝[>] 0, 0 < ε h) (hεO : ε =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hC : (fun h ↦ weno5LocBeta C (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hD : ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta D (v h))
    (hZ : ∃ cZ > 0, ∀ᶠ h in 𝓝[>] 0, cZ ≤ wenoUD5Zeta (v h)) :
    (fun h ↦ wenoUD5Weight (ε h) 1 (v h) D) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  simpa only [mul_one] using wenoUD5_eno_weight_discontinuous (p := 1) hε hεO hC hD hZ

/-- Explicit `p = 2` ENO corollary: `ω_D = O(h⁴)` on a discontinuous substencil. -/
theorem wenoUD5_eno_weight_discontinuous_p2 {v : ℝ → Fin 5 → ℝ} {ε : ℝ → ℝ} {D C : Fin 3}
    (hε : ∀ᶠ h in 𝓝[>] 0, 0 < ε h) (hεO : ε =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hC : (fun h ↦ weno5LocBeta C (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hD : ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta D (v h))
    (hZ : ∃ cZ > 0, ∀ᶠ h in 𝓝[>] 0, cZ ≤ wenoUD5Zeta (v h)) :
    (fun h ↦ wenoUD5Weight (ε h) 2 (v h) D) =O[𝓝[>] 0] (fun h ↦ h ^ 4) := by
  simpa only [show 2 * 2 = 4 by rfl] using
    wenoUD5_eno_weight_discontinuous (p := 2) hε hεO hC hD hZ

/-- Total smooth-substencil weight approaches `1` at rate `O(h^(2p))`. -/
theorem wenoUD5_eno_sum_smooth_tendsto_one {K : Finset (Fin 3)} {v : ℝ → Fin 5 → ℝ} {ε : ℝ → ℝ}
    {p : ℕ} (hε : ∀ᶠ h in 𝓝[>] 0, 0 < ε h) (hεO : ε =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hC : ∃ C ∉ K, (fun h ↦ weno5LocBeta C (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hD : ∀ D ∈ K, ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta D (v h))
    (hZ : ∃ cZ > 0, ∀ᶠ h in 𝓝[>] 0, cZ ≤ wenoUD5Zeta (v h)) :
    (fun h ↦ 1 - ∑ k ∈ Kᶜ, wenoUD5Weight (ε h) p (v h) k) =O[𝓝[>] 0] (fun h ↦ h ^ (2 * p)) := by
  obtain ⟨C, _, hCO⟩ := hC
  refine (isBigO_nhdsGT_sum_finset K fun D hDK ↦
    wenoUD5_eno_weight_discontinuous hε hεO hCO (hD D hDK) hZ).congr' ?_ EventuallyEq.rfl
  filter_upwards [hε] with h he
  have htot := sum_wenoUD5Weight_eq_one (p := p) he (v h)
  have hpart := Finset.sum_add_sum_compl K (fun k ↦ wenoUD5Weight (ε h) p (v h) k); linarith

/-- Total smooth-substencil weight is bounded below by a positive constant (`Θ(1)`) when `1 ≤ p`. -/
theorem wenoUD5_eno_sum_smooth_theta {K : Finset (Fin 3)} {v : ℝ → Fin 5 → ℝ} {ε : ℝ → ℝ}
    {p : ℕ} (hp : 1 ≤ p) (hε : ∀ᶠ h in 𝓝[>] 0, 0 < ε h) (hεO : ε =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hC : ∃ C ∉ K, (fun h ↦ weno5LocBeta C (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hD : ∀ D ∈ K, ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta D (v h))
    (hZ : ∃ cZ > 0, ∀ᶠ h in 𝓝[>] 0, cZ ≤ wenoUD5Zeta (v h)) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] 0,
      c ≤ ∑ k ∈ Kᶜ, wenoUD5Weight (ε h) p (v h) k ∧
        ∑ k ∈ Kᶜ, wenoUD5Weight (ε h) p (v h) k ≤ 1 := by
  have hdiff := wenoUD5_eno_sum_smooth_tendsto_one (p := p) hε hεO hC hD hZ
  have hpow0 : Tendsto (fun h : ℝ ↦ h ^ (2 * p)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : 2 * p ≠ 0)] using
      ((continuous_pow (2 * p)).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hlt := (hdiff.trans_tendsto hpow0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [hlt, hε] with h hhalf he
  have htot := sum_wenoUD5Weight_eq_one (p := p) he (v h)
  have hle : ∑ k ∈ Kᶜ, wenoUD5Weight (ε h) p (v h) k ≤
      ∑ k : Fin 3, wenoUD5Weight (ε h) p (v h) k :=
    Finset.sum_le_univ_sum_of_nonneg fun k ↦ wenoUD5Weight_nonneg he (v h) k
  exact ⟨by linarith, by linarith⟩

/-- Individual smooth-substencil `Θ(1)` weight property: when every smooth substencil `k ∉ K`
has comparable indicator `c₁ h² ≤ β_k + ε ≤ c₂ h²` (`0 < c₁`), every smooth stencil weight
satisfies `c ≤ ω_C ≤ 1` for some `c > 0` (`ω_C = Θ(1)`). -/
theorem wenoUD5_eno_weight_smooth_theta {K : Finset (Fin 3)} {v : ℝ → Fin 5 → ℝ} {ε : ℝ → ℝ}
    {p : ℕ} {C : Fin 3} (hCK : C ∉ K) (hε : ∀ᶠ h in 𝓝[>] 0, 0 < ε h)
    (hSmooth : ∀ k ∉ K, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ᶠ h in 𝓝[>] 0,
      c₁ * h ^ 2 ≤ weno5LocBeta k (v h) + ε h ∧ weno5LocBeta k (v h) + ε h ≤ c₂ * h ^ 2)
    (hD : ∀ D ∈ K, ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta D (v h))
    (hZ : ∃ cZ > 0, ∀ᶠ h in 𝓝[>] 0, cZ ≤ wenoUD5Zeta (v h)) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] 0,
      c ≤ wenoUD5Weight (ε h) p (v h) C ∧ wenoUD5Weight (ε h) p (v h) C ≤ 1 := by
  obtain ⟨c₁C, c₂C, hc₁C, hC_ev⟩ := hSmooth C hCK
  have hC_O : (fun h ↦ weno5LocBeta C (v h) + ε h) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨|c₂C|, ?_⟩
    filter_upwards [hC_ev, hε, eventually_pos_and_lt_one] with h ⟨_, hup⟩ he ⟨h0, _⟩
    have hpos : 0 < weno5LocBeta C (v h) + ε h :=
      add_pos_of_nonneg_of_pos (weno5LocBeta_nonneg C (v h)) he
    simp only [Real.norm_eq_abs, abs_of_pos hpos, abs_pow, abs_of_pos h0]
    exact hup.trans (mul_le_mul_of_nonneg_right (le_abs_self c₂C) (sq_nonneg h))
  have hratio_bd : ∀ l : Fin 3, ∃ M > 0, ∀ᶠ h in 𝓝[>] 0,
      wenoUD5Alpha (ε h) p (v h) l / wenoUD5Alpha (ε h) p (v h) C ≤ M := fun l ↦ by
    by_cases hl : l ∈ K
    · obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp
        (wenoUD5_eno_alpha_ratio_isBigO_general (p := p) hε hC_O (hD l hl) hZ)
      refine ⟨|M| + 1, by positivity, ?_⟩
      filter_upwards [hM, eventually_pos_and_lt_one] with h hm ⟨h0, h1⟩
      simp only [Real.norm_eq_abs, abs_pow, abs_of_pos h0] at hm
      have hp1 : (h ^ 2) ^ p ≤ 1 := pow_le_one₀ (sq_nonneg h) (pow_le_one₀ h0.le h1.le)
      have h2' := mul_le_mul_of_nonneg_right (le_abs_self M) (pow_nonneg (sq_nonneg h) p)
      have h3' := mul_le_mul_of_nonneg_left hp1 (abs_nonneg M)
      exact (le_abs_self _).trans (hm.trans (by linarith))
    · obtain ⟨c₁l, _, hc₁l, hl_ev⟩ := hSmooth l hl; obtain ⟨cZ, hcZ, hZ_ev⟩ := hZ
      have hc₂C_pos : 0 < c₂C := by
        obtain ⟨h, ⟨hlow, hup⟩, h0, _⟩ := (hC_ev.and eventually_pos_and_lt_one).exists
        nlinarith [sq_pos_of_pos h0]
      have hdl := weno5LinearWeight_pos l; have hdC := weno5LinearWeight_pos C
      refine ⟨(weno5LinearWeight l / weno5LinearWeight C) * (1 + (c₂C / c₁l) ^ p),
        mul_pos (div_pos hdl hdC) (by positivity), ?_⟩
      filter_upwards [hC_ev, hl_ev, hε, hZ_ev, eventually_pos_and_lt_one] with h
        ⟨_, hCup⟩ ⟨hl_low, _⟩ he hz ⟨h0, _⟩
      have hbC : 0 < weno5LocBeta C (v h) + ε h :=
        add_pos_of_nonneg_of_pos (weno5LocBeta_nonneg C (v h)) he
      have hbl : 0 < weno5LocBeta l (v h) + ε h :=
        add_pos_of_nonneg_of_pos (weno5LocBeta_nonneg l (v h)) he
      have hZp : 0 < wenoUD5Zeta (v h) := lt_of_lt_of_le hcZ hz
      rw [wenoUD5Alpha_div_eq he hZp l C]
      have ha0 : 0 ≤ ((weno5LocBeta C (v h) + ε h) / wenoUD5Zeta (v h)) ^ p :=
        pow_nonneg (div_nonneg hbC.le hZp.le) p
      have hfrac_le : (weno5LocBeta C (v h) + ε h) / (weno5LocBeta l (v h) + ε h) ≤ c₂C / c₁l := by
        rw [div_le_div_iff₀ hbl hc₁l]
        linarith [mul_le_mul_of_nonneg_right hCup hc₁l.le,
          mul_le_mul_of_nonneg_left hl_low hc₂C_pos.le]
      have hpow_le := pow_le_pow_left₀ (div_nonneg hbC.le hbl.le) hfrac_le p
      have hden_pos : 0 < 1 + ((weno5LocBeta C (v h) + ε h) / wenoUD5Zeta (v h)) ^ p := by linarith
      rw [div_le_iff₀ hden_pos]
      have hstep : ((weno5LocBeta C (v h) + ε h) / wenoUD5Zeta (v h)) ^ p +
          ((weno5LocBeta C (v h) + ε h) / (weno5LocBeta l (v h) + ε h)) ^ p ≤
          (1 + (c₂C / c₁l) ^ p) *
            (1 + ((weno5LocBeta C (v h) + ε h) / wenoUD5Zeta (v h)) ^ p) := by
        nlinarith [pow_nonneg (div_nonneg hc₂C_pos.le hc₁l.le) p]
      linarith [mul_le_mul_of_nonneg_left hstep (div_pos hdl hdC).le]
  obtain ⟨M0, hM0, h0⟩ := hratio_bd 0; obtain ⟨M1, hM1, h1⟩ := hratio_bd 1
  obtain ⟨M2, hM2, h2⟩ := hratio_bd 2
  refine ⟨1 / (M0 + M1 + M2), by positivity, ?_⟩
  filter_upwards [h0, h1, h2, hε] with h hr0 hr1 hr2 he
  refine ⟨?_, (wenoUD5Weight_lt_one he (v h) C).le⟩
  have hα_pos : ∀ l : Fin 3, 0 < wenoUD5Alpha (ε h) p (v h) l := fun l ↦ by
    rw [wenoUD5Alpha_def]
    exact weno5ZAlpha_pos he (wenoUD5Zeta_nonneg (v h)) (fun j ↦ weno5LocBeta_nonneg j (v h)) l
  have hsum_pos : 0 < ∑ l : Fin 3, wenoUD5Alpha (ε h) p (v h) l :=
    Finset.sum_pos (fun l _ ↦ hα_pos l) Finset.univ_nonempty
  have hsum_div : (∑ l : Fin 3, wenoUD5Alpha (ε h) p (v h) l) / wenoUD5Alpha (ε h) p (v h) C ≤
      M0 + M1 + M2 := by rw [Fin.sum_univ_three, add_div, add_div]; linarith
  rw [wenoUD5Weight_eq_div, div_le_div_iff₀ (by positivity) hsum_pos, one_mul]
  rw [div_le_iff₀ (hα_pos C)] at hsum_div; linarith

end ENOProperty

/-! ### 2. Section 3.3 — Reconstruction in the Discontinuous Case -/

section DiscontinuousReconstruction

private lemma weno5Recon_discontinuous_err_add {K : Finset (Fin 3)} {h_true : ℝ → ℝ}
    {v : ℝ → Fin 5 → ℝ} {ω : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ}
    (hsum : ∀ᶠ h in 𝓝[>] 0, ∑ k : Fin 3, ω h k = 1)
    (hω_bd : ∀ k : Fin 3, ∀ᶠ h in 𝓝[>] 0, 0 ≤ ω h k ∧ ω h k ≤ 1)
    (hSmoothErr : ∀ k ∉ K, (fun h ↦ h_true h - weno5FluxCand k (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 3))
    (hDiscW : ∀ k ∈ K, (fun h ↦ ω h k) =O[𝓝[>] 0] g)
    (hDiscErr : ∀ k ∈ K, (fun h ↦ h_true h - weno5FluxCand k (v h)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)))
    {r : ℝ → ℝ} (h3r : (fun h : ℝ ↦ h ^ 3) =O[𝓝[>] 0] r) (hgr : g =O[𝓝[>] 0] r) :
    (fun h ↦ h_true h - weno5Recon (ω h) (v h)) =O[𝓝[>] 0] r := by
  have hsmooth_term : ∀ k ∈ Kᶜ,
      (fun h ↦ ω h k * (h_true h - weno5FluxCand k (v h))) =O[𝓝[>] 0] r := fun k hk ↦ by
    have hwk : (fun h ↦ ω h k) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
      filter_upwards [hω_bd k] with h ⟨h0, h1⟩
      simp only [Real.norm_eq_abs, abs_of_nonneg h0, abs_one, mul_one]; exact h1
    exact ((hwk.mul (hSmoothErr k (Finset.mem_compl.mp hk))).congr_right fun h ↦ by ring).trans h3r
  have hdisc_term : ∀ k ∈ K,
      (fun h ↦ ω h k * (h_true h - weno5FluxCand k (v h))) =O[𝓝[>] 0] r := fun k hk ↦
    (((hDiscW k hk).mul (hDiscErr k hk)).congr_right fun h ↦ by ring).trans hgr
  refine ((isBigO_nhdsGT_sum_finset Kᶜ hsmooth_term).add
    (isBigO_nhdsGT_sum_finset K hdisc_term)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hsum] with h hs
  rw [weno5Recon_def, add_comm,
    Finset.sum_add_sum_compl K (fun k ↦ ω h k * (h_true h - weno5FluxCand k (v h)))]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]

/-- Section 3.3 discontinuous reconstruction accuracy for WENO-UD5:
`h_true - recon = O(h^(min 3 (2 * p)))`. -/
theorem wenoUD5_discontinuous_recon_isBigO {K : Finset (Fin 3)} {h_true : ℝ → ℝ}
    {v : ℝ → Fin 5 → ℝ} {ε : ℝ → ℝ} {p : ℕ}
    (hK : K ≠ Finset.univ) (hε : ∀ᶠ h in 𝓝[>] 0, 0 < ε h)
    (hεO : ε =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hZ : ∃ cZ > 0, ∀ᶠ h in 𝓝[>] 0, cZ ≤ wenoUD5Zeta (v h))
    (hSmoothBeta : ∀ k ∉ K, (fun h ↦ weno5LocBeta k (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hSmoothErr : ∀ k ∉ K, (fun h ↦ h_true h - weno5FluxCand k (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 3))
    (hDiscBeta : ∀ k ∈ K, ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta k (v h))
    (hDiscErr : ∀ k ∈ K, (fun h ↦ h_true h - weno5FluxCand k (v h)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) :
    (fun h ↦ h_true h - wenoUD5Recon (ε h) p (v h))
      =O[𝓝[>] 0] (fun h ↦ h ^ (min 3 (2 * p))) := by
  obtain ⟨C, hCK⟩ := exists_not_mem_of_ne_univ hK
  simp only [wenoUD5Recon_def]
  exact weno5Recon_discontinuous_err_add
    (hε.mono fun h he ↦ sum_wenoUD5Weight_eq_one he (v h))
    (fun k ↦ hε.mono fun h he ↦
      ⟨wenoUD5Weight_nonneg he (v h) k, (wenoUD5Weight_lt_one he (v h) k).le⟩)
    hSmoothErr
    (fun k hk ↦ wenoUD5_eno_weight_discontinuous hε hεO (hSmoothBeta C hCK) (hDiscBeta k hk) hZ)
    hDiscErr (isBigO_nhdsGT_pow_of_le (Nat.min_le_left 3 (2 * p)))
    (isBigO_nhdsGT_pow_of_le (Nat.min_le_right 3 (2 * p)))

/-- Explicit `p = 1` Section 3.3 corollary: WENO-UD5 (`p = 1`) yields `O(h²)`. -/
theorem wenoUD5_discontinuous_recon_p1 {K : Finset (Fin 3)} {h_true : ℝ → ℝ}
    {v : ℝ → Fin 5 → ℝ} {ε : ℝ → ℝ}
    (hK : K ≠ Finset.univ) (hε : ∀ᶠ h in 𝓝[>] 0, 0 < ε h)
    (hεO : ε =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hZ : ∃ cZ > 0, ∀ᶠ h in 𝓝[>] 0, cZ ≤ wenoUD5Zeta (v h))
    (hSmoothBeta : ∀ k ∉ K, (fun h ↦ weno5LocBeta k (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hSmoothErr : ∀ k ∉ K, (fun h ↦ h_true h - weno5FluxCand k (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 3))
    (hDiscBeta : ∀ k ∈ K, ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta k (v h))
    (hDiscErr : ∀ k ∈ K, (fun h ↦ h_true h - weno5FluxCand k (v h)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) :
    (fun h ↦ h_true h - wenoUD5Recon (ε h) 1 (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
  simpa only [show min 3 (2 * 1) = 2 by rfl] using
    wenoUD5_discontinuous_recon_isBigO (p := 1) hK hε hεO hZ hSmoothBeta hSmoothErr hDiscBeta
      hDiscErr

/-- Explicit `p = 2` Section 3.3 corollary: WENO-UD5 (`p = 2`) achieves third-order ENO accuracy
`O(h³)` near a discontinuity. -/
theorem wenoUD5_discontinuous_recon_p2 {K : Finset (Fin 3)} {h_true : ℝ → ℝ}
    {v : ℝ → Fin 5 → ℝ} {ε : ℝ → ℝ}
    (hK : K ≠ Finset.univ) (hε : ∀ᶠ h in 𝓝[>] 0, 0 < ε h)
    (hεO : ε =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hZ : ∃ cZ > 0, ∀ᶠ h in 𝓝[>] 0, cZ ≤ wenoUD5Zeta (v h))
    (hSmoothBeta : ∀ k ∉ K, (fun h ↦ weno5LocBeta k (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hSmoothErr : ∀ k ∉ K, (fun h ↦ h_true h - weno5FluxCand k (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 3))
    (hDiscBeta : ∀ k ∈ K, ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta k (v h))
    (hDiscErr : ∀ k ∈ K, (fun h ↦ h_true h - weno5FluxCand k (v h)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) :
    (fun h ↦ h_true h - wenoUD5Recon (ε h) 2 (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  simpa only [show min 3 (2 * 2) = 3 by rfl] using
    wenoUD5_discontinuous_recon_isBigO (p := 2) hK hε hεO hZ hSmoothBeta hSmoothErr hDiscBeta
      hDiscErr

/-- Discontinuous-stencil weight decay `O(h^(2p))` for standard power-weighted schemes
`weno5PowerWeight` (WENO-LOC and WENO-JS5 in Section 3.3). -/
theorem weno5Power_discontinuous_weight_isBigO {β : ℝ → Fin 3 → ℝ} {ε : ℝ → ℝ} {p : ℕ}
    {D C : Fin 3} (hε : ∀ᶠ h in 𝓝[>] 0, 0 < ε h) (hεO : ε =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hβ0 : ∀ᶠ h in 𝓝[>] 0, ∀ l : Fin 3, 0 ≤ β h l)
    (hC : (fun h ↦ β h C) =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hD : ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ β h D) :
    (fun h ↦ weno5PowerWeight (ε h) p (β h) D) =O[𝓝[>] 0] (fun h ↦ h ^ (2 * p)) := by
  obtain ⟨cD, hcD, hD_ev⟩ := hD
  have hD_add : ∀ᶠ h in 𝓝[>] 0, cD ≤ ε h + β h D := by
    filter_upwards [hD_ev, hε] with h hd he; linarith
  have hratO : (fun h ↦ (weno5LinearWeight D / weno5LinearWeight C) *
      ((ε h + β h C) / (ε h + β h D)) ^ p) =O[𝓝[>] 0] (fun h ↦ h ^ (2 * p)) :=
    (((isBigO_nhdsGT_div_of_lower_const hcD (hεO.add hC) hD_add).pow p).const_mul_left
      (weno5LinearWeight D / weno5LinearWeight C)).congr_right fun h ↦ by rw [← pow_mul]
  rw [Asymptotics.isBigO_iff] at hratO ⊢; obtain ⟨M, hM⟩ := hratO; refine ⟨M, ?_⟩
  filter_upwards [hM, hε, hβ0] with h hm he hb0
  have hαC_pos := weno5PowerAlpha_pos (p := p) he hb0 C
  have hαD_pos := weno5PowerAlpha_pos (p := p) he hb0 D
  have hsum_ge : weno5PowerAlpha (ε h) p (β h) C ≤ ∑ l : Fin 3, weno5PowerAlpha (ε h) p (β h) l :=
    Finset.single_le_sum (fun l _ ↦ (weno5PowerAlpha_pos he hb0 l).le) (Finset.mem_univ C)
  have hle : weno5PowerWeight (ε h) p (β h) D ≤
      (weno5LinearWeight D / weno5LinearWeight C) * ((ε h + β h C) / (ε h + β h D)) ^ p := by
    rw [weno5PowerWeight_def]
    calc weno5PowerAlpha (ε h) p (β h) D / ∑ l : Fin 3, weno5PowerAlpha (ε h) p (β h) l
        ≤ weno5PowerAlpha (ε h) p (β h) D / weno5PowerAlpha (ε h) p (β h) C :=
          div_le_div_of_nonneg_left hαD_pos.le hαC_pos hsum_ge
      _ = (weno5LinearWeight D / weno5LinearWeight C) * ((ε h + β h C) / (ε h + β h D)) ^ p := by
          rw [weno5PowerAlpha_def, weno5PowerAlpha_def, div_pow]
          have h1 : 0 < (ε h + β h C) ^ p := pow_pos (add_pos_of_pos_of_nonneg he (hb0 C)) p
          have h2 : 0 < (ε h + β h D) ^ p := pow_pos (add_pos_of_pos_of_nonneg he (hb0 D)) p
          field_simp [(weno5LinearWeight_pos C).ne', h1.ne', h2.ne']
  simp only [Real.norm_eq_abs] at hm ⊢; rw [abs_of_nonneg (weno5PowerWeight_pos he hb0 D).le]
  exact hle.trans ((le_abs_self _).trans hm)

/-- Section 3.3 discontinuous reconstruction accuracy for standard power-weighted schemes
`weno5PowerWeight` (WENO-LOC and WENO-JS5): `h_true - recon = O(h^(min 3 (2 * p)))`. -/
theorem weno5Power_discontinuous_recon_isBigO {K : Finset (Fin 3)} {h_true : ℝ → ℝ}
    {v : ℝ → Fin 5 → ℝ} {β : ℝ → Fin 3 → ℝ} {ε : ℝ → ℝ} {p : ℕ}
    (hK : K ≠ Finset.univ) (hε : ∀ᶠ h in 𝓝[>] 0, 0 < ε h)
    (hεO : ε =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hβ0 : ∀ᶠ h in 𝓝[>] 0, ∀ l : Fin 3, 0 ≤ β h l)
    (hSmoothBeta : ∀ k ∉ K, (fun h ↦ β h k) =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hSmoothErr : ∀ k ∉ K, (fun h ↦ h_true h - weno5FluxCand k (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 3))
    (hDiscBeta : ∀ k ∈ K, ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ β h k)
    (hDiscErr : ∀ k ∈ K, (fun h ↦ h_true h - weno5FluxCand k (v h)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) :
    (fun h ↦ h_true h - weno5Recon (weno5PowerWeight (ε h) p (β h)) (v h))
      =O[𝓝[>] 0] (fun h ↦ h ^ (min 3 (2 * p))) := by
  obtain ⟨C, hCK⟩ := exists_not_mem_of_ne_univ hK
  exact weno5Recon_discontinuous_err_add
    (by filter_upwards [hε, hβ0] with h he hb; exact sum_weno5PowerWeight_eq_one he hb)
    (fun k ↦ by
      filter_upwards [hε, hβ0] with h he hb
      exact ⟨(weno5PowerWeight_pos he hb k).le, (weno5PowerWeight_lt_one he hb k).le⟩)
    hSmoothErr
    (fun k hk ↦ weno5Power_discontinuous_weight_isBigO hε hεO hβ0 (hSmoothBeta C hCK)
      (hDiscBeta k hk))
    hDiscErr (isBigO_nhdsGT_pow_of_le (Nat.min_le_left 3 (2 * p)))
    (isBigO_nhdsGT_pow_of_le (Nat.min_le_right 3 (2 * p)))

end DiscontinuousReconstruction

/-! ### 3. Section 3.4 — Theorem 3.1, Part 1: Consistency Analysis in Smooth Regions -/

section Theorem3_1Part1

private lemma wenoUD5Weight_rpow_sub_linear_of_zeta_pow_six {v : ℝ → Fin 5 → ℝ} {m : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hm : m ≤ 6 - 3 / (p : ℝ))
    (hζ : (fun h : ℝ ↦ wenoUD5Zeta (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 6)) (k : Fin 3) :
    (fun h : ℝ ↦ wenoUD5Weight (h ^ m) p (v h) k - weno5LinearWeight k)
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
  refine (wenoUD5Weight_abs_rpow_sub_linear hmono hp hm hζ k).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h h0; rw [abs_of_pos h0]

/-- **Theorem 3.1, Part 1a (point-value weights at arbitrary critical points)**: for ANY
`ContDiffAt ℝ 4 f x`, any shift `s : ℝ`, `1 ≤ p`, and `m ≤ 6 - 3 / p` (in particular any
`0 < m ≤ 6 - 3 / p`), the WENO-UD5 weights with `ε = h^m` satisfy `ω_k - d_k = O(h³)`. -/
theorem thm3_1_part1_weights {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 4 f x)
    {m : ℝ} {p : ℕ} (hp : 1 ≤ p) (hm : m ≤ 6 - 3 / (p : ℝ))
    (s : ℝ) (k : Fin 3) :
    (fun h : ℝ ↦ wenoUD5Weight (h ^ m) p (weno5Stencil f (x + s * h) h) k - weno5LinearWeight k)
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) :=
  wenoUD5Weight_rpow_sub_linear_of_zeta_pow_six hp hm
    ((wenoUD5Zeta_shift_isBigO_pow_six hf s).mono nhdsWithin_le_nhds) k

/-- Specialization of Theorem 3.1, Part 1a to `p = 2`, `m ≤ 9 / 2`, and `s = 0`. -/
theorem thm3_1_part1_weights_p2 {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 4 f x)
    {m : ℝ} (hm : m ≤ 9 / 2) (k : Fin 3) :
    (fun h : ℝ ↦ wenoUD5Weight (h ^ m) 2 (weno5Stencil f x h) k - weno5LinearWeight k)
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  simpa only [zero_mul, add_zero] using
    thm3_1_part1_weights hf (by omega : 1 ≤ 2) (by norm_num; linarith) 0 k

private lemma isBigO_nhdsGT_sq_sub_sq {u q : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (huq : (fun h ↦ u h - q h) =O[𝓝[>] 0] (fun h ↦ h ^ b))
    (hq : q =O[𝓝[>] 0] (fun h ↦ h ^ a)) :
    (fun h ↦ u h ^ 2 - q h ^ 2) =O[𝓝[>] 0] (fun h ↦ h ^ (b + a)) :=
  (huq.mul (((huq.trans (isBigO_nhdsGT_pow_of_le hab)).add hq).congr_left (fun h ↦ by ring) |>.add
    hq)).congr (fun h ↦ by ring) (fun h ↦ by rw [pow_add])

/-- Universal `O(h⁶)` bound for `wenoUD5Zeta` on the cell-average stencil of any
`ContDiffAt ℝ 4 h_fn x`. -/
theorem wenoUD5Zeta_cellAvg_isBigO_pow_six {h_fn : ℝ → ℝ} {x : ℝ}
    (hh : ContDiffAt ℝ 4 h_fn x) :
    (fun h : ℝ ↦ wenoUD5Zeta (weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h))
      =O[𝓝[>] 0] (fun h ↦ h ^ 6) := by
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
  have htay : ∀ c : ℝ,
      (fun h : ℝ ↦ weno5CellAvg h_fn (x + c * h) h -
        ∑ k ∈ Finset.range 4, (iteratedDeriv k h_fn x / ((k + 1).factorial : ℝ)) *
          ((c + 1 / 2) ^ (k + 1) - (c - 1 / 2) ^ (k + 1)) * h ^ k)
      =O[𝓝[>] 0] (fun h ↦ h ^ 4) := fun c ↦ (taylor_cellAvg_isBigO hh c).mono hmono
  let f2 := iteratedDeriv 2 h_fn x; let f3 := iteratedDeriv 3 h_fn x
  let q : ℝ → ℝ → ℝ := fun c h ↦ f2 * h ^ 2 + c * f3 * h ^ 3
  have hd_sq : ∀ c : ℝ,
      (fun h : ℝ ↦ (weno5CellAvg h_fn (x + (c - 1) * h) h -
          2 * weno5CellAvg h_fn (x + c * h) h +
          weno5CellAvg h_fn (x + (c + 1) * h) h) ^ 2 - q c h ^ 2)
      =O[𝓝[>] 0] (fun h ↦ h ^ 6) := fun c ↦ by
    have hlin : (fun h : ℝ ↦ (weno5CellAvg h_fn (x + (c - 1) * h) h -
          2 * weno5CellAvg h_fn (x + c * h) h +
          weno5CellAvg h_fn (x + (c + 1) * h) h) - q c h) =O[𝓝[>] 0] (fun h ↦ h ^ 4) :=
      (((htay (c - 1)).sub ((htay c).const_mul_left 2)).add (htay (c + 1))).congr_left fun h ↦ by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, Nat.cast_mul, Nat.cast_one, q, f2, f3]; ring
    have hq2 : q c =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ 2) :=
      (((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0)).const_mul_left f2).add
        ((isBigO_nhdsGT_pow_of_le (by omega : 2 ≤ 3)).const_mul_left (c * f3))).congr_left
        fun h ↦ by simp only [q]
    exact isBigO_nhdsGT_sq_sub_sq (by omega : 2 ≤ 4) hlin hq2
  have hS : (fun h : ℝ ↦
      (weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h 0 -
        2 * weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h 1 +
        weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h 2) ^ 2 -
      2 * (weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h 1 -
        2 * weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h 2 +
        weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h 3) ^ 2 +
      (weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h 2 -
        2 * weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h 3 +
        weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h 4) ^ 2)
      =O[𝓝[>] 0] (fun h ↦ h ^ 6) :=
    ((((hd_sq (-1)).sub ((hd_sq 0).const_mul_left 2)).add (hd_sq 1)).add
      ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 6) (𝓝[>] 0)).const_mul_left
        (2 * f3 ^ 2))).congr_left fun h ↦ by
      simp only [weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three,
        weno5Stencil_four, q, show x + (-1 - 1 : ℝ) * h = x - 2 * h by ring,
        show x + (-1 : ℝ) * h = x - h by ring, show x + (-1 + 1 : ℝ) * h = x by ring,
        show x + (0 - 1 : ℝ) * h = x - h by ring, show x + (0 : ℝ) * h = x by ring,
        show x + (0 + 1 : ℝ) * h = x + h by ring, show x + (1 - 1 : ℝ) * h = x by ring,
        show x + (1 : ℝ) * h = x + h by ring, show x + (1 + 1 : ℝ) * h = x + 2 * h by ring]; ring
  exact hS.norm_left.congr_left fun h ↦ by rw [Real.norm_eq_abs, wenoUD5Zeta_def]

/-- **Theorem 3.1, Part 1 (cell-average weights)**: for ANY `ContDiffAt ℝ 4 h_fn x`, `1 ≤ p`, and
`m ≤ 6 - 3 / p`, the cell-average WENO-UD5 weights satisfy `ω_k - d_k = O(h³)`. -/
theorem thm3_1_part1_weights_cellAvg {h_fn : ℝ → ℝ} {x : ℝ} (hh : ContDiffAt ℝ 4 h_fn x)
    {m : ℝ} {p : ℕ} (hp : 1 ≤ p) (hm : m ≤ 6 - 3 / (p : ℝ)) (k : Fin 3) :
    (fun h : ℝ ↦
        wenoUD5Weight (h ^ m) p (weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h) k -
          weno5LinearWeight k)
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) :=
  wenoUD5Weight_rpow_sub_linear_of_zeta_pow_six hp hm (wenoUD5Zeta_cellAvg_isBigO_pow_six hh) k

/-- **Theorem 3.1, Part 1b (fifth-order cell-average interface reconstruction with locally
Lipschitz leading coefficient)**: for `ContDiffAt ℝ 6 h_fn x`, `1 ≤ p`, and `m ≤ 6 - 3 / p`,
there exists `g : ℝ → ℝ` locally Lipschitz at `x` satisfying
`h_fn (x + h / 2) - recon = g (x + h / 2) * h⁵ + O(h⁶)`. -/
theorem thm3_1_part1_recon {h_fn : ℝ → ℝ} {x : ℝ} (hh : ContDiffAt ℝ 6 h_fn x)
    {m : ℝ} {p : ℕ} (hp : 1 ≤ p) (hm : m ≤ 6 - 3 / (p : ℝ)) :
    ∃ g : ℝ → ℝ, (∃ K : NNReal, ∃ r > 0, LipschitzOnWith K g (Metric.ball x r)) ∧
      (fun h : ℝ ↦
          h_fn (x + h / 2) -
            wenoUD5Recon (h ^ m) p (weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h) -
            g (x + h / 2) * h ^ 5)
        =O[𝓝[>] 0] (fun h ↦ h ^ 6) := by
  let g : ℝ → ℝ := fun y ↦ (1 / 60 : ℝ) * iteratedDeriv 5 h_fn y
  have hg_cd : ContDiffAt ℝ 1 g x :=
    contDiffAt_const.mul (contDiffAt_iteratedDeriv_of_contDiffAt 1 5 (by simpa using hh))
  obtain ⟨K, t, ht_mem, hlip⟩ := hg_cd.exists_lipschitzOnWith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp ht_mem
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
  have hh4 : ContDiffAt ℝ 4 h_fn x := hh.of_le (by norm_cast)
  have hlin := (weno5LinearFlux_cellAvg_taylor_shifted_isBigO hh).mono hmono
  have hcand : ∀ k : Fin 3,
      (fun h : ℝ ↦
        weno5FluxCand k (weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h) - h_fn (x + h / 2))
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) := fun k ↦ by
    have h4 := (weno5FluxCand_cellAvg_taylor_isBigO hh4 k).mono hmono
    let ck : ℝ := match k with | 0 => -(1 / 4 : ℝ) | 1 => 1 / 12 | 2 => -(1 / 12)
    have hadd := (h4.trans (isBigO_nhdsGT_pow_of_le (by omega : 3 ≤ 4))).add
      ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝[>] 0)).const_mul_left
        (ck * iteratedDeriv 3 h_fn x))
    refine hadd.congr_left fun h ↦ ?_; fin_cases k <;> dsimp only [ck] <;> ring
  have hdev : (fun h : ℝ ↦
      wenoUD5Recon (h ^ m) p (weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h) -
        weno5LinearFlux (weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h))
      =O[𝓝[>] 0] (fun h ↦ h ^ 6) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
        (fun h : ℝ ↦
          (wenoUD5Weight (h ^ m) p (weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h) k -
            weno5LinearWeight k) *
          (weno5FluxCand k (weno5Stencil (fun y ↦ weno5CellAvg h_fn y h) x h) - h_fn (x + h / 2)))
        =O[𝓝[>] 0] (fun h ↦ h ^ 6) := fun k _ ↦
      ((thm3_1_part1_weights_cellAvg hh4 hp hm k).mul (hcand k)).congr_right fun h ↦ by ring
    refine (isBigO_nhdsGT_sum_finset Finset.univ hterm).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with h h0
    rw [wenoUD5Recon_def]
    exact (weno5Recon_sub_linearFlux
      (sum_wenoUD5Weight_eq_one (Real.rpow_pos_of_pos h0 m) _) _ _).symm
  refine ⟨g, ⟨K, r, hr_pos, hlip.mono hr_sub⟩, ?_⟩
  exact (hlin.sub hdev).congr_left fun h ↦ by simp only [g]; ring

/-- **Theorem 3.1, Part 1c (global fifth-order conservative flux-difference accuracy at arbitrary
critical points)**: for ANY `ContDiffAt ℝ 6 f x`, `1 ≤ p`, and `m ≤ 6 - 3 / p`,
`(recon(x) - recon(x - h)) / h - f'(x) = O(h⁵)` as `h → 0⁺`. -/
theorem thm3_1_part1_flux_diff {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {m : ℝ} {p : ℕ} (hp : 1 ≤ p) (hm : m ≤ 6 - 3 / (p : ℝ)) :
    (fun h : ℝ ↦
        (wenoUD5Recon (h ^ m) p (weno5Stencil f x h) -
          wenoUD5Recon (h ^ m) p (weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[>] 0] (fun h ↦ h ^ 5) := by
  have hf4 : ContDiffAt ℝ 4 f x := hf.of_le (by norm_cast)
  have habs_w : ∀ (s : ℝ) (k : Fin 3),
      (fun h : ℝ ↦ wenoUD5Weight (|h| ^ m) p (weno5Stencil f (x + s * h) h) k - weno5LinearWeight k)
        =O[𝓝[≠] 0] (fun h ↦ h ^ 3) := fun s k ↦
    wenoUD5Weight_abs_rpow_sub_linear le_rfl hp hm
      ((wenoUD5Zeta_shift_isBigO_pow_six hf4 s).mono nhdsWithin_le_nhds) k
  have hsum : ∀ s : ℝ, ∀ᶠ h in 𝓝[≠] 0,
      ∑ k : Fin 3, wenoUD5Weight (|h| ^ m) p (weno5Stencil f (x + s * h) h) k = 1 := fun s ↦ by
    filter_upwards [self_mem_nhdsWithin] with h hne
    exact sum_wenoUD5Weight_eq_one (Real.rpow_pos_of_pos (abs_pos.mpr hne) m) _
  have hmain := weno5_sufficient_cond_cube hf
    (by simpa only [zero_mul, add_zero] using hsum 0)
    (by simpa only [neg_one_mul, ← sub_eq_add_neg] using hsum (-1))
    (fun k ↦ by simpa only [zero_mul, add_zero] using habs_w 0 k)
    (fun k ↦ by simpa only [neg_one_mul, ← sub_eq_add_neg] using habs_w (-1) k)
  refine (hmain.mono (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h h0; simp only [wenoUD5Recon_def, abs_of_pos h0]

end Theorem3_1Part1

/-! ### 4. Section 3.4 — Theorem 3.1, Part 2: Erratum Counterexample, Sharp Repair, and Jump -/

section Theorem3_1Part2

/-- Unit Heaviside step function `unitStepFn(y) = 0` for `y ≤ 0` and `1` for `y > 0`. -/
noncomputable def unitStepFn (y : ℝ) : ℝ := if y ≤ 0 then 0 else 1

theorem unitStepFn_def (y : ℝ) : unitStepFn y = if y ≤ 0 then 0 else 1 := rfl
lemma unitStepFn_of_le {y : ℝ} (hy : y ≤ 0) : unitStepFn y = 0 := by simp [unitStepFn_def, hy]
lemma unitStepFn_of_gt {y : ℝ} (hy : 0 < y) : unitStepFn y = 1 := by
  simp [unitStepFn_def, not_le.mpr hy]

private lemma integral_unitStepFn_nonpos {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    ∫ ξ in a..b, unitStepFn ξ = 0 := by
  rw [intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      (fun ξ hξ ↦ unitStepFn_of_le (hξ.2.trans hb)), MeasureTheory.integral_zero]

private lemma integral_unitStepFn_nonneg {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) :
    ∫ ξ in a..b, unitStepFn ξ = b - a := by
  rw [intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      (fun ξ hξ ↦ unitStepFn_of_gt (lt_of_le_of_lt ha hξ.1)),
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hab]

private lemma intervalIntegrable_unitStepFn (a b : ℝ) :
    IntervalIntegrable unitStepFn MeasureTheory.volume a b := by
  refine Monotone.intervalIntegrable fun x y hxy ↦ ?_
  by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0
  · rw [unitStepFn_of_le hx, unitStepFn_of_le hy]
  · rw [unitStepFn_of_le hx, unitStepFn_of_gt (lt_of_not_ge hy)]; exact zero_le_one
  · exact absurd (hxy.trans hy) hx
  · rw [unitStepFn_of_gt (lt_of_not_ge hx), unitStepFn_of_gt (lt_of_not_ge hy)]

private lemma weno5CellAvg_unitStepFn_of_le {y h : ℝ} (hh : 0 < h) (hy : y + h / 2 ≤ 0) :
    weno5CellAvg unitStepFn y h = 0 := by
  rw [weno5CellAvg_def, integral_unitStepFn_nonpos (by linarith) hy, mul_zero]

private lemma weno5CellAvg_unitStepFn_of_ge {y h : ℝ} (hh : 0 < h) (hy : 0 ≤ y - h / 2) :
    weno5CellAvg unitStepFn y h = 1 := by
  rw [weno5CellAvg_def, integral_unitStepFn_nonneg (by linarith) hy]; field_simp [hh.ne']; ring

private lemma weno5CellAvg_unitStepFn_zero {h : ℝ} (hh : 0 < h) :
    weno5CellAvg unitStepFn 0 h = 1 / 2 := by
  rw [weno5CellAvg_def, (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_unitStepFn (0 - h / 2) 0)
    (intervalIntegrable_unitStepFn 0 (0 + h / 2))).symm,
    integral_unitStepFn_nonpos (by linarith) le_rfl,
    integral_unitStepFn_nonneg (by linarith) le_rfl]; field_simp [hh.ne']; ring

/-- Exact cell-average stencil of `unitStepFn` centered at `-h` for every `h > 0`:
`weno5Stencil (fun y ↦ weno5CellAvg unitStepFn y h) (-h) h = ![0, 0, 0, 1 / 2, 1]`. -/
theorem weno5Stencil_cellAvg_unitStepFn {h : ℝ} (hh : 0 < h) :
    weno5Stencil (fun y ↦ weno5CellAvg unitStepFn y h) (-h) h = ![0, 0, 0, 1 / 2, 1] := by
  ext j; fin_cases j
  · exact weno5CellAvg_unitStepFn_of_le hh (by linarith)
  · exact weno5CellAvg_unitStepFn_of_le hh (by linarith)
  · exact weno5CellAvg_unitStepFn_of_le hh (by linarith)
  · simpa [weno5Stencil_three, neg_add_cancel] using weno5CellAvg_unitStepFn_zero hh
  · exact weno5CellAvg_unitStepFn_of_ge hh (by linarith)

private lemma unitStep_stencil_values :
    let v : Fin 5 → ℝ := ![0, 0, 0, 1 / 2, 1]
    wenoUD5Zeta v = 1 / 2 ∧
      weno5LocBeta 0 v = 0 ∧ weno5LocBeta 1 v = 3 / 8 ∧ weno5LocBeta 2 v = 1 / 4 ∧
      weno5FluxCand 0 v = 0 ∧ weno5FluxCand 1 v = 1 / 6 ∧ weno5FluxCand 2 v = 1 / 4 := by
  intro v; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wenoUD5Zeta_def]; simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
  · simp only [weno5LocBeta_zero, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
  · simp only [weno5LocBeta_one, v, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  · simp only [weno5LocBeta_two, v, Matrix.cons_val]; norm_num
  · simp only [weno5FluxCand_zero, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
  · simp only [weno5FluxCand_one, v, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  · simp only [weno5FluxCand_two, v, Matrix.cons_val]; norm_num

/-- **Counterexample to Theorem 3.1, Part 2 (`arXiv:1909.13023v1`)**:
for `m = 1` and `p = 2` (satisfying `0 < m` and `m ≤ 6 - 3 / p = 9 / 2`), on `unitStepFn` centered
at `x_i = -h` (interface `-h / 2 < 0` in the smooth left region, `S₀` completely smooth), WENO-UD5
decays only as `Θ(h²)` and does **not** satisfy `O(h³)`. -/
theorem erratum_thm3_1_part2_counterexample :
    ¬ ((fun h : ℝ ↦ unitStepFn (-h / 2) -
          wenoUD5Recon (h ^ (1 : ℝ)) 2
            (weno5Stencil (fun y ↦ weno5CellAvg unitStepFn y h) (-h) h))
        =O[𝓝[>] 0] (fun h ↦ h ^ 3)) := by
  intro hO; obtain ⟨hζ, hb0, hb1, hb2, hq0, hq1, hq2⟩ := unitStep_stencil_values
  let v : Fin 5 → ℝ := ![0, 0, 0, 1 / 2, 1]
  have hlower : ∀ h : ℝ, 0 < h → h ≤ 1 → (1 / 100 : ℝ) * h ^ 2 ≤
      |unitStepFn (-h / 2) - wenoUD5Recon (h ^ (1 : ℝ)) 2
        (weno5Stencil (fun y ↦ weno5CellAvg unitStepFn y h) (-h) h)| := fun h h0 h1 ↦ by
    rw [weno5Stencil_cellAvg_unitStepFn h0, unitStepFn_of_le (by linarith), zero_sub, abs_neg,
      Real.rpow_one]
    have hα0 : wenoUD5Alpha h 2 v 0 = (1 / 10 : ℝ) * (1 + 1 / (4 * h ^ 2)) := by
      rw [wenoUD5Alpha_def, weno5ZAlpha_def, weno5LinearWeight_zero, hζ, hb0, zero_add]
      field_simp [h0.ne']; ring
    have hα1_ge : (3 / 5 : ℝ) ≤ wenoUD5Alpha h 2 v 1 := by
      rw [wenoUD5Alpha_def, weno5ZAlpha_def, weno5LinearWeight_one]
      nlinarith [sq_nonneg (wenoUD5Zeta v / (weno5LocBeta 1 v + h))]
    have hα1_le : wenoUD5Alpha h 2 v 1 ≤ 3 := by
      rw [wenoUD5Alpha_def, weno5ZAlpha_def, weno5LinearWeight_one, hζ, hb1]
      have hf : (1 / 2 : ℝ) / (3 / 8 + h) ≤ 4 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
      nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (1 / 2) / (3 / 8 + h)) hf 2]
    have hα2_ge : (3 / 10 : ℝ) ≤ wenoUD5Alpha h 2 v 2 := by
      rw [wenoUD5Alpha_def, weno5ZAlpha_def, weno5LinearWeight_two]
      nlinarith [sq_nonneg (wenoUD5Zeta v / (weno5LocBeta 2 v + h))]
    have hα2_le : wenoUD5Alpha h 2 v 2 ≤ 3 := by
      rw [wenoUD5Alpha_def, weno5ZAlpha_def, weno5LinearWeight_two, hζ, hb2]
      have hf : (1 / 2 : ℝ) / (1 / 4 + h) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (1 / 2) / (1 / 4 + h)) hf 2]
    have hsum_pos : 0 < ∑ l : Fin 3, wenoUD5Alpha h 2 v l := by
      rw [Fin.sum_univ_three, hα0]; positivity
    have hsum_le : ∑ l : Fin 3, wenoUD5Alpha h 2 v l ≤ 7 / h ^ 2 := by
      rw [Fin.sum_univ_three, hα0]
      have hinv : (1 : ℝ) ≤ 1 / h ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos h0)]; nlinarith
      have h7 : (7 : ℝ) / h ^ 2 = 7 * (1 / h ^ 2) := by ring
      have h40 : (1 / 10 : ℝ) * (1 + 1 / (4 * h ^ 2)) = 1 / 10 + (1 / 40) * (1 / h ^ 2) := by ring
      linarith
    have hrec : wenoUD5Recon h 2 v =
        (wenoUD5Alpha h 2 v 1 * (1 / 6) + wenoUD5Alpha h 2 v 2 * (1 / 4)) /
          ∑ l : Fin 3, wenoUD5Alpha h 2 v l := by
      rw [wenoUD5Recon_def, weno5Recon_def, Fin.sum_univ_three]; simp only [wenoUD5Weight_eq_div]
      change wenoUD5Alpha h 2 v 0 / _ * weno5FluxCand 0 v +
        wenoUD5Alpha h 2 v 1 / _ * weno5FluxCand 1 v +
        wenoUD5Alpha h 2 v 2 / _ * weno5FluxCand 2 v = _
      rw [hq0, hq1, hq2]; ring
    have hrec_ge : (1 / 100 : ℝ) * h ^ 2 ≤ wenoUD5Recon h 2 v := by
      rw [hrec, le_div_iff₀ hsum_pos]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (1 / 100) * h ^ 2)
      have hsimp : (1 / 100 : ℝ) * h ^ 2 * (7 / h ^ 2) = 7 / 100 := by field_simp [h0.ne']
      linarith
    rw [abs_of_nonneg ((by positivity : (0 : ℝ) ≤ (1 / 100) * h ^ 2).trans hrec_ge)]; exact hrec_ge
  rw [Asymptotics.isBigO_iff] at hO; obtain ⟨C, hC⟩ := hO
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 / (100 * (|C| + 1)) := by
    have hpos : 0 < 1 / (100 * (|C| + 1)) := by positivity
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hpos),
      self_mem_nhdsWithin] with h hball h0
    have hlt : |h| < 1 / (100 * (|C| + 1)) := by simpa [Real.dist_eq] using hball
    rwa [abs_of_pos h0] at hlt
  obtain ⟨h, hh, ⟨h0, h1⟩, hlt⟩ := (hC.and (eventually_pos_and_lt_one.and hsmall)).exists
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos h0] at hh
  have hlt' : 100 * (|C| + 1) * h < 1 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 100 * (|C| + 1))] at hlt; linarith
  have hC_le : C * h ^ 3 ≤ (|C| + 1) * h * h ^ 2 := by
    have h2' := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C] : C ≤ |C| + 1)
      (pow_nonneg h0.le 3)
    linarith [show (|C| + 1) * h ^ 3 = (|C| + 1) * h * h ^ 2 by ring]
  have hstep3 := mul_lt_mul_of_pos_right (by linarith : (|C| + 1) * h < 1 / 100) (sq_pos_of_pos h0)
  linarith [(hlower h h0 h1.le).trans (hh.trans hC_le)]

/-- **Sharp Repaired Weight Bound for Theorem 3.1, Part 2**: when `3 / p ≤ m` and `3 ≤ 2 * p`
(in particular `3 / 2 ≤ m` for `p = 2`), every discontinuous substencil weight decays at least as
`O(h³)` with `ε = h^m`. -/
theorem thm3_1_part2_weights_repaired {v : ℝ → Fin 5 → ℝ} {m : ℝ} {p : ℕ} {D C : Fin 3}
    (hp : 3 ≤ 2 * p) (hm : 3 / (p : ℝ) ≤ m)
    (hC : (fun h ↦ weno5LocBeta C (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hD : ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta D (v h))
    (hZ : ∃ cZ > 0, ∀ᶠ h in 𝓝[>] 0, cZ ≤ wenoUD5Zeta (v h)) :
    (fun h : ℝ ↦ wenoUD5Weight (h ^ m) p (v h) D) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ^ m := by
    filter_upwards [self_mem_nhdsWithin] with h h0; exact Real.rpow_pos_of_pos h0 m
  have hC_min : (fun h : ℝ ↦ weno5LocBeta C (v h) + h ^ m) =O[𝓝[>] 0] (fun h ↦ h ^ (min 2 m)) := by
    have h2 : (fun h : ℝ ↦ h ^ 2) =O[𝓝[>] 0] (fun h ↦ h ^ (min 2 m)) :=
      (isBigO_nhdsGT_rpow_of_le (min_le_left 2 m)).congr_left fun h ↦ by norm_cast
    exact (hC.trans h2).add (isBigO_nhdsGT_rpow_of_le (min_le_right 2 m))
  have hw := wenoUD5_eno_weight_discontinuous_general (p := p) hε hC_min hD hZ
  have hexp : (3 : ℝ) ≤ min 2 m * (p : ℝ) := by
    rcases le_total 2 m with h2m | hm2
    · rw [min_eq_left h2m]; exact_mod_cast hp
    · rw [min_eq_right hm2]; exact (div_le_iff₀ hp_pos).mp hm
  refine hw.trans ((isBigO_nhdsGT_rpow_of_le hexp).congr' ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with h h0
    rw [← Real.rpow_natCast (h ^ min 2 m) p, ← Real.rpow_mul h0.le]
  · filter_upwards [self_mem_nhdsWithin] with h _; norm_cast

/-- **Sharp Repaired Statement of Theorem 3.1, Part 2**: adding `3 / p ≤ m` and `3 ≤ 2 * p`
(for `p = 2`: `3 / 2 ≤ m ≤ 9 / 2`, including `m = 2`) restores third-order ENO accuracy `O(h³)`. -/
theorem thm3_1_part2_repaired {K : Finset (Fin 3)} {h_true : ℝ → ℝ}
    {v : ℝ → Fin 5 → ℝ} {m : ℝ} {p : ℕ}
    (hK : K ≠ Finset.univ) (hp : 3 ≤ 2 * p) (hm : 3 / (p : ℝ) ≤ m)
    (hZ : ∃ cZ > 0, ∀ᶠ h in 𝓝[>] 0, cZ ≤ wenoUD5Zeta (v h))
    (hSmoothBeta : ∀ k ∉ K, (fun h ↦ weno5LocBeta k (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 2))
    (hSmoothErr : ∀ k ∉ K, (fun h ↦ h_true h - weno5FluxCand k (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 3))
    (hDiscBeta : ∀ k ∈ K, ∃ cD > 0, ∀ᶠ h in 𝓝[>] 0, cD ≤ weno5LocBeta k (v h))
    (hDiscErr : ∀ k ∈ K, (fun h ↦ h_true h - weno5FluxCand k (v h)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ))) :
    (fun h : ℝ ↦ h_true h - wenoUD5Recon (h ^ m) p (v h)) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  obtain ⟨C, hCK⟩ := exists_not_mem_of_ne_univ hK
  have hε : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ^ m := by
    filter_upwards [self_mem_nhdsWithin] with h h0; exact Real.rpow_pos_of_pos h0 m
  simp only [wenoUD5Recon_def]
  exact weno5Recon_discontinuous_err_add
    (hε.mono fun h he ↦ sum_wenoUD5Weight_eq_one he (v h))
    (fun k ↦ hε.mono fun h he ↦
      ⟨wenoUD5Weight_nonneg he (v h) k, (wenoUD5Weight_lt_one he (v h) k).le⟩)
    hSmoothErr
    (fun k hk ↦ thm3_1_part2_weights_repaired hp hm (hSmoothBeta C hCK) (hDiscBeta k hk) hZ)
    hDiscErr (Asymptotics.isBigO_refl _ _) (Asymptotics.isBigO_refl _ _)

private lemma weno5Stencil_cellAvg_single_jump {g : ℝ → ℝ} {x₀ J : ℝ}
    (hg : ContDiffAt ℝ 4 g x₀) :
    let f : ℝ → ℝ := fun y ↦ if y ≤ x₀ then g y else g y + J
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      weno5Stencil (fun y ↦ weno5CellAvg f y h) (x₀ - h) h =
        fun j ↦ weno5Stencil (fun y ↦ weno5CellAvg g y h) (x₀ - h) h j +
          J * (![0, 0, 0, 1 / 2, 1] : Fin 5 → ℝ) j := by
  intro f
  obtain ⟨s, hs_mem, hs_cd⟩ := (hg.contDiffOn (m := 4) (by norm_cast)) (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs_mem
  have hball : ∀ᶠ h : ℝ in 𝓝[>] 0, h < r / 4 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < r / 4)),
      self_mem_nhdsWithin] with h hb h0
    have hlt : |h| < r / 4 := by simpa [Real.dist_eq] using hb
    rwa [abs_of_pos h0] at hlt
  filter_upwards [self_mem_nhdsWithin, hball] with h h0 hlt
  have h0' : 0 < h := h0
  have hg_int : ∀ a b : ℝ, |a - x₀| < r → |b - x₀| < r →
      IntervalIntegrable g MeasureTheory.volume a b := fun a b ha hb ↦ by
    refine ((hs_cd.continuousOn).mono fun ξ hξ ↦ hr_sub ?_).intervalIntegrable
    rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt] at ha hb ⊢
    rcases le_total a b with hle | hle
    · rw [Set.uIcc_of_le hle] at hξ; constructor <;> linarith [hξ.1, hξ.2]
    · rw [Set.uIcc_of_ge hle] at hξ; constructor <;> linarith [hξ.1, hξ.2]
  have hf_eq : ∀ y : ℝ, f y = g y + J * unitStepFn (y - x₀) := fun y ↦ by
    simp only [f, unitStepFn_def]
    by_cases hy : y ≤ x₀
    · have hy' : y - x₀ ≤ 0 := by linarith
      simp [hy, hy']
    · have hy' : ¬ (y - x₀ ≤ 0) := by linarith
      simp [hy, hy']
  have habs_lt : ∀ a : ℝ, |a| ≤ 4 → |a * h| < r := fun a ha ↦ by
    rw [abs_mul, abs_of_pos h0']; nlinarith [abs_nonneg a]
  have hcell : ∀ c : ℝ, |c - 1 / 2| ≤ 4 → |c + 1 / 2| ≤ 4 →
      weno5CellAvg f (x₀ + c * h) h =
        weno5CellAvg g (x₀ + c * h) h + J * weno5CellAvg unitStepFn (c * h) h := fun c hm hp ↦ by
    rw [weno5CellAvg_def, weno5CellAvg_def, weno5CellAvg_def]
    have ha : |x₀ + c * h - h / 2 - x₀| < r := by
      rw [show x₀ + c * h - h / 2 - x₀ = (c - 1 / 2) * h by ring]; exact habs_lt _ hm
    have hb : |x₀ + c * h + h / 2 - x₀| < r := by
      rw [show x₀ + c * h + h / 2 - x₀ = (c + 1 / 2) * h by ring]; exact habs_lt _ hp
    have hstep_int : IntervalIntegrable (fun ξ ↦ J * unitStepFn (ξ - x₀))
        MeasureTheory.volume (x₀ + c * h - h / 2) (x₀ + c * h + h / 2) := by
      simpa only [sub_add_cancel] using
        ((intervalIntegrable_unitStepFn (x₀ + c * h - h / 2 - x₀)
          (x₀ + c * h + h / 2 - x₀)).comp_sub_right x₀).const_mul J
    rw [show (fun ξ ↦ f ξ) = fun ξ ↦ g ξ + J * unitStepFn (ξ - x₀) from funext hf_eq,
      intervalIntegral.integral_add (hg_int _ _ ha hb) hstep_int,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (f := unitStepFn) x₀,
      show x₀ + c * h - h / 2 - x₀ = c * h - h / 2 by ring,
      show x₀ + c * h + h / 2 - x₀ = c * h + h / 2 by ring]; ring
  ext j; fin_cases j
  · have hc := hcell (-3) (by norm_num) (by norm_num)
    simp only [Fin.zero_eta, weno5Stencil_zero, Matrix.cons_val_zero]
    rw [show x₀ - h - 2 * h = x₀ + (-3 : ℝ) * h by ring, hc,
      weno5CellAvg_unitStepFn_of_le h0' (by linarith)]
  · have hc := hcell (-2) (by norm_num) (by norm_num)
    simp only [Fin.mk_one, weno5Stencil_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show x₀ - h - h = x₀ + (-2 : ℝ) * h by ring, hc,
      weno5CellAvg_unitStepFn_of_le h0' (by linarith)]
  · have hc := hcell (-1) (by norm_num) (by norm_num)
    simp only [Fin.reduceFinMk, weno5Stencil_two, Matrix.cons_val]
    rw [show x₀ - h = x₀ + (-1 : ℝ) * h by ring, hc,
      weno5CellAvg_unitStepFn_of_le h0' (by linarith)]
  · have hc := hcell 0 (by norm_num) (by norm_num)
    simp only [Fin.reduceFinMk, weno5Stencil_three, Matrix.cons_val]
    rw [show x₀ - h + h = x₀ + (0 : ℝ) * h by ring, hc, zero_mul,
      weno5CellAvg_unitStepFn_zero h0']
  · have hc := hcell 1 (by norm_num) (by norm_num)
    simp only [Fin.reduceFinMk, weno5Stencil_four, Matrix.cons_val]
    rw [show x₀ - h + 2 * h = x₀ + (1 : ℝ) * h by ring, hc,
      weno5CellAvg_unitStepFn_of_ge h0' (by linarith)]

private lemma cellAvg_sub_isBigO_pow_one {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ContDiffAt ℝ 4 g x₀) (c : ℝ) :
    (fun h : ℝ ↦ weno5CellAvg g (x₀ + c * h) h - g x₀) =O[𝓝[>] 0] (fun h ↦ h ^ 1) := by
  have h1 := ((taylor_cellAvg_isBigO hg c).mono (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).trans
    (isBigO_nhdsGT_pow_of_le (by omega : 1 ≤ 4))
  have h2 := ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 1) (𝓝[>] 0)).const_mul_left
    (iteratedDeriv 1 g x₀ * c)).add
    (((isBigO_nhdsGT_pow_of_le (by omega : 1 ≤ 2)).const_mul_left
      ((iteratedDeriv 2 g x₀ / 6) * ((c + 1 / 2) ^ 3 - (c - 1 / 2) ^ 3))).add
    ((isBigO_nhdsGT_pow_of_le (by omega : 1 ≤ 3)).const_mul_left
      ((iteratedDeriv 3 g x₀ / 24) * ((c + 1 / 2) ^ 4 - (c - 1 / 2) ^ 4))))
  refine (h1.add h2).congr_left fun h ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, Nat.factorial, Nat.cast_mul, Nat.cast_one, pow_zero, pow_one]; ring

/-- **Concrete Single-Jump Theorem (first-principles verification of Theorem 3.1, Part 2)**:
for ANY `ContDiffAt ℝ 4 g x₀` and nonzero jump `J ≠ 0`, setting `f(y) = g(y) + J · 1_{y > x₀}`,
on the stencil centered at `x₀ - h` (interface `x₀ - h / 2 < x₀` in the left smooth region,
`S₀` smooth, `S₁, S₂` crossing the jump at `x₀`), WENO-UD5 with `p = 2` and `3 / 2 ≤ m`
(in particular `3 / 2 ≤ m ≤ 9 / 2`) achieves exact third-order ENO accuracy `O(h³)` with **no**
abstract indicator assumptions. -/
theorem thm3_1_part2_single_jump {g : ℝ → ℝ} {x₀ J m : ℝ}
    (hg : ContDiffAt ℝ 4 g x₀) (hJ : J ≠ 0) (hm_lo : 3 / 2 ≤ m) :
    let f : ℝ → ℝ := fun y ↦ if y ≤ x₀ then g y else g y + J
    (fun h : ℝ ↦ f (x₀ - h / 2) -
        wenoUD5Recon (h ^ m) 2 (weno5Stencil (fun y ↦ weno5CellAvg f y h) (x₀ - h) h))
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  intro f
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
  have hdecomp := weno5Stencil_cellAvg_single_jump (J := J) hg
  let vg : ℝ → Fin 5 → ℝ := fun h ↦ weno5Stencil (fun y ↦ weno5CellAvg g y h) (x₀ - h) h
  let vf : ℝ → Fin 5 → ℝ := fun h ↦ weno5Stencil (fun y ↦ weno5CellAvg f y h) (x₀ - h) h
  have htay : ∀ c : ℝ,
      (fun h : ℝ ↦ weno5CellAvg g (x₀ + c * h) h -
        ∑ k ∈ Finset.range 4, (iteratedDeriv k g x₀ / ((k + 1).factorial : ℝ)) *
          ((c + 1 / 2) ^ (k + 1) - (c - 1 / 2) ^ (k + 1)) * h ^ k)
      =O[𝓝[>] 0] (fun h ↦ h ^ 4) := fun c ↦ (taylor_cellAvg_isBigO hg c).mono hmono
  have hvg_tend : ∀ j : Fin 5, Tendsto (fun h ↦ vg h j) (𝓝[>] 0) (𝓝 (g x₀)) := fun j ↦ by
    have h0 : Tendsto (fun h : ℝ ↦ h ^ 1) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 1).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hcoeff : ∀ c : ℝ, Tendsto (fun h ↦ weno5CellAvg g (x₀ + c * h) h) (𝓝[>] 0) (𝓝 (g x₀)) :=
      fun c ↦ by
        simpa only [sub_add_cancel, zero_add] using
          ((cellAvg_sub_isBigO_pow_one hg c).trans_tendsto h0).add (tendsto_const_nhds (x := g x₀))
    fin_cases j
    · simpa [vg, show ∀ h : ℝ, x₀ - h - 2 * h = x₀ + (-3) * h by intro h; ring] using hcoeff (-3)
    · simpa [vg, show ∀ h : ℝ, x₀ - h - h = x₀ + (-2) * h by intro h; ring] using hcoeff (-2)
    · simpa [vg, show ∀ h : ℝ, x₀ - h = x₀ + (-1) * h by intro h; ring] using hcoeff (-1)
    · simpa [vg, show ∀ h : ℝ, x₀ - h + h = x₀ + (0 : ℝ) * h by intro h; ring] using hcoeff 0
    · simpa [vg, show ∀ h : ℝ, x₀ - h + 2 * h = x₀ + (1 : ℝ) * h by intro h; ring] using hcoeff 1
  have hvf_tend : ∀ j : Fin 5, Tendsto (fun h ↦ vf h j) (𝓝[>] 0)
      (𝓝 (g x₀ + J * (![0, 0, 0, 1 / 2, 1] : Fin 5 → ℝ) j)) := fun j ↦
    ((hvg_tend j).add tendsto_const_nhds).congr' (hdecomp.mono fun h hh ↦ (congrFun hh j).symm)
  have hJsq : 0 < J ^ 2 := sq_pos_of_ne_zero hJ
  have hZ_tend : Tendsto (fun h ↦ wenoUD5Zeta (vf h)) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * J ^ 2)) := by
    have hlim : |((g x₀ + J * 0) - 2 * (g x₀ + J * 0) + (g x₀ + J * 0)) ^ 2 -
        2 * ((g x₀ + J * 0) - 2 * (g x₀ + J * 0) + (g x₀ + J * (1 / 2))) ^ 2 +
        ((g x₀ + J * 0) - 2 * (g x₀ + J * (1 / 2)) + (g x₀ + J * 1)) ^ 2| = (1 / 2 : ℝ) * J ^ 2 :=
      by rw [show ((g x₀ + J * 0) - 2 * (g x₀ + J * 0) + (g x₀ + J * 0)) ^ 2 -
          2 * ((g x₀ + J * 0) - 2 * (g x₀ + J * 0) + (g x₀ + J * (1 / 2))) ^ 2 +
          ((g x₀ + J * 0) - 2 * (g x₀ + J * (1 / 2)) + (g x₀ + J * 1)) ^ 2 =
          -((1 / 2 : ℝ) * J ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
    rw [← hlim]; simp_rw [wenoUD5Zeta_def]
    exact ((((((hvf_tend 0).sub ((hvf_tend 1).const_mul 2)).add (hvf_tend 2)).pow 2).sub
      (((((hvf_tend 1).sub ((hvf_tend 2).const_mul 2)).add (hvf_tend 3)).pow 2).const_mul 2)).add
      ((((hvf_tend 2).sub ((hvf_tend 3).const_mul 2)).add (hvf_tend 4)).pow 2)).abs
  have hB1_tend : Tendsto (fun h ↦ weno5LocBeta 1 (vf h)) (𝓝[>] 0) (𝓝 ((3 / 8 : ℝ) * J ^ 2)) := by
    have hlim : (1 / 2 : ℝ) * (((g x₀ + J * 0) - (g x₀ + J * 0)) ^ 2 +
        ((g x₀ + J * (1 / 2)) - (g x₀ + J * 0)) ^ 2) +
        ((g x₀ + J * 0) - 2 * (g x₀ + J * 0) + (g x₀ + J * (1 / 2))) ^ 2 =
        (3 / 8 : ℝ) * J ^ 2 := by ring
    rw [← hlim]; simp_rw [weno5LocBeta_one]
    exact (((((hvf_tend 2).sub (hvf_tend 1)).pow 2).add
      (((hvf_tend 3).sub (hvf_tend 2)).pow 2)).const_mul (1 / 2)).add
      ((((hvf_tend 1).sub ((hvf_tend 2).const_mul 2)).add (hvf_tend 3)).pow 2)
  have hB2_tend : Tendsto (fun h ↦ weno5LocBeta 2 (vf h)) (𝓝[>] 0) (𝓝 ((1 / 4 : ℝ) * J ^ 2)) := by
    have hlim : (1 / 2 : ℝ) * (((g x₀ + J * (1 / 2)) - (g x₀ + J * 0)) ^ 2 +
        ((g x₀ + J * 1) - (g x₀ + J * (1 / 2))) ^ 2) +
        ((g x₀ + J * 1) - 2 * (g x₀ + J * (1 / 2)) + (g x₀ + J * 0)) ^ 2 =
        (1 / 4 : ℝ) * J ^ 2 := by ring
    rw [← hlim]; simp_rw [weno5LocBeta_two]
    exact (((((hvf_tend 3).sub (hvf_tend 2)).pow 2).add
      (((hvf_tend 4).sub (hvf_tend 3)).pow 2)).const_mul (1 / 2)).add
      ((((hvf_tend 4).sub ((hvf_tend 3).const_mul 2)).add (hvf_tend 2)).pow 2)
  have hB0_O : (fun h ↦ weno5LocBeta 0 (vf h)) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
    have hdiff : ∀ c : ℝ,
        (fun h ↦ weno5CellAvg g (x₀ + (c + 1) * h) h - weno5CellAvg g (x₀ + c * h) h)
        =O[𝓝[>] 0] (fun h ↦ h ^ 1) := fun c ↦
      ((cellAvg_sub_isBigO_pow_one hg (c + 1)).sub
        (cellAvg_sub_isBigO_pow_one hg c)).congr_left fun h ↦ by ring
    have hd1 := ((hdiff (-3)).pow 2).congr_right fun h ↦ show (h ^ 1) ^ 2 = h ^ 2 by ring
    have hd2 := ((hdiff (-2)).pow 2).congr_right fun h ↦ show (h ^ 1) ^ 2 = h ^ 2 by ring
    have hd2nd := (((hdiff (-2)).sub (hdiff (-3))).pow 2).congr_right
      fun h ↦ show (h ^ 1) ^ 2 = h ^ 2 by ring
    refine (((hd1.add hd2).const_mul_left (1 / 2 : ℝ)).add hd2nd).congr' ?_ EventuallyEq.rfl
    filter_upwards [hdecomp] with h hh
    have h0' := congrFun hh 0; have h1' := congrFun hh 1; have h2' := congrFun hh 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      add_zero] at h0' h1' h2'
    dsimp only [vf]; rw [weno5LocBeta_zero, h0', h1', h2']
    simp only [weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two,
      show x₀ + (-3 : ℝ) * h = x₀ - h - 2 * h by ring,
      show x₀ + (-3 + 1 : ℝ) * h = x₀ - h - h by ring,
      show x₀ + (-2 : ℝ) * h = x₀ - h - h by ring,
      show x₀ + (-2 + 1 : ℝ) * h = x₀ - h by ring]; ring
  have hErr0 : (fun h ↦ f (x₀ - h / 2) - weno5FluxCand 0 (vf h)) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
    have hshift := (taylor_shift_isBigO hg (-1 / 2)).mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have h4 : (fun h ↦ g (x₀ - h / 2) - weno5FluxCand 0 (vg h) -
        (1 / 4 : ℝ) * iteratedDeriv 3 g x₀ * h ^ 3) =O[𝓝[>] 0] (fun h ↦ h ^ 4) := by
      refine (hshift.sub (((((htay (-3)).const_mul_left (2 / 6 : ℝ)).add
        ((htay (-2)).const_mul_left (-7 / 6 : ℝ))).add
        ((htay (-1)).const_mul_left (11 / 6 : ℝ))))).congr_left fun h ↦ ?_
      simp only [vg, weno5FluxCand_zero, weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
        Nat.cast_mul, Nat.cast_one, show x₀ + (-1 / 2 : ℝ) * h = x₀ - h / 2 by ring,
        show x₀ + (-3 : ℝ) * h = x₀ - h - 2 * h by ring,
        show x₀ + (-2 : ℝ) * h = x₀ - h - h by ring,
        show x₀ + (-1 : ℝ) * h = x₀ - h by ring]; ring
    have h3 : (fun h ↦ g (x₀ - h / 2) - weno5FluxCand 0 (vg h)) =O[𝓝[>] 0] (fun h ↦ h ^ 3) :=
      ((h4.trans (isBigO_nhdsGT_pow_of_le (by omega : 3 ≤ 4))).add
        ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝[>] 0)).const_mul_left
          ((1 / 4 : ℝ) * iteratedDeriv 3 g x₀))).congr_left fun h ↦ by ring
    refine h3.congr' ?_ EventuallyEq.rfl
    filter_upwards [hdecomp, self_mem_nhdsWithin] with h hh h0
    have h0' := congrFun hh 0; have h1' := congrFun hh 1; have h2' := congrFun hh 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      add_zero] at h0' h1' h2'
    have hle : x₀ - h / 2 ≤ x₀ := by linarith [Set.mem_Ioi.mp h0]
    have hfval : f (x₀ - h / 2) = g (x₀ - h / 2) := by simp [f, hle]
    dsimp only [vg, vf]; rw [hfval, weno5FluxCand_zero, weno5FluxCand_zero, h0', h1', h2']
  have hDiscErr : ∀ k ∈ ({1, 2} : Finset (Fin 3)),
      (fun h ↦ f (x₀ - h / 2) - weno5FluxCand k (vf h)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    intro k hk
    have hf_tend : Tendsto (fun h : ℝ ↦ f (x₀ - h / 2)) (𝓝[>] 0) (𝓝 (g x₀)) := by
      have hsub : Tendsto (fun h : ℝ ↦ x₀ - h / 2) (𝓝 (0 : ℝ)) (𝓝 (x₀ - 0 / 2)) :=
        tendsto_const_nhds.sub ((continuous_id.tendsto 0).div_const 2)
      have hlin : Tendsto (fun h : ℝ ↦ x₀ - h / 2) (𝓝[>] 0) (𝓝 x₀) := by
        simpa only [zero_div, sub_zero] using
          hsub.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      refine (hg.continuousAt.tendsto.comp hlin).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h h0
      have hle : x₀ - h / 2 ≤ x₀ := by linarith [Set.mem_Ioi.mp h0]
      simp [f, hle]
    have hq_tend : ∃ L : ℝ, Tendsto (fun h ↦ weno5FluxCand k (vf h)) (𝓝[>] 0) (𝓝 L) := by
      fin_cases k
      · exact absurd hk (by decide)
      · exact ⟨((-(g x₀ + J * 0) + 5 * (g x₀ + J * 0) + 2 * (g x₀ + J * (1 / 2))) / 6),
          ((((hvf_tend 1).neg.add ((hvf_tend 2).const_mul 5)).add
            ((hvf_tend 3).const_mul 2)).div_const 6)⟩
      · exact ⟨((2 * (g x₀ + J * 0) + 5 * (g x₀ + J * (1 / 2)) - (g x₀ + J * 1)) / 6),
          (((((hvf_tend 2).const_mul 2).add ((hvf_tend 3).const_mul 5)).sub
            (hvf_tend 4)).div_const 6)⟩
    obtain ⟨L, hL⟩ := hq_tend; exact (hf_tend.sub hL).isBigO_one ℝ
  refine thm3_1_part2_repaired (K := ({1, 2} : Finset (Fin 3))) (p := 2) (by decide) (by omega)
    (by norm_num; linarith) ?_ ?_ ?_ ?_ hDiscErr
  · exact ⟨(1 / 4 : ℝ) * J ^ 2, by positivity,
      hZ_tend.eventually (Ici_mem_nhds (by linarith : (1 / 4 : ℝ) * J ^ 2 < (1 / 2) * J ^ 2))⟩
  · intro k hk; have hk0 : k = 0 := by fin_cases k <;> simp at hk ⊢
    rw [hk0]; exact hB0_O
  · intro k hk; have hk0 : k = 0 := by fin_cases k <;> simp at hk ⊢
    rw [hk0]; exact hErr0
  · intro k hk; fin_cases k
    · exact absurd hk (by decide)
    · exact ⟨(3 / 16 : ℝ) * J ^ 2, by positivity,
        hB1_tend.eventually (Ici_mem_nhds (by linarith : (3 / 16 : ℝ) * J ^ 2 < (3 / 8) * J ^ 2))⟩
    · exact ⟨(1 / 8 : ℝ) * J ^ 2, by positivity,
        hB2_tend.eventually (Ici_mem_nhds (by linarith : (1 / 8 : ℝ) * J ^ 2 < (1 / 4) * J ^ 2))⟩

end Theorem3_1Part2

/-! ### 5. Concrete Intended-Domain Instantiations on Benchmark Profiles -/

section BenchmarkInstantiations

/-- **Section 3.2, Case 1 (`sin(π x)`)**: WENO-UD5 with `ε = h²`, `p = 2` achieves fifth-order
conservative flux-difference accuracy at every `x : ℝ`. -/
theorem wenoUD5_case1_fifth_order (x : ℝ) :
    (fun h : ℝ ↦
        (wenoUD5Recon (h ^ (2 : ℝ)) 2 (weno5Stencil advectionInitCase1 x h) -
          wenoUD5Recon (h ^ (2 : ℝ)) 2 (weno5Stencil advectionInitCase1 (x - h) h)) / h -
          deriv advectionInitCase1 x)
      =O[𝓝[>] 0] (fun h ↦ h ^ 5) :=
  thm3_1_part1_flux_diff (contDiff_advectionInitCase1.of_le (by simp)).contDiffAt
    (by omega) (by norm_num)

/-- **Section 3.2, Case 2 (`sin(π x - sin(π x) / π)`)**: at the genuine first-order critical point
`x₀ ∈ [-1, 1]` (`u₀'(x₀) = 0`, `u₀''(x₀) ≠ 0`, `u₀'''(x₀) ≠ 0`), WENO-UD5 achieves fifth-order
conservative flux-difference accuracy both with `ε = 0, p = 2` and with `ε = h², p = 2`. -/
theorem wenoUD5_case2_critical_point_fifth_order :
    ∃ x₀ ∈ Set.Icc (-1 : ℝ) 1,
      deriv advectionInitCase2 x₀ = 0 ∧
      iteratedDeriv 2 advectionInitCase2 x₀ ≠ 0 ∧
      ((fun h : ℝ ↦
          (wenoUD5Recon 0 2 (weno5Stencil advectionInitCase2 x₀ h) -
            wenoUD5Recon 0 2 (weno5Stencil advectionInitCase2 (x₀ - h) h)) / h)
        =O[𝓝[≠] 0] (fun h ↦ h ^ 5)) ∧
      ((fun h : ℝ ↦
          (wenoUD5Recon (h ^ (2 : ℝ)) 2 (weno5Stencil advectionInitCase2 x₀ h) -
            wenoUD5Recon (h ^ (2 : ℝ)) 2 (weno5Stencil advectionInitCase2 (x₀ - h) h)) / h)
        =O[𝓝[>] 0] (fun h ↦ h ^ 5)) := by
  obtain ⟨x₀, hx₀, hd1, hd2, _⟩ := exists_firstOrderCriticalPoint_advectionInitCase2
  have hcd : ContDiffAt ℝ 6 advectionInitCase2 x₀ :=
    (contDiff_advectionInitCase2.of_le (by simp)).contDiffAt
  refine ⟨x₀, hx₀, hd1, hd2, wenoUD5_crit1_p2_fifth_order hcd hd1 hd2, ?_⟩
  simpa only [hd1, sub_zero] using
    thm3_1_part1_flux_diff hcd (m := 2) (p := 2) (by omega) (by norm_num)

/-- **Section 3.4 (`sin³(π x)`)**: at the genuine second-order critical point `x = 0`
(`u₀'(0) = u₀''(0) = 0`, `u₀'''(0) = 6 π³ ≠ 0`), WENO-UD5 with `ε = h², p = 2` achieves
fifth-order conservative flux-difference accuracy (`O(h⁵)`). -/
theorem wenoUD5_sinCube_critical_point_fifth_order :
    (fun h : ℝ ↦
        (wenoUD5Recon (h ^ (2 : ℝ)) 2 (weno5Stencil advectionInitSinCube 0 h) -
          wenoUD5Recon (h ^ (2 : ℝ)) 2 (weno5Stencil advectionInitSinCube (0 - h) h)) / h)
      =O[𝓝[>] 0] (fun h ↦ h ^ 5) := by
  have hcd : ContDiffAt ℝ 6 advectionInitSinCube 0 :=
    (contDiff_advectionInitSinCube.of_le (by simp)).contDiffAt
  simpa only [deriv_advectionInitSinCube_zero, sub_zero] using
    thm3_1_part1_flux_diff hcd (m := 2) (p := 2) (by omega) (by norm_num)

/-- **Section 3.3 (`discontinuousTestFn`)**: near the unit jump discontinuity at `x₀ = 1 / 2`,
WENO-UD5 with `ε = h², p = 2` achieves exact third-order ENO reconstruction accuracy (`O(h³)`). -/
theorem wenoUD5_discontinuousTestFn_third_order :
    (fun h : ℝ ↦ discontinuousTestFn (1 / 2 - h / 2) -
        wenoUD5Recon (h ^ (2 : ℝ)) 2
          (weno5Stencil (fun y ↦ weno5CellAvg discontinuousTestFn y h) (1 / 2 - h) h))
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  have hsmooth : ContDiff ℝ ⊤ (fun y : ℝ ↦ y ^ 3 + Real.cos y) :=
    (contDiff_id.pow 3).add Real.contDiff_cos
  have hg : ContDiffAt ℝ 4 (fun y : ℝ ↦ y ^ 3 + Real.cos y) (1 / 2) :=
    (hsmooth.of_le (by simp)).contDiffAt
  rw [show discontinuousTestFn =
      fun y : ℝ ↦ if y ≤ 1 / 2 then y ^ 3 + Real.cos y else y ^ 3 + Real.cos y + 1 from
    funext discontinuousTestFn_def]
  exact thm3_1_part2_single_jump hg one_ne_zero (by norm_num)

end BenchmarkInstantiations

end Papers.arxiv_1909_13023

end
