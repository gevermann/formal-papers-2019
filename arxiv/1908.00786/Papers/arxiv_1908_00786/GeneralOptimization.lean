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
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_1908_00786.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.Compact

/-!
# General-Case Caching Optimization via Gradient Projection and Two-Dimensional Grid Search

Weighted parameterization, concave subproblem reformulation, feasible search-interval bounds,
orthogonal gradient-projection geometry, exact box-constrained line search, two-dimensional grid
evaluation, and per-step floating-point operation counts for general multi-group D2D-assisted
content caching networks under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_00786.generalActiveRatio`, `Papers.arxiv_1908_00786.generalPhiTerm`,
  `Papers.arxiv_1908_00786.generalSubObj`,
  `Papers.arxiv_1908_00786.totalOffloadingGain_eq_generalSubObj`,
  `Papers.arxiv_1908_00786.generalHessianMatrix_negDef`,
  `Papers.arxiv_1908_00786.concaveOn_generalSubObj`.
- `Papers.arxiv_1908_00786.yLowerBound`, `Papers.arxiv_1908_00786.yUpperBound`,
  `Papers.arxiv_1908_00786.weightedCacheDensity_mem_yBounds`.
- `Papers.arxiv_1908_00786.constraintMatrix`, `Papers.arxiv_1908_00786.projMatrix`,
  `Papers.arxiv_1908_00786.maxStepSize`, `Papers.arxiv_1908_00786.gradProjStep`,
  `Papers.arxiv_1908_00786.alg1Grid`, `Papers.arxiv_1908_00786.gradProj_flop_count_eq`,
  `Papers.arxiv_1908_00786.errata_P3_missing_ur_factor_counterexample`,
  `Papers.arxiv_1908_00786.errata_alg0_yGrid_missing_offset_counterexample`.

## Source correspondence

Formalizes Section IV-B from `arXiv:1908.00786v1` (`2018_07_18_TMC_Version.tex`, lines 608–715):
Subproblem `𝒫3` (Eqs. (47)–(49)), gradient projection (Eqs. (50)–(52)), outer search objective
(Eq. (53)), feasible `y`-bounds (Eqs. (54)–(55)), Algorithm 1 (lines 681–699), and flop
complexity (line 706).

## Formalization notes

Compiling counterexamples document two Section IV-B discrepancies: Eq. (53) (line 670) omits the
outer `(λ_0 - x̄)` factor from the two-dimensional objective
(`errata_P3_missing_ur_factor_counterexample`), and Algorithm 1 line 686 omits the `y_d(x̄)` offset
on grid points `k δ_y` (`errata_alg0_yGrid_missing_offset_counterexample`). Strict negative
definiteness of the Hessian requires `x̄ < λ_0` (`ρ_m > 0`), and invertibility of `N Nᵀ` in
Eq. (51) requires non-uniform trust biases (`∃ m₁ m₂, B_{m₁} ≠ B_{m₂}`). The flop-count sum on
line 706 evaluates to `2 M^2 + 96 M + 16/3 ≤ 3 M^2 + 192 M` for every `M ≥ 1`. See `README.md`
(`## Formalization Notes`).
-/

namespace Papers.arxiv_1908_00786

open MeasureTheory Set Matrix

public section

/-! ### 1. Weighted Parameterization and Subproblem Objective -/

/-- Active transmitter ratio `ρ_m` in group `m` under fixed aggregate densities `x̄` and `ȳ`. -/
noncomputable def generalActiveRatio {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (m : Fin M) : ℝ :=
  let vm := P.biasWeight m
  let Em := 1 - Real.exp (-Real.pi * P.maxDist ^ 2 * (ybar / vm))
  let u := P.totalUserDensity - xbar
  1 - (1 + vm * u / ((7 / 2 : ℝ) * ybar) * Em) ^ (-(7 / 2 : ℝ)) *
    (TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
        ((u + (7 / 2 : ℝ) * ybar / (vm * Em)) * Real.pi * P.maxDist ^ 2) /
      TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
        (((7 / 2 : ℝ) * ybar / (vm * Em)) * Real.pi * P.maxDist ^ 2))

theorem generalActiveRatio_def {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (m : Fin M) :
    generalActiveRatio P xbar ybar m =
      let vm := P.biasWeight m
      let Em := 1 - Real.exp (-Real.pi * P.maxDist ^ 2 * (ybar / vm))
      let u := P.totalUserDensity - xbar
      1 - (1 + vm * u / ((7 / 2 : ℝ) * ybar) * Em) ^ (-(7 / 2 : ℝ)) *
        (TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
            ((u + (7 / 2 : ℝ) * ybar / (vm * Em)) * Real.pi * P.maxDist ^ 2) /
          TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
            (((7 / 2 : ℝ) * ybar / (vm * Em)) * Real.pi * P.maxDist ^ 2)) := by
  rw [generalActiveRatio]

/-- Interference exponent `φ_m(c_m)` in group `m` under fixed aggregate densities `x̄` and `ȳ`. -/
noncomputable def generalPhiTerm {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (m : Fin M)
    (cm : ℝ) : ℝ :=
  Real.pi * P.maxDist ^ 2 * (ybar / P.biasWeight m +
    P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp +
    generalActiveRatio P xbar ybar m * cm * thetaI P.sirThreshold P.pathLossExp)

theorem generalPhiTerm_def {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (m : Fin M) (cm : ℝ) :
    generalPhiTerm P xbar ybar m cm = Real.pi * P.maxDist ^ 2 * (ybar / P.biasWeight m +
      P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp +
      generalActiveRatio P xbar ybar m * cm * thetaI P.sirThreshold P.pathLossExp) := by
  rw [generalPhiTerm]

/-- Separable objective function `ℱ(c | x̄, ȳ) = ∑_m c_m f(φ_m(c_m))` of the convex subproblem. -/
noncomputable def generalSubObj {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (c : Fin M → ℝ) : ℝ :=
  ∑ m, c m * successKernel (generalPhiTerm P xbar ybar m (c m))

theorem generalSubObj_def {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (c : Fin M → ℝ) :
    generalSubObj P xbar ybar c =
      ∑ m, c m * successKernel (generalPhiTerm P xbar ybar m (c m)) := by rw [generalSubObj]

private lemma expFactor_pos {M : ℕ} (P : SystemParams M) {ybar : ℝ} (hy : 0 < ybar) (m : Fin M) :
    0 < 1 - Real.exp (-Real.pi * P.maxDist ^ 2 * (ybar / P.biasWeight m)) := by
  have h1 := mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos))
    (div_pos hy (P.biasWeight_pos m))
  linarith [Real.exp_lt_one_iff.2 (by linarith :
    -Real.pi * P.maxDist ^ 2 * (ybar / P.biasWeight m) < 0)]

/-- Agreement of `P.activeRatio c m` and `P.phiTerm c m` with their parameterized forms. -/
theorem activeRatio_and_phiTerm_eq_general {M : ℕ} (P : SystemParams M) {c : Fin M → ℝ}
    {xbar ybar : ℝ} {m : Fin M} (hcm : 0 < c m) (hy_pos : 0 < ybar)
    (hx : ∑ k, c k = xbar) (hy : ∑ k, P.biasWeight k * c k = ybar) :
    P.activeRatio c m = generalActiveRatio P xbar ybar m ∧
      P.phiTerm c m = generalPhiTerm P xbar ybar m (c m) := by
  have hur : ∑ k, (P.userDensity k - c k) = P.totalUserDensity - xbar := by
    rw [Finset.sum_sub_distrib, P.totalUserDensity_def, hx]
  set Em := 1 - Real.exp (-Real.pi * P.maxDist ^ 2 * (ybar / P.biasWeight m))
  have hpm_eq : P.assocProb c m = (P.biasWeight m * c m / ybar) * Em := by
    rw [P.assocProb_def, P.weightedCacheDensity_def, hy]; dsimp only [Em]
    have hexp : -Real.pi * (P.biasWeight m)⁻¹ * ybar * P.maxDist ^ 2 =
        -Real.pi * P.maxDist ^ 2 * (ybar / P.biasWeight m) := by ring
    rw [hexp]
  have hv_ne := (P.biasWeight_pos m).ne'; have hEm_ne := (expFactor_pos P hy_pos m).ne'
  have hr : P.activeRatio c m = generalActiveRatio P xbar ybar m := by
    rw [P.activeRatio_def, generalActiveRatio_def]; dsimp only
    have h1 : P.assocProb c m * (P.totalUserDensity - xbar) / ((7 / 2 : ℝ) * c m) =
        P.biasWeight m * (P.totalUserDensity - xbar) / ((7 / 2 : ℝ) * ybar) * Em := by
      rw [hpm_eq]; field_simp [hcm.ne', hy_pos.ne']
    have h2 : (7 / 2 : ℝ) * c m / P.assocProb c m = (7 / 2 : ℝ) * ybar / (P.biasWeight m * Em) := by
      rw [hpm_eq]; field_simp [hcm.ne', hy_pos.ne', hv_ne, hEm_ne]
    rw [hur, h1, h2]
  refine ⟨hr, ?_⟩
  rw [P.phiTerm_def, generalPhiTerm_def, hr]
  have hsum : ∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) =
      ybar / P.biasWeight m := by
    rw [← hy, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.div_rpow (P.trustBias_pos i).le (P.trustBias_pos m).le, ← P.biasWeight_def,
      ← P.biasWeight_def]; ring
  rw [hsum]; ring

private lemma genGamma_scaled {x : ℝ} (hx : 0 < x) :
    x ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) x =
      ∫ u in (0 : ℝ)..1, u ^ (5 / 2 : ℝ) * Real.exp (-(x * u)) := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral hx.le]
  have h1 := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => t ^ (5 / 2 : ℝ) * Real.exp (-t)) hx.ne' (a := 0) (b := 1)
  simp only [smul_eq_mul, mul_zero, mul_one] at h1
  have hscale : ∫ t in (0 : ℝ)..x, t ^ ((7 / 2 : ℝ) - 1) * Real.exp (-t) =
      x * ∫ u in (0 : ℝ)..1, (x * u) ^ (5 / 2 : ℝ) * Real.exp (-(x * u)) := by
    norm_num; exact (inv_mul_eq_iff_eq_mul₀ hx.ne').1 h1.symm
  have hcongr : ∫ u in (0 : ℝ)..1, (x * u) ^ (5 / 2 : ℝ) * Real.exp (-(x * u)) =
      x ^ (5 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, u ^ (5 / 2 : ℝ) * Real.exp (-(x * u)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu; rw [Real.mul_rpow hx.le hu.1]; ring
  have hpow : x ^ (-(7 / 2 : ℝ)) * x * x ^ (5 / 2 : ℝ) = 1 := by
    rw [mul_assoc, ← Real.rpow_one_add' hx.le (by norm_num), ← Real.rpow_add hx]; norm_num
  rw [hscale, hcongr, ← mul_assoc, ← mul_assoc, hpow, one_mul]

/-- Bounds `0 ≤ generalActiveRatio P xbar ybar m < 1`, with strict positivity when
`xbar < P.totalUserDensity`. -/
theorem generalActiveRatio_bounds {M : ℕ} (P : SystemParams M) {xbar ybar : ℝ}
    (hy : 0 < ybar) (hx : xbar ≤ P.totalUserDensity) (m : Fin M) :
    0 ≤ generalActiveRatio P xbar ybar m ∧ generalActiveRatio P xbar ybar m < 1 ∧
      (xbar < P.totalUserDensity → 0 < generalActiveRatio P xbar ybar m) := by
  rw [generalActiveRatio_def]; dsimp only
  set vm := P.biasWeight m
  set Em := 1 - Real.exp (-Real.pi * P.maxDist ^ 2 * (ybar / vm))
  set u := P.totalUserDensity - xbar
  have hEm : 0 < Em := expFactor_pos P hy m
  have hvm : 0 < vm := P.biasWeight_pos m
  have hu : 0 ≤ u := sub_nonneg.2 hx
  have hpiR := mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos)
  set a := ((7 / 2 : ℝ) * ybar / (vm * Em)) * Real.pi * P.maxDist ^ 2
  set b := (u + (7 / 2 : ℝ) * ybar / (vm * Em)) * Real.pi * P.maxDist ^ 2
  have ha : 0 < a := by
    dsimp only [a]
    exact mul_pos (mul_pos (div_pos (mul_pos (by norm_num) hy) (mul_pos hvm hEm)) Real.pi_pos)
      (sq_pos_of_pos P.maxDist_pos)
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith
  have hb : 0 < b := ha.trans_le hab
  have hgam_pos : ∀ z : ℝ, 0 < z → 0 < TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) z := fun z hz => by
    have hreg := TauCeti.regularizedGamma_pos (by norm_num : (0 : ℝ) < 7 / 2) hz
    rw [TauCeti.regularizedGamma_eq_div] at hreg
    exact (div_pos_iff.1 hreg).elim (·.1) fun h =>
      absurd h.2 (not_lt.2 (Real.Gamma_pos_of_pos (by norm_num)).le)
  have hden := hgam_pos a ha; have hnum := hgam_pos b hb
  have hbase : 1 + vm * u / ((7 / 2 : ℝ) * ybar) * Em = b / a := by
    dsimp only [a, b]
    field_simp [hy.ne', hvm.ne', hEm.ne', Real.pi_ne_zero, P.maxDist_pos.ne']
    ring
  have hrew : (1 + vm * u / ((7 / 2 : ℝ) * ybar) * Em) ^ (-(7 / 2 : ℝ)) *
      (TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) b / TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a) =
      a ^ (7 / 2 : ℝ) * (b ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) b) /
        TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a := by
    rw [hbase, Real.div_rpow hb.le ha.le, Real.rpow_neg hb.le, Real.rpow_neg ha.le, div_inv_eq_mul,
      ← Real.rpow_neg hb.le]; ring
  have hcont : ∀ c : ℝ, Continuous fun t : ℝ => t ^ (5 / 2 : ℝ) * Real.exp (-(c * t)) := fun c =>
    (Continuous.rpow_const continuous_id fun _ => Or.inr (by norm_num)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have hanti : b ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) b ≤
      a ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a := by
    rw [genGamma_scaled hb, genGamma_scaled ha]
    exact intervalIntegral.integral_mono_on zero_le_one ((hcont b).intervalIntegrable 0 1)
      ((hcont a).intervalIntegrable 0 1) fun t ht =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [ht.1])) (Real.rpow_nonneg ht.1 _)
  have ha_pow : 0 < a ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos ha _
  have hcancel : a ^ (7 / 2 : ℝ) * (a ^ (-(7 / 2 : ℝ)) *
      TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a) /
      TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a = 1 := by
    rw [← mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, one_mul, div_self hden.ne']
  rw [hrew]; refine ⟨?_, ?_, fun hlt => ?_⟩
  · have hle : a ^ (7 / 2 : ℝ) * (b ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) b) /
        TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a ≤ 1 := by rw [← hcancel]; gcongr
    linarith
  · linarith [div_pos (mul_pos ha_pow
      (mul_pos (Real.rpow_pos_of_pos hb (-(7 / 2 : ℝ))) hnum)) hden]
  · have hab_lt : a < b := by dsimp only [a, b]; nlinarith [sub_pos.2 hlt]
    have hstr : b ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) b <
        a ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a := by
      rw [genGamma_scaled hb, genGamma_scaled ha]
      exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        (hcont b).continuousOn (hcont a).continuousOn
        (fun t ht => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [ht.1]))
          (Real.rpow_nonneg ht.1.le _))
        ⟨1 / 2, by norm_num, mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith))
          (Real.rpow_pos_of_pos (by norm_num) _)⟩
    have hlt1 : a ^ (7 / 2 : ℝ) * (b ^ (-(7 / 2 : ℝ)) *
        TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) b) /
        TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a < 1 := by
      rw [← hcancel]; gcongr
    linarith

/-- Strict positivity of `generalPhiTerm P xbar ybar m cm` for `ybar > 0`,
`xbar ≤ P.totalUserDensity`, and `cm ≥ 0`. -/
theorem generalPhiTerm_pos {M : ℕ} (P : SystemParams M) {xbar ybar cm : ℝ}
    (hy : 0 < ybar) (hx : xbar ≤ P.totalUserDensity) (hcm : 0 ≤ cm) (m : Fin M) :
    0 < generalPhiTerm P xbar ybar m cm := by
  rw [generalPhiTerm_def]
  have hB := mul_nonneg P.bsDensity_nonneg
    (thetaB_pos P.sirThreshold_pos P.bsPower_pos P.d2dPower_pos P.two_lt_pathLossExp).le
  have hI := mul_nonneg (mul_nonneg (generalActiveRatio_bounds P hy hx m).1 hcm)
    (thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp).le
  exact mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos))
    (by linarith [div_pos hy (P.biasWeight_pos m)])

/-- Equivalence between `P.totalOffloadingGain c` and `generalSubObj P xbar ybar c`. -/
theorem totalOffloadingGain_eq_generalSubObj {M : ℕ} [NeZero M] (P : SystemParams M)
    {c : Fin M → ℝ} {xbar ybar : ℝ} (hc_pos : ∀ m, 0 < c m) (hx : ∑ m, c m = xbar)
    (hy : ∑ m, P.biasWeight m * c m = ybar) (hx_le : xbar ≤ P.totalUserDensity) :
    P.totalOffloadingGain c =
      Real.pi * P.maxDist ^ 2 * (P.totalUserDensity - xbar) * generalSubObj P xbar ybar c := by
  have hy_pos : 0 < ybar := by
    rw [← hy]
    exact Finset.sum_pos (fun m _ => mul_pos (P.biasWeight_pos m) (hc_pos m)) Finset.univ_nonempty
  rw [P.totalOffloadingGain_eq_sub_mul, totalCacheDensity_def, hx, P.d2dSuccessProb_def,
    generalSubObj_def]
  have hsum : ∑ m, P.assocProb c m * P.condSuccessProb c m =
      Real.pi * P.maxDist ^ 2 * ∑ m, c m * successKernel (generalPhiTerm P xbar ybar m (c m)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    have hpm := (P.assocProb_pos hc_pos m).ne'
    have hphi_eq := (activeRatio_and_phiTerm_eq_general P (hc_pos m) hy_pos hx hy).2
    have hphi_pos := generalPhiTerm_pos P hy_pos hx_le (hc_pos m).le m
    rw [P.condSuccessProb_def, hphi_eq, successKernel_of_ne_zero hphi_pos.ne']
    field_simp [hpm, hphi_pos.ne']
  rw [hsum]; ring

/-! ### 2. Gradient, Diagonal Hessian, and Concavity of Subproblem `𝒫3` -/

private noncomputable def genKernelDeriv (t : ℝ) : ℝ :=
  if t = 0 then -(1 / 2 : ℝ) else Real.exp (-t) * (t - Real.exp t + 1) / t ^ 2

private noncomputable def genKernelSecondDeriv (t : ℝ) : ℝ :=
  if t = 0 then (1 / 3 : ℝ) else Real.exp (-t) * (-2 + 2 * Real.exp t - 2 * t - t ^ 2) / t ^ 3

private lemma continuous_successKernel : Continuous successKernel := by
  rw [continuous_iff_continuousAt]; intro t
  by_cases ht : t = 0
  · subst ht; rw [continuousAt_iff_punctured_nhds, successKernel_zero]
    have hd : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 :=
      (((hasDerivAt_neg (0 : ℝ)).exp).const_sub 1).congr_deriv (by simp)
    refine hd.tendsto_slope_zero.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp [successKernel_of_ne_zero hx, smul_eq_mul, div_eq_inv_mul]
  · refine ((((continuousOn_const (c := (1 : ℝ))).sub
        (Real.continuous_exp.comp continuous_neg).continuousOn).div
        continuousOn_id fun _ hx => hx).continuousAt (isOpen_ne.mem_nhds ht)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds ht] with x hx using (successKernel_of_ne_zero hx).symm

private lemma continuous_generalSubObj {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) :
    Continuous (generalSubObj P xbar ybar) := by
  rw [funext (generalSubObj_def P xbar ybar)]
  refine Finset.univ.induction_on (by simpa using continuous_const) fun m s hm ih => ?_
  have hterm : Continuous fun c : Fin M → ℝ =>
      c m * successKernel (generalPhiTerm P xbar ybar m (c m)) := by
    refine (continuous_apply m).mul (continuous_successKernel.comp ?_)
    have hp : (fun c : Fin M → ℝ => generalPhiTerm P xbar ybar m (c m)) = fun c =>
        Real.pi * P.maxDist ^ 2 * (ybar / P.biasWeight m +
          P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp +
          generalActiveRatio P xbar ybar m * c m * thetaI P.sirThreshold P.pathLossExp) :=
      funext fun c => generalPhiTerm_def P xbar ybar m (c m)
    rw [hp]; exact continuous_const.mul (continuous_const.add
      ((continuous_const.mul (continuous_apply m)).mul continuous_const))
  exact (hterm.add ih).congr fun x => by simp [Finset.sum_insert hm]

private lemma kernel_calculus {t : ℝ} (ht : 0 < t) :
    HasDerivAt successKernel (genKernelDeriv t) t ∧
      HasDerivAt genKernelDeriv (genKernelSecondDeriv t) t ∧
      0 < genKernelSecondDeriv t ∧
      2 * genKernelDeriv t + t * genKernelSecondDeriv t = -Real.exp (-t) := by
  have hne := ht.ne'
  have hexp_neg : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t :=
    ((hasDerivAt_neg t).exp).congr_deriv (by ring)
  have hexp_id : ∀ z : ℝ, Real.exp (-z) * Real.exp z = 1 := fun z => by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (((hexp_neg.const_sub 1).congr_deriv (by ring)).div (hasDerivAt_id' t) hne
        |>.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [genKernelDeriv, ite_eq_right_iff.mpr fun h => absurd h hne]
      simp only [Real.exp_neg]; field_simp [hne, Real.exp_ne_zero]; ring
    · filter_upwards [isOpen_ne.mem_nhds hne] with x hx using successKernel_of_ne_zero hx
  · have hnum : HasDerivAt (fun x : ℝ => x * Real.exp (-x) + Real.exp (-x) - 1)
        (-t * Real.exp (-t)) t :=
      ((((hasDerivAt_id' t).mul hexp_neg).add hexp_neg).sub_const 1).congr_deriv (by ring)
    have hden : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    refine ((hnum.div hden (pow_ne_zero 2 hne)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [genKernelSecondDeriv, ite_eq_right_iff.mpr fun h => absurd h hne]
      simp only [Real.exp_neg]; field_simp [hne, Real.exp_ne_zero]; ring
    · filter_upwards [isOpen_ne.mem_nhds hne] with x hx
      rw [genKernelDeriv, ite_eq_right_iff.mpr fun h => absurd h hx]
      dsimp only [Pi.div_apply]; simp only [Real.exp_neg]; field_simp [hx, Real.exp_ne_zero]; ring
  · rw [genKernelSecondDeriv, ite_eq_right_iff.mpr fun h => absurd h hne]
    set k : ℝ → ℝ := fun x => 2 - Real.exp (-x) * (2 + 2 * x + x ^ 2)
    have hk_d : ∀ x : ℝ, HasDerivAt k (x ^ 2 * Real.exp (-x)) x := fun x => by
      have he := ((hasDerivAt_neg x).exp).congr_deriv
        (by ring : Real.exp (-x) * -1 = -Real.exp (-x))
      have hp := (((hasDerivAt_const x (2 : ℝ)).add ((hasDerivAt_id' x).const_mul 2)).add
        (hasDerivAt_pow 2 x)).congr_deriv (by ring : 0 + 2 * 1 + (2 : ℝ) * x ^ (2 - 1) = 2 + 2 * x)
      exact ((he.mul hp).const_sub 2).congr_deriv (by dsimp only [Pi.add_apply]; ring)
    have hk_mono := strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hk_d x).continuousAt.continuousWithinAt) fun x hx => by
        rw [interior_Ici] at hx; rw [(hk_d x).deriv]
        exact mul_pos (sq_pos_of_pos hx) (Real.exp_pos _)
    have hk_pos : 0 < k t := by simpa [k] using hk_mono (le_rfl : (0 : ℝ) ∈ Ici 0) ht.le ht
    have hnum_eq : Real.exp (-t) * (-2 + 2 * Real.exp t - 2 * t - t ^ 2) = k t := by
      dsimp only [k]; linear_combination 2 * (hexp_id t)
    rw [hnum_eq]; exact div_pos hk_pos (pow_pos ht 3)
  · rw [genKernelDeriv, genKernelSecondDeriv, ite_eq_right_iff.mpr fun h => absurd h hne,
      ite_eq_right_iff.mpr fun h => absurd h hne]; field_simp [hne]; ring

/-- Partial derivative `g_m(c_m) = ∂/∂c_m [c_m f(φ_m(c_m))]` of the `m`-th summand. -/
noncomputable def generalGradComponent {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (m : Fin M)
    (cm : ℝ) : ℝ :=
  let phi := generalPhiTerm P xbar ybar m cm
  successKernel phi + Real.pi * P.maxDist ^ 2 * generalActiveRatio P xbar ybar m *
    thetaI P.sirThreshold P.pathLossExp * cm * deriv successKernel phi

theorem generalGradComponent_def {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (m : Fin M)
    (cm : ℝ) :
    generalGradComponent P xbar ybar m cm =
      let phi := generalPhiTerm P xbar ybar m cm
      successKernel phi + Real.pi * P.maxDist ^ 2 * generalActiveRatio P xbar ybar m *
        thetaI P.sirThreshold P.pathLossExp * cm * deriv successKernel phi := by
  rw [generalGradComponent]

/-- Gradient vector `g(c)` of `generalSubObj P xbar ybar` at `c`. -/
noncomputable def generalGrad {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ)
    (c : Fin M → ℝ) : Fin M → ℝ :=
  fun m => generalGradComponent P xbar ybar m (c m)

@[simp]
theorem generalGrad_apply {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (c : Fin M → ℝ)
    (m : Fin M) : generalGrad P xbar ybar c m = generalGradComponent P xbar ybar m (c m) := by
  rw [generalGrad]

/-- Entry `(m, n)` of the diagonal Hessian matrix of `generalSubObj P xbar ybar` at `c`. -/
noncomputable def generalHessianEntry {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ)
    (c : Fin M → ℝ) (m n : Fin M) : ℝ :=
  if m = n then
    let phi := generalPhiTerm P xbar ybar m (c m)
    let b := Real.pi * P.maxDist ^ 2 * generalActiveRatio P xbar ybar m *
      thetaI P.sirThreshold P.pathLossExp
    b * (2 * deriv successKernel phi + b * c m * (deriv^[2] successKernel phi))
  else 0

theorem generalHessianEntry_def {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ)
    (c : Fin M → ℝ) (m n : Fin M) :
    generalHessianEntry P xbar ybar c m n =
      if m = n then
        let phi := generalPhiTerm P xbar ybar m (c m)
        let b := Real.pi * P.maxDist ^ 2 * generalActiveRatio P xbar ybar m *
          thetaI P.sirThreshold P.pathLossExp
        b * (2 * deriv successKernel phi + b * c m * (deriv^[2] successKernel phi))
      else 0 := by rw [generalHessianEntry]

/-- Hessian matrix `H(c)` of `generalSubObj P xbar ybar` at `c`. -/
noncomputable def generalHessianMatrix {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ)
    (c : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of (generalHessianEntry P xbar ybar c)

theorem generalHessianMatrix_def {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (c : Fin M → ℝ) :
    generalHessianMatrix P xbar ybar c = Matrix.of (generalHessianEntry P xbar ybar c) := by
  rw [generalHessianMatrix]

private lemma deriv_successKernel_eq {t : ℝ} (ht : 0 < t) :
    deriv successKernel t = genKernelDeriv t ∧
      deriv^[2] successKernel t = genKernelSecondDeriv t := by
  refine ⟨(kernel_calculus ht).1.deriv, ?_⟩
  change deriv (deriv successKernel) t = genKernelSecondDeriv t
  refine ((kernel_calculus ht).2.1.congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx using (kernel_calculus hx).1.deriv

private lemma summand_calculus {M : ℕ} (P : SystemParams M) {xbar ybar : ℝ} {c : Fin M → ℝ}
    {m : Fin M} (hphi : 0 < generalPhiTerm P xbar ybar m (c m)) :
    HasDerivAt (fun u : ℝ => u * successKernel (generalPhiTerm P xbar ybar m u))
      (generalGradComponent P xbar ybar m (c m)) (c m) ∧
    HasDerivAt (generalGradComponent P xbar ybar m)
      (generalHessianEntry P xbar ybar c m m) (c m) := by
  set a := Real.pi * P.maxDist ^ 2 * (ybar / P.biasWeight m +
    P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp)
  set b := Real.pi * P.maxDist ^ 2 * generalActiveRatio P xbar ybar m *
    thetaI P.sirThreshold P.pathLossExp
  have hlin : generalPhiTerm P xbar ybar m = fun u : ℝ => a + b * u := by
    ext u; rw [generalPhiTerm_def]; dsimp only [a, b]; ring
  have hpd : HasDerivAt (generalPhiTerm P xbar ybar m) b (c m) := by
    rw [hlin]; exact (((hasDerivAt_id' (c m)).const_mul b).const_add a).congr_deriv (mul_one b)
  have hf' := (kernel_calculus hphi).1.comp (c m) hpd
  refine ⟨((hasDerivAt_id' (c m)).mul hf').congr_deriv ?_, ?_⟩
  · rw [generalGradComponent_def]; dsimp only [Function.comp_apply, b]
    rw [(deriv_successKernel_eq hphi).1]; ring
  · have hcont : Continuous (generalPhiTerm P xbar ybar m) := by
      rw [hlin]; exact continuous_const.add (continuous_const.mul continuous_id)
    have hf'' := (kernel_calculus hphi).2.1.comp (c m) hpd
    have hbu := ((hasDerivAt_id' (c m)).const_mul b).congr_deriv (mul_one b)
    refine ((hf'.add (hbu.mul hf'')).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [(isOpen_Ioi.preimage hcont).mem_nhds hphi] with u hu
      rw [generalGradComponent_def]; dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, b]
      rw [(deriv_successKernel_eq hu).1]
    · rw [generalHessianEntry_def, ite_eq_left_iff.mpr fun h => absurd rfl h]
      dsimp only [Function.comp_apply, b]
      rw [(deriv_successKernel_eq hphi).1, (deriv_successKernel_eq hphi).2]; ring

/-- Directional derivative of `generalSubObj P xbar ybar` along `s ↦ c + s • d`. -/
theorem hasDerivAt_generalSubObj_line {M : ℕ} (P : SystemParams M) {xbar ybar s : ℝ}
    {c d : Fin M → ℝ} (hy : 0 < ybar) (hx : xbar ≤ P.totalUserDensity)
    (hnonneg : ∀ m, 0 ≤ c m + s * d m) :
    HasDerivAt (fun t : ℝ => generalSubObj P xbar ybar (c + t • d))
      (dotProduct (generalGrad P xbar ybar (c + s • d)) d) s := by
  have hfn : (fun t : ℝ => generalSubObj P xbar ybar (c + t • d)) =
      fun t : ℝ => ∑ m, (c m + t * d m) *
        successKernel (generalPhiTerm P xbar ybar m (c m + t * d m)) := by
    ext t; simp [generalSubObj_def]
  rw [hfn, dotProduct]
  refine Finset.univ.induction_on (by simpa using hasDerivAt_const s (0 : ℝ)) fun m u hm ih => ?_
  have hphi := generalPhiTerm_pos P hy hx (hnonneg m) m
  have hpt : (c + s • d) m = c m + s * d m := by simp [smul_eq_mul]
  have hphi' : 0 < generalPhiTerm P xbar ybar m ((c + s • d) m) := by rw [hpt]; exact hphi
  have hlin : HasDerivAt (fun t : ℝ => c m + t * d m) (d m) s := by
    simpa using ((hasDerivAt_id' s).mul_const (d m)).const_add (c m)
  have hs1 := (summand_calculus P (c := c + s • d) hphi').1
  rw [hpt] at hs1
  have hcomp := hs1.comp s hlin
  have hterm : HasDerivAt (fun t : ℝ => (c m + t * d m) *
      successKernel (generalPhiTerm P xbar ybar m (c m + t * d m)))
      (generalGrad P xbar ybar (c + s • d) m * d m) s := by
    rw [generalGrad_apply]; exact hcomp
  have hadd := hterm.add ih
  have hfn_eq : ((fun t : ℝ => (c m + t * d m) *
      successKernel (generalPhiTerm P xbar ybar m (c m + t * d m))) +
      fun t : ℝ => ∑ i ∈ u, (c i + t * d i) *
        successKernel (generalPhiTerm P xbar ybar i (c i + t * d i))) =
      fun t : ℝ => ∑ i ∈ insert m u, (c i + t * d i) *
        successKernel (generalPhiTerm P xbar ybar i (c i + t * d i)) := by
    ext t; dsimp only [Pi.add_apply]; rw [Finset.sum_insert hm]
  rw [← hfn_eq, Finset.sum_insert hm]; exact hadd

/-- Diagonal Hessian sign bounds: `≤ 0` for `xbar ≤ P.totalUserDensity`, and `< 0` for
`xbar < P.totalUserDensity`. -/
theorem generalHessianEntry_diag_bounds {M : ℕ} (P : SystemParams M) {xbar ybar : ℝ}
    {c : Fin M → ℝ} (hy : 0 < ybar) (hx : xbar ≤ P.totalUserDensity) (m : Fin M)
    (hcm : 0 ≤ c m) :
    generalHessianEntry P xbar ybar c m m ≤ 0 ∧
      (xbar < P.totalUserDensity → generalHessianEntry P xbar ybar c m m < 0) := by
  have hphi := generalPhiTerm_pos P hy hx hcm m
  rw [generalHessianEntry_def, ite_eq_left_iff.mpr fun h => absurd rfl h]; dsimp only
  rw [(deriv_successKernel_eq hphi).1, (deriv_successKernel_eq hphi).2]
  have hdiff : generalPhiTerm P xbar ybar m (c m) -
      (Real.pi * P.maxDist ^ 2 * generalActiveRatio P xbar ybar m *
        thetaI P.sirThreshold P.pathLossExp) * c m =
      Real.pi * P.maxDist ^ 2 * (ybar / P.biasWeight m +
        P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp) := by
    rw [generalPhiTerm_def]; ring
  have hB := mul_nonneg P.bsDensity_nonneg
    (thetaB_pos P.sirThreshold_pos P.bsPower_pos P.d2dPower_pos P.two_lt_pathLossExp).le
  have hpos_term : 0 < ybar / P.biasWeight m +
      P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp := by
    linarith [div_pos hy (P.biasWeight_pos m)]
  have hsl : (Real.pi * P.maxDist ^ 2 * generalActiveRatio P xbar ybar m *
      thetaI P.sirThreshold P.pathLossExp) * c m < generalPhiTerm P xbar ybar m (c m) := by
    linarith [mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos)) hpos_term]
  have hk := kernel_calculus hphi
  have hinner : 2 * genKernelDeriv (generalPhiTerm P xbar ybar m (c m)) +
      Real.pi * P.maxDist ^ 2 * generalActiveRatio P xbar ybar m *
        thetaI P.sirThreshold P.pathLossExp * c m *
          genKernelSecondDeriv (generalPhiTerm P xbar ybar m (c m)) < 0 := by
    nlinarith [hk.2.2.1, hk.2.2.2, Real.exp_pos (-generalPhiTerm P xbar ybar m (c m))]
  have hpiR := mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos)
  have hthI := thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp
  have hrho := generalActiveRatio_bounds P hy hx m
  exact ⟨mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hpiR.le hrho.1) hthI.le) hinner.le, fun hlt =>
      mul_neg_of_pos_of_neg (mul_pos (mul_pos hpiR (hrho.2.2 hlt)) hthI) hinner⟩

/-- Strict negative definiteness `d ⬝ᵥ H(c) *ᵥ d < 0` for `d ≠ 0` when `ybar > 0`,
`xbar < P.totalUserDensity`, and `∀ m, 0 ≤ c m`. -/
theorem generalHessianMatrix_negDef {M : ℕ} (P : SystemParams M) {xbar ybar : ℝ}
    {c d : Fin M → ℝ} (hy : 0 < ybar) (hx : xbar < P.totalUserDensity)
    (hc : ∀ m, 0 ≤ c m) (hd : d ≠ 0) :
    dotProduct d (generalHessianMatrix P xbar ybar c *ᵥ d) < 0 := by
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.1 hd
  have hquad : dotProduct d (generalHessianMatrix P xbar ybar c *ᵥ d) =
      ∑ m, generalHessianEntry P xbar ybar c m m * d m ^ 2 := by
    rw [dotProduct, generalHessianMatrix_def]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [mulVec, dotProduct, Finset.sum_eq_single m (fun n _ hnm => by
      simp [generalHessianEntry_def, Ne.symm hnm]) (fun hm => absurd (Finset.mem_univ m) hm)]
    dsimp only [Matrix.of_apply]; ring
  rw [hquad]
  simpa using Finset.sum_lt_sum (fun m _ => mul_nonpos_of_nonpos_of_nonneg
    (generalHessianEntry_diag_bounds P hy hx.le m (hc m)).1 (sq_nonneg _))
    ⟨m₀, Finset.mem_univ m₀, mul_neg_of_neg_of_pos
      ((generalHessianEntry_diag_bounds P hy hx.le m₀ (hc m₀)).2 hx) (sq_pos_of_ne_zero hm₀)⟩

private lemma concaveOn_summand {M : ℕ} (P : SystemParams M) {xbar ybar : ℝ}
    (hy : 0 < ybar) (hx : xbar ≤ P.totalUserDensity) (m : Fin M) :
    ConcaveOn ℝ (Ici 0) (fun u : ℝ => u * successKernel (generalPhiTerm P xbar ybar m u)) ∧
      (xbar < P.totalUserDensity → StrictConcaveOn ℝ (Ici 0)
        (fun u : ℝ => u * successKernel (generalPhiTerm P xbar ybar m u))) := by
  set ψ : ℝ → ℝ := fun u => u * successKernel (generalPhiTerm P xbar ybar m u)
  have hphi_fn : generalPhiTerm P xbar ybar m = fun u => Real.pi * P.maxDist ^ 2 *
      (ybar / P.biasWeight m +
        P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp +
        generalActiveRatio P xbar ybar m * u * thetaI P.sirThreshold P.pathLossExp) :=
    funext (generalPhiTerm_def P xbar ybar m)
  have hcont : ContinuousOn ψ (Ici 0) := by
    have hphi : Continuous (generalPhiTerm P xbar ybar m) := by
      rw [hphi_fn]; exact continuous_const.mul (continuous_const.add
        ((continuous_const.mul continuous_id).mul continuous_const))
    exact (continuous_id.mul (continuous_successKernel.comp hphi)).continuousOn
  refine ⟨concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0) hcont
    (f' := generalGradComponent P xbar ybar m)
    (f'' := fun u => generalHessianEntry P xbar ybar (fun _ => u) m m)
    (fun u hu => ((summand_calculus P (c := fun _ => u)
      (generalPhiTerm_pos P hy hx (interior_subset hu) m)).1).hasDerivWithinAt)
    (fun u hu => ((summand_calculus P (c := fun _ => u)
      (generalPhiTerm_pos P hy hx (interior_subset hu) m)).2).hasDerivWithinAt)
    (fun u hu => (generalHessianEntry_diag_bounds P hy hx m (interior_subset hu)).1), fun hlt => ?_⟩
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0) hcont fun u hu => ?_
  rw [interior_Ici] at hu
  have hd1 : deriv ψ =ᶠ[nhds u] generalGradComponent P xbar ybar m := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact ((summand_calculus P (c := fun _ => v)
      (generalPhiTerm_pos P hy hx hv.le m)).1).deriv
  have hd2 := ((summand_calculus P (c := fun _ => u)
    (generalPhiTerm_pos P hy hx hu.le m)).2).congr_of_eventuallyEq hd1
  change deriv (deriv ψ) u < 0; rw [hd2.deriv]
  exact (generalHessianEntry_diag_bounds P hy hx m hu.le).2 hlt

/-- Concavity of `generalSubObj P xbar ybar` on `{c | ∀ m, 0 ≤ c m}`. -/
theorem concaveOn_generalSubObj_nonneg {M : ℕ} (P : SystemParams M) {xbar ybar : ℝ}
    (hy : 0 < ybar) (hx : xbar ≤ P.totalUserDensity) :
    ConcaveOn ℝ {c : Fin M → ℝ | ∀ m, 0 ≤ c m} (generalSubObj P xbar ybar) := by
  refine ⟨fun c₁ hc₁ c₂ hc₂ a b ha hb _ m =>
    add_nonneg (mul_nonneg ha (hc₁ m)) (mul_nonneg hb (hc₂ m)),
    fun c₁ hc₁ c₂ hc₂ a b ha hb hab => ?_⟩
  simp only [generalSubObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ =>
    (concaveOn_summand P hy hx m).1.2 (hc₁ m) (hc₂ m) ha hb hab

/-- Concavity of `generalSubObj P xbar ybar` on the feasible set of Subproblem `𝒫3` for all
parameters `xbar` and `ybar`. -/
theorem concaveOn_generalSubObj {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) :
    ConcaveOn ℝ
      {c : Fin M → ℝ | P.IsFeasibleCache c ∧ ∑ m, c m = xbar ∧ ∑ m, P.biasWeight m * c m = ybar}
      (generalSubObj P xbar ybar) := by
  set S : Set (Fin M → ℝ) :=
    {c | P.IsFeasibleCache c ∧ ∑ m, c m = xbar ∧ ∑ m, P.biasWeight m * c m = ybar}
  have hconv : Convex ℝ S := by
    rintro c₁ ⟨hc₁, hx₁, hy₁⟩ c₂ ⟨hc₂, hx₂, hy₂⟩ a b ha hb hab
    rw [P.isFeasibleCache_iff] at hc₁ hc₂
    refine ⟨(P.isFeasibleCache_iff _).2 fun m => ⟨add_nonneg (mul_nonneg ha (hc₁ m).1)
      (mul_nonneg hb (hc₂ m).1), ?_⟩, ?_, ?_⟩
    · calc a * c₁ m + b * c₂ m ≤ a * P.userDensity m + b * P.userDensity m :=
            add_le_add (mul_le_mul_of_nonneg_left (hc₁ m).2 ha)
              (mul_le_mul_of_nonneg_left (hc₂ m).2 hb)
        _ = P.userDensity m := by linear_combination P.userDensity m * hab
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx₁, hx₂]; linear_combination xbar * hab
    · have hsum : ∑ m, P.biasWeight m * (a * c₁ m + b * c₂ m) =
          a * ∑ m, P.biasWeight m * c₁ m + b * ∑ m, P.biasWeight m * c₂ m := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hsum, hy₁, hy₂]
      linear_combination ybar * hab
  by_cases hne : S.Nonempty
  · obtain ⟨c₀, hc₀, hx₀, hy₀⟩ := hne
    have hc₀_b := (P.isFeasibleCache_iff c₀).1 hc₀
    have hy_nn : 0 ≤ ybar := by
      rw [← hy₀]; exact Finset.sum_nonneg fun m _ => mul_nonneg (P.biasWeight_pos m).le (hc₀_b m).1
    have hx_le : xbar ≤ P.totalUserDensity := by
      rw [← hx₀, P.totalUserDensity_def]; exact Finset.sum_le_sum fun m _ => (hc₀_b m).2
    rcases eq_or_lt_of_le hy_nn with rfl | hy_pos
    · refine ⟨hconv, fun c₁ hc₁ c₂ hc₂ a b _ _ _ => ?_⟩
      have hc0 : ∀ c ∈ S, c = 0 := fun c ⟨hcf, _, hyc⟩ => by
        have hcb := (P.isFeasibleCache_iff c).1 hcf
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun m _ =>
          mul_nonneg (P.biasWeight_pos m).le (hcb m).1).1 hyc
        ext m; exact (mul_eq_zero.1 (hall m (Finset.mem_univ m))).resolve_left
          (P.biasWeight_pos m).ne'
      rw [hc0 c₁ hc₁, hc0 c₂ hc₂]; simp [generalSubObj_def]
    · exact (concaveOn_generalSubObj_nonneg P hy_pos hx_le).subset
        (fun c hc m => ((P.isFeasibleCache_iff c).1 hc.1 m).1) hconv
  · exact ⟨hconv, fun c₁ hc₁ => absurd ⟨c₁, hc₁⟩ hne⟩

/-- Strict concavity of `generalSubObj P xbar ybar` on the feasible set of Subproblem `𝒫3`
when `ybar > 0` and `xbar < P.totalUserDensity`. -/
theorem strictConcaveOn_generalSubObj {M : ℕ} (P : SystemParams M) {xbar ybar : ℝ}
    (hy : 0 < ybar) (hx : xbar < P.totalUserDensity) :
    StrictConcaveOn ℝ
      {c : Fin M → ℝ | P.IsFeasibleCache c ∧ ∑ m, c m = xbar ∧ ∑ m, P.biasWeight m * c m = ybar}
      (generalSubObj P xbar ybar) := by
  refine ⟨(concaveOn_generalSubObj P xbar ybar).1, fun c₁ hc₁ c₂ hc₂ hne a b ha hb hab => ?_⟩
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.1 hne
  have hc₁_nn : ∀ m, 0 ≤ c₁ m := fun m => ((P.isFeasibleCache_iff c₁).1 hc₁.1 m).1
  have hc₂_nn : ∀ m, 0 ≤ c₂ m := fun m => ((P.isFeasibleCache_iff c₂).1 hc₂.1 m).1
  simp only [generalSubObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun m _ => (concaveOn_summand P hy hx.le m).1.2
    (hc₁_nn m) (hc₂_nn m) ha.le hb.le hab) ⟨m₀, Finset.mem_univ m₀,
      ((concaveOn_summand P hy hx.le m₀).2 hx).2 (hc₁_nn m₀) (hc₂_nn m₀) hm₀ ha hb hab⟩

/-! ### 3. Feasible `y`-Interval Bounds -/

/-- Lower search-interval bound `y_d(x̄) = (min_m v_m) x̄` for `y = ∑_m v_m c_m`. -/
noncomputable def yLowerBound {M : ℕ} [NeZero M] (P : SystemParams M) (xbar : ℝ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty (fun m => P.biasWeight m)) * xbar

theorem yLowerBound_def {M : ℕ} [NeZero M] (P : SystemParams M) (xbar : ℝ) :
    yLowerBound P xbar =
      (Finset.univ.inf' Finset.univ_nonempty (fun m => P.biasWeight m)) * xbar := by
  rw [yLowerBound]

/-- Upper search-interval bound `y_u(x̄) = min((max_m v_m) x̄, ∑_m v_m λ_m)`. -/
noncomputable def yUpperBound {M : ℕ} [NeZero M] (P : SystemParams M) (xbar : ℝ) : ℝ :=
  min ((Finset.univ.sup' Finset.univ_nonempty (fun m => P.biasWeight m)) * xbar)
    (∑ m, P.biasWeight m * P.userDensity m)

theorem yUpperBound_def {M : ℕ} [NeZero M] (P : SystemParams M) (xbar : ℝ) :
    yUpperBound P xbar =
      min ((Finset.univ.sup' Finset.univ_nonempty (fun m => P.biasWeight m)) * xbar)
        (∑ m, P.biasWeight m * P.userDensity m) := by rw [yUpperBound]

/-- Tight enclosure `yLowerBound P xbar ≤ ∑_m v_m c_m ≤ yUpperBound P xbar` for every
box-feasible `c` with `∑_m c_m = xbar`. -/
theorem weightedCacheDensity_mem_yBounds {M : ℕ} [NeZero M] (P : SystemParams M)
    {c : Fin M → ℝ} {xbar : ℝ} (hc : P.IsFeasibleCache c) (hx : ∑ m, c m = xbar) :
    yLowerBound P xbar ≤ ∑ m, P.biasWeight m * c m ∧
      ∑ m, P.biasWeight m * c m ≤ yUpperBound P xbar := by
  have hcb := (P.isFeasibleCache_iff c).1 hc
  rw [yLowerBound_def, yUpperBound_def]; refine ⟨?_, le_min ?_ ?_⟩
  · rw [← hx, Finset.mul_sum]; exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
      (Finset.inf'_le (fun k => P.biasWeight k) (Finset.mem_univ m)) (hcb m).1
  · rw [← hx, Finset.mul_sum]; exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun k => P.biasWeight k) (Finset.mem_univ m)) (hcb m).1
  · exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hcb m).2 (P.biasWeight_pos m).le

/-- Ordering `yLowerBound P xbar ≤ yUpperBound P xbar` for all `xbar ∈ [0, P.totalUserDensity]`. -/
theorem yLowerBound_le_yUpperBound {M : ℕ} [NeZero M] (P : SystemParams M) {xbar : ℝ}
    (hx0 : 0 ≤ xbar) (hx1 : xbar ≤ P.totalUserDensity) :
    yLowerBound P xbar ≤ yUpperBound P xbar := by
  have htot : 0 < P.totalUserDensity := by
    rw [P.totalUserDensity_def]
    exact Finset.sum_pos (fun m _ => P.userDensity_pos m) Finset.univ_nonempty
  let c : Fin M → ℝ := fun m => (xbar / P.totalUserDensity) * P.userDensity m
  have hc : P.IsFeasibleCache c := (P.isFeasibleCache_iff c).2 fun m =>
    ⟨mul_nonneg (div_nonneg hx0 htot.le) (P.userDensity_pos m).le,
      mul_le_of_le_one_left (P.userDensity_pos m).le ((div_le_one htot).2 hx1)⟩
  have hx : ∑ m, c m = xbar := by
    simp only [c, ← Finset.mul_sum, ← P.totalUserDensity_def, div_mul_cancel₀ _ htot.ne']
  exact (weightedCacheDensity_mem_yBounds P hc hx).1.trans
    (weightedCacheDensity_mem_yBounds P hc hx).2

/-! ### 4. Gradient Projection Matrix Geometry -/

/-- Equality-constraint matrix `N = [1_M, v]^T` with row `0` equal to `1` and row `1` equal to
`P.biasWeight`. -/
noncomputable def constraintMatrix {M : ℕ} (P : SystemParams M) : Matrix (Fin 2) (Fin M) ℝ :=
  Matrix.of ![(fun _ => 1), P.biasWeight]

@[simp]
theorem constraintMatrix_apply_zero {M : ℕ} (P : SystemParams M) (m : Fin M) :
    constraintMatrix P 0 m = 1 := by rw [constraintMatrix]; rfl

@[simp]
theorem constraintMatrix_apply_one {M : ℕ} (P : SystemParams M) (m : Fin M) :
    constraintMatrix P 1 m = P.biasWeight m := by rw [constraintMatrix]; rfl

/-- Characterization `constraintMatrix P *ᵥ c = ![xbar, ybar]` of the linear constraints. -/
theorem constraintMatrix_mulVec_eq_iff {M : ℕ} (P : SystemParams M) (c : Fin M → ℝ)
    (xbar ybar : ℝ) :
    constraintMatrix P *ᵥ c = ![xbar, ybar] ↔
      ∑ m, c m = xbar ∧ ∑ m, P.biasWeight m * c m = ybar := by
  refine ⟨fun h => ?_, fun ⟨hx, hy⟩ => by ext i; fin_cases i <;> simp [mulVec, dotProduct, hx, hy]⟩
  have h0 := congr_fun h 0; have h1 := congr_fun h 1
  simp only [mulVec, dotProduct, constraintMatrix_apply_zero, constraintMatrix_apply_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  exact ⟨h0, h1⟩

/-- Invertibility of `constraintMatrix P * (constraintMatrix P)ᵀ` whenever two groups have
distinct trust biases. -/
theorem isUnit_constraintGram_of_trustBias_ne {M : ℕ} (P : SystemParams M) {m₁ m₂ : Fin M}
    (hne : P.trustBias m₁ ≠ P.trustBias m₂) :
    IsUnit (constraintMatrix P * (constraintMatrix P)ᵀ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hlag : 2 * (constraintMatrix P * (constraintMatrix P)ᵀ).det =
      ∑ i : Fin M, ∑ j : Fin M, (P.biasWeight i - P.biasWeight j) ^ 2 := by
    rw [Matrix.det_fin_two]
    have h00 : (constraintMatrix P * (constraintMatrix P)ᵀ) 0 0 = (M : ℝ) := by
      simp [Matrix.mul_apply]
    have h01 : (constraintMatrix P * (constraintMatrix P)ᵀ) 0 1 = ∑ m, P.biasWeight m := by
      simp [Matrix.mul_apply]
    have h10 : (constraintMatrix P * (constraintMatrix P)ᵀ) 1 0 = ∑ m, P.biasWeight m := by
      simp [Matrix.mul_apply]
    have h11 : (constraintMatrix P * (constraintMatrix P)ᵀ) 1 1 = ∑ m, P.biasWeight m ^ 2 := by
      simp [Matrix.mul_apply, sq]
    rw [h00, h01, h10, h11]
    have hexp : ∑ i : Fin M, ∑ j : Fin M, (P.biasWeight i - P.biasWeight j) ^ 2 =
        ∑ i : Fin M, ((M : ℝ) * P.biasWeight i ^ 2 -
          (2 * P.biasWeight i) * (∑ j : Fin M, P.biasWeight j) +
          ∑ j : Fin M, P.biasWeight j ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : ∀ j : Fin M, (P.biasWeight i - P.biasWeight j) ^ 2 =
          P.biasWeight i ^ 2 - (2 * P.biasWeight i) * P.biasWeight j + P.biasWeight j ^ 2 :=
        fun _ => by ring
      simp_rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hv_ne : P.biasWeight m₁ ≠ P.biasWeight m₂ := by
    rw [P.biasWeight_def, P.biasWeight_def]
    have hexp_pos : (0 : ℝ) < 2 / P.pathLossExp :=
      div_pos zero_lt_two (by linarith [P.two_lt_pathLossExp])
    rcases lt_trichotomy (P.trustBias m₁) (P.trustBias m₂) with hlt | heq | hgt
    · exact (Real.rpow_lt_rpow (P.trustBias_pos m₁).le hlt hexp_pos).ne
    · exact absurd heq hne
    · exact (Real.rpow_lt_rpow (P.trustBias_pos m₂).le hgt hexp_pos).ne'
  have hinner : 0 < ∑ j : Fin M, (P.biasWeight m₁ - P.biasWeight j) ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨m₂, Finset.mem_univ m₂, sq_pos_of_ne_zero (sub_ne_zero.2 hv_ne)⟩
  have houter : 0 < ∑ i : Fin M, ∑ j : Fin M, (P.biasWeight i - P.biasWeight j) ^ 2 :=
    Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ⟨m₁, Finset.mem_univ m₁, hinner⟩
  linarith

/-- Orthogonal projection matrix `I_M - N^T (N N^T)^{-1} N` onto `ker N`. -/
noncomputable def projMatrix {M : ℕ} (P : SystemParams M) : Matrix (Fin M) (Fin M) ℝ :=
  1 - (constraintMatrix P)ᵀ * (constraintMatrix P * (constraintMatrix P)ᵀ)⁻¹ * constraintMatrix P

theorem projMatrix_def {M : ℕ} (P : SystemParams M) :
    projMatrix P =
      1 - (constraintMatrix P)ᵀ * (constraintMatrix P * (constraintMatrix P)ᵀ)⁻¹ *
        constraintMatrix P := by rw [projMatrix]

/-- Symmetry `(projMatrix P)ᵀ = projMatrix P`. -/
theorem projMatrix_transpose {M : ℕ} (P : SystemParams M) :
    (projMatrix P)ᵀ = projMatrix P := by
  rw [projMatrix_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv]
  have hG : (constraintMatrix P * (constraintMatrix P)ᵀ)ᵀ =
      constraintMatrix P * (constraintMatrix P)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hG, Matrix.mul_assoc]

/-- Nullspace annihilation `constraintMatrix P * projMatrix P = 0` when `N N^T` is invertible. -/
theorem constraintMatrix_mul_projMatrix {M : ℕ} (P : SystemParams M)
    (hUnit : IsUnit (constraintMatrix P * (constraintMatrix P)ᵀ)) :
    constraintMatrix P * projMatrix P = 0 := by
  rw [projMatrix_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hUnit), Matrix.one_mul, sub_self]

/-- Idempotence `projMatrix P * projMatrix P = projMatrix P` when `N N^T` is invertible. -/
theorem projMatrix_mul_self {M : ℕ} (P : SystemParams M)
    (hUnit : IsUnit (constraintMatrix P * (constraintMatrix P)ᵀ)) :
    projMatrix P * projMatrix P = projMatrix P := by
  calc projMatrix P * projMatrix P
      = (1 - (constraintMatrix P)ᵀ * (constraintMatrix P * (constraintMatrix P)ᵀ)⁻¹ *
          constraintMatrix P) * projMatrix P := by rw [← projMatrix_def]
    _ = projMatrix P - (constraintMatrix P)ᵀ * (constraintMatrix P * (constraintMatrix P)ᵀ)⁻¹ *
          (constraintMatrix P * projMatrix P) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = projMatrix P := by rw [constraintMatrix_mul_projMatrix P hUnit, Matrix.mul_zero, sub_zero]

/-- Invariance of equality constraints `N (c + s • (P g)) = b` along any projected direction. -/
theorem constraintMatrix_mulVec_add_smul_projMatrix {M : ℕ} (P : SystemParams M)
    (hUnit : IsUnit (constraintMatrix P * (constraintMatrix P)ᵀ))
    {c g : Fin M → ℝ} {b : Fin 2 → ℝ} (hc : constraintMatrix P *ᵥ c = b) (s : ℝ) :
    constraintMatrix P *ᵥ (c + s • (projMatrix P *ᵥ g)) = b := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    constraintMatrix_mul_projMatrix P hUnit, Matrix.zero_mulVec, smul_zero, add_zero, hc]

/-- Projected-gradient ascent properties: `g ⬝ᵥ (P g) = ∑_m (P g)_m^2 ≥ 0`, strictly positive
whenever `projMatrix P *ᵥ g ≠ 0`. -/
theorem dotProduct_projMatrix_mulVec {M : ℕ} (P : SystemParams M)
    (hUnit : IsUnit (constraintMatrix P * (constraintMatrix P)ᵀ)) (g : Fin M → ℝ) :
    dotProduct g (projMatrix P *ᵥ g) = ∑ m, (projMatrix P *ᵥ g) m ^ 2 ∧
      0 ≤ dotProduct g (projMatrix P *ᵥ g) ∧
      (projMatrix P *ᵥ g ≠ 0 → 0 < dotProduct g (projMatrix P *ᵥ g)) := by
  have hvec : g ᵥ* projMatrix P = projMatrix P *ᵥ g := by
    ext m; calc (g ᵥ* projMatrix P) m = (g ᵥ* (projMatrix P)ᵀ) m := by rw [projMatrix_transpose]
      _ = (projMatrix P *ᵥ g) m := by simp [vecMul, mulVec, dotProduct, mul_comm]
  have heq : dotProduct g (projMatrix P *ᵥ g) = ∑ m, (projMatrix P *ᵥ g) m ^ 2 := by
    calc dotProduct g (projMatrix P *ᵥ g)
        = dotProduct g ((projMatrix P * projMatrix P) *ᵥ g) := by rw [projMatrix_mul_self P hUnit]
      _ = dotProduct (g ᵥ* projMatrix P) (projMatrix P *ᵥ g) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      _ = ∑ m, (projMatrix P *ᵥ g) m ^ 2 := by rw [hvec]; simp [dotProduct, sq]
  refine ⟨heq, heq ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _, fun hp => ?_⟩
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.1 hp
  rw [heq]; exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨m₀, Finset.mem_univ m₀, sq_pos_of_ne_zero hm₀⟩

/-! ### 5. Exact Box Line Search, Gradient Projection Iteration, 2D Grid, and Flop Count -/

/-- Projected gradient direction `p(c) = projMatrix P *ᵥ generalGrad P xbar ybar c`. -/
noncomputable def gradProjDir {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ)
    (c : Fin M → ℝ) : Fin M → ℝ :=
  projMatrix P *ᵥ generalGrad P xbar ybar c

theorem gradProjDir_def {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (c : Fin M → ℝ) :
    gradProjDir P xbar ybar c = projMatrix P *ᵥ generalGrad P xbar ybar c := by rw [gradProjDir]

/-- Coordinatewise step-size bound keeping group `m` within `[0, λ_m]` along direction `p`. -/
noncomputable def coordStepBound {M : ℕ} (P : SystemParams M) (c p : Fin M → ℝ) (m : Fin M) : ℝ :=
  if 0 < p m then (P.userDensity m - c m) / p m else if p m < 0 then -c m / p m else 0

theorem coordStepBound_def {M : ℕ} (P : SystemParams M) (c p : Fin M → ℝ) (m : Fin M) :
    coordStepBound P c p m =
      if 0 < p m then (P.userDensity m - c m) / p m else if p m < 0 then -c m / p m else 0 := by
  rw [coordStepBound]

/-- Exact maximum step length `sMax` preserving box feasibility `0 ≤ c + s • p ≤ λ` along `p`. -/
noncomputable def maxStepSize {M : ℕ} (P : SystemParams M) (c p : Fin M → ℝ) : ℝ := by
  classical
  let S := Finset.univ.filter fun m : Fin M => p m ≠ 0
  exact if hS : S.Nonempty then S.inf' hS (coordStepBound P c p) else 0

/-- Nonnegativity `0 ≤ maxStepSize P c p` at any box-feasible point `c`. -/
theorem maxStepSize_nonneg {M : ℕ} (P : SystemParams M) {c : Fin M → ℝ}
    (hc : P.IsFeasibleCache c) (p : Fin M → ℝ) : 0 ≤ maxStepSize P c p := by
  classical
  have hcb := (P.isFeasibleCache_iff c).1 hc
  rw [maxStepSize]; split_ifs with hS
  · refine Finset.le_inf' hS _ fun m _ => ?_
    rw [coordStepBound_def]; split_ifs with hp_pos hp_neg
    · exact div_nonneg (sub_nonneg.2 (hcb m).2) hp_pos.le
    · exact div_nonneg_of_nonpos (neg_nonpos.2 (hcb m).1) hp_neg.le
    · exact le_rfl
  · exact le_rfl

/-- Exact equivalence between nonnegative box-feasible steps and `s ∈ Icc 0 (maxStepSize P c p)`
for any `p ≠ 0`. -/
theorem mem_stepInterval_iff {M : ℕ} (P : SystemParams M) {c p : Fin M → ℝ}
    (hc : P.IsFeasibleCache c) (hp : p ≠ 0) (s : ℝ) :
    (0 ≤ s ∧ P.IsFeasibleCache (c + s • p)) ↔ s ∈ Icc 0 (maxStepSize P c p) := by
  classical
  have hcb := (P.isFeasibleCache_iff c).1 hc
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.1 hp
  have hS : (Finset.univ.filter fun m : Fin M => p m ≠ 0).Nonempty :=
    ⟨m₀, Finset.mem_filter.2 ⟨Finset.mem_univ m₀, hm₀⟩⟩
  have hdite : maxStepSize P c p =
      (Finset.univ.filter fun m : Fin M => p m ≠ 0).inf' hS (coordStepBound P c p) := by
    rw [maxStepSize]; simp [hS]
  have hcoord : ∀ m : Fin M, 0 ≤ s → p m ≠ 0 →
      ((0 ≤ c m + s * p m ∧ c m + s * p m ≤ P.userDensity m) ↔ s ≤ coordStepBound P c p m) := by
    intro m hs hpm; rw [coordStepBound_def]
    rcases lt_trichotomy (p m) 0 with hneg | heq | hpos
    · have hdiv : -c m / p m = c m / (-p m) := by ring
      rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.2 hneg.le),
        ite_eq_left_iff.mpr fun h => absurd hneg h, hdiv, le_div_iff₀ (neg_pos.2 hneg)]
      exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by nlinarith [(hcb m).2]⟩⟩
    · exact absurd heq hpm
    · rw [ite_eq_left_iff.mpr fun h => absurd hpos h, le_div_iff₀ hpos]
      exact ⟨fun h => by linarith [h.2], fun h => ⟨by nlinarith [(hcb m).1], by linarith⟩⟩
  rw [hdite, mem_Icc, Finset.le_inf'_iff, P.isFeasibleCache_iff]
  refine and_congr_right fun hs => ⟨fun hf m hm => ?_, fun hb m => ?_⟩
  · exact (hcoord m hs (Finset.mem_filter.1 hm).2).1 (by simpa using hf m)
  · by_cases hpm : p m = 0
    · simp [hpm, hcb m]
    · exact (hcoord m hs hpm).2 (hb m (Finset.mem_filter.2 ⟨Finset.mem_univ m, hpm⟩))

private lemma feasible_of_mem_step {M : ℕ} (P : SystemParams M) {c p : Fin M → ℝ}
    {s : ℝ} (hc : P.IsFeasibleCache c) (hs : s ∈ Icc 0 (maxStepSize P c p)) :
    P.IsFeasibleCache (c + s • p) := by
  by_cases hp : p = 0
  · subst hp
    have hs0 : maxStepSize P c 0 = 0 := by classical simp [maxStepSize]
    have h0 : s = 0 := le_antisymm (hs0 ▸ hs.2) hs.1
    subst h0; simpa using hc
  · exact ((mem_stepInterval_iff P hc hp s).2 hs).2

/-- Monotone ascent of `s ↦ generalSubObj P xbar ybar (c + s • p)` on `[0, sStar]` up to any
maximizer `sStar ∈ [0, maxStepSize P c p]`. -/
theorem monotoneOn_generalSubObj_step {M : ℕ} (P : SystemParams M) {xbar ybar sStar : ℝ}
    {c p : Fin M → ℝ} (hc : P.IsFeasibleCache c) (hy : 0 < ybar) (hx : xbar ≤ P.totalUserDensity)
    (hsStar_mem : sStar ∈ Icc 0 (maxStepSize P c p))
    (hsStar_max : IsMaxOn (fun s => generalSubObj P xbar ybar (c + s • p))
      (Icc 0 (maxStepSize P c p)) sStar) :
    MonotoneOn (fun s => generalSubObj P xbar ybar (c + s • p)) (Icc 0 sStar) := by
  intro s₁ hs₁ s₂ hs₂ h12
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · have hpos : 0 < sStar - s₁ := sub_pos.2 (hlt.trans_le hs₂.2)
    set a := (sStar - s₂) / (sStar - s₁); set b := (s₂ - s₁) / (sStar - s₁)
    have ha := div_nonneg (sub_nonneg.2 hs₂.2) hpos.le
    have hb := div_nonneg (sub_nonneg.2 h12) hpos.le
    have hab : a + b = 1 := by
      dsimp only [a, b]; rw [← add_div, sub_add_sub_cancel, div_self hpos.ne']
    have hcomb : c + s₂ • p = a • (c + s₁ • p) + b • (c + sStar • p) := by
      ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hs₂_eq : a * s₁ + b * sStar = s₂ := by dsimp only [a, b]; field_simp [hpos.ne']; ring
      linear_combination c m * hab.symm + p m * hs₂_eq.symm
    have hs₁_step : s₁ ∈ Icc 0 (maxStepSize P c p) := ⟨hs₁.1, hs₁.2.trans hsStar_mem.2⟩
    have hc₁_nn : ∀ m, 0 ≤ (c + s₁ • p) m := fun m =>
      ((P.isFeasibleCache_iff _).1 (feasible_of_mem_step P hc hs₁_step) m).1
    have hcStar_nn : ∀ m, 0 ≤ (c + sStar • p) m := fun m =>
      ((P.isFeasibleCache_iff _).1 (feasible_of_mem_step P hc hsStar_mem) m).1
    have hconc := (concaveOn_generalSubObj_nonneg P hy hx).2 hc₁_nn hcStar_nn ha hb hab
    rw [← hcomb] at hconc; simp only [smul_eq_mul] at hconc
    have hmax : generalSubObj P xbar ybar (c + s₁ • p) ≤
        generalSubObj P xbar ybar (c + sStar • p) := hsStar_max hs₁_step
    calc generalSubObj P xbar ybar (c + s₁ • p)
        = a * generalSubObj P xbar ybar (c + s₁ • p) +
          b * generalSubObj P xbar ybar (c + s₁ • p) := by
            linear_combination generalSubObj P xbar ybar (c + s₁ • p) * hab.symm
      _ ≤ a * generalSubObj P xbar ybar (c + s₁ • p) +
          b * generalSubObj P xbar ybar (c + sStar • p) := by gcongr
      _ ≤ generalSubObj P xbar ybar (c + s₂ • p) := hconc

private lemma exists_optimalStep {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (c : Fin M → ℝ) :
    ∃ s ∈ Icc 0 (max 0 (maxStepSize P c (gradProjDir P xbar ybar c))),
      IsMaxOn (fun t => generalSubObj P xbar ybar (c + t • gradProjDir P xbar ybar c))
        (Icc 0 (max 0 (maxStepSize P c (gradProjDir P xbar ybar c)))) s :=
  isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 (le_max_left _ _)⟩
    (((continuous_generalSubObj P xbar ybar).comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)

/-- Exact line-search step length `s^(t) ∈ [0, maxStepSize]` maximizing `generalSubObj`. -/
noncomputable def optimalStepSize {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ)
    (c : Fin M → ℝ) : ℝ :=
  Classical.choose (exists_optimalStep P xbar ybar c)

/-- Single gradient-projection update `c^(t+1) = c^(t) + s^(t) • p^(t)` of Algorithm 1. -/
noncomputable def gradProjStep {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ)
    (c : Fin M → ℝ) : Fin M → ℝ :=
  c + optimalStepSize P xbar ybar c • gradProjDir P xbar ybar c

theorem gradProjStep_def {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (c : Fin M → ℝ) :
    gradProjStep P xbar ybar c =
      c + optimalStepSize P xbar ybar c • gradProjDir P xbar ybar c := by rw [gradProjStep]

/-- Trajectory `t ↦ c^(t)` generated by iterating `gradProjStep P xbar ybar` from `c0`. -/
noncomputable def gradProjTrajectory {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ)
    (c0 : Fin M → ℝ) (t : ℕ) : Fin M → ℝ :=
  (gradProjStep P xbar ybar)^[t] c0

theorem gradProjTrajectory_def {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ)
    (c0 : Fin M → ℝ) (t : ℕ) :
    gradProjTrajectory P xbar ybar c0 t = (gradProjStep P xbar ybar)^[t] c0 := by
  rw [gradProjTrajectory]

/-- Feasibility, line-search optimality, monotone ascent, and strict ascent of `gradProjStep`. -/
theorem gradProjStep_properties {M : ℕ} (P : SystemParams M) {xbar ybar : ℝ} {c : Fin M → ℝ}
    (hc : P.IsFeasibleCache c) :
    optimalStepSize P xbar ybar c ∈ Icc 0 (maxStepSize P c (gradProjDir P xbar ybar c)) ∧
      IsMaxOn (fun s => generalSubObj P xbar ybar (c + s • gradProjDir P xbar ybar c))
        (Icc 0 (maxStepSize P c (gradProjDir P xbar ybar c))) (optimalStepSize P xbar ybar c) ∧
      P.IsFeasibleCache (gradProjStep P xbar ybar c) ∧
      generalSubObj P xbar ybar c ≤ generalSubObj P xbar ybar (gradProjStep P xbar ybar c) ∧
      (IsUnit (constraintMatrix P * (constraintMatrix P)ᵀ) → 0 < ybar →
        xbar ≤ P.totalUserDensity → gradProjDir P xbar ybar c ≠ 0 →
        0 < maxStepSize P c (gradProjDir P xbar ybar c) →
        generalSubObj P xbar ybar c < generalSubObj P xbar ybar (gradProjStep P xbar ybar c)) := by
  have hspec := Classical.choose_spec (exists_optimalStep P xbar ybar c)
  rw [← optimalStepSize, max_eq_right (maxStepSize_nonneg P hc _)] at hspec
  have hfeas : P.IsFeasibleCache (gradProjStep P xbar ybar c) := by
    rw [gradProjStep_def]; exact feasible_of_mem_step P hc hspec.1
  have hle : generalSubObj P xbar ybar c ≤
      generalSubObj P xbar ybar (gradProjStep P xbar ybar c) := by
    simpa [gradProjStep_def] using hspec.2 ⟨le_rfl, maxStepSize_nonneg P hc _⟩
  refine ⟨hspec.1, hspec.2, hfeas, hle, fun hUnit hy hx hp hsMax => ?_⟩
  set p := gradProjDir P xbar ybar c
  set φ : ℝ → ℝ := fun s => generalSubObj P xbar ybar (c + s • p)
  have hcb := (P.isFeasibleCache_iff c).1 hc
  have hd0 : HasDerivAt φ (dotProduct (generalGrad P xbar ybar c) p) 0 := by
    simpa [φ] using hasDerivAt_generalSubObj_line P hy hx (d := p) (s := 0)
      (fun m => by simpa using (hcb m).1)
  have hpos := (dotProduct_projMatrix_mulVec P hUnit (generalGrad P xbar ybar c)).2.2 hp
  have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), 0 < s⁻¹ * (φ s - φ 0) := by
    simpa [smul_eq_mul] using hd0.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos)
  obtain ⟨s₁, hs₁_sl, hs₁_m⟩ := (hev.and (Ioo_mem_nhdsGT hsMax)).exists
  have hs₁_lt : φ 0 < φ s₁ := by
    have hm := mul_pos hs₁_m.1 hs₁_sl
    rw [← mul_assoc, mul_inv_cancel₀ hs₁_m.1.ne', one_mul] at hm; linarith
  have h0 : φ 0 = generalSubObj P xbar ybar c := by simp [φ]
  rw [← h0, gradProjStep_def]; exact hs₁_lt.trans_le (hspec.2 ⟨hs₁_m.1.le, hs₁_m.2.le⟩)

/-- Trajectory invariance, monotone ascent, and finite stopping guarantee for Algorithm 1. -/
theorem gradProjTrajectory_invariant_and_stops {M : ℕ} (P : SystemParams M) {xbar ybar : ℝ}
    {c0 : Fin M → ℝ} (hUnit : IsUnit (constraintMatrix P * (constraintMatrix P)ᵀ))
    (hc0 : P.IsFeasibleCache c0) (heq0 : constraintMatrix P *ᵥ c0 = ![xbar, ybar]) :
    (∀ t : ℕ, P.IsFeasibleCache (gradProjTrajectory P xbar ybar c0 t) ∧
      constraintMatrix P *ᵥ gradProjTrajectory P xbar ybar c0 t = ![xbar, ybar] ∧
      generalSubObj P xbar ybar (gradProjTrajectory P xbar ybar c0 t) ≤
        generalSubObj P xbar ybar (gradProjTrajectory P xbar ybar c0 (t + 1))) ∧
    (∀ δc : ℝ, 0 < δc → ∃ t : ℕ, 1 ≤ t ∧
      generalSubObj P xbar ybar (gradProjTrajectory P xbar ybar c0 t) -
        generalSubObj P xbar ybar (gradProjTrajectory P xbar ybar c0 (t - 1)) ≤ δc) := by
  have hinv : ∀ k : ℕ, P.IsFeasibleCache (gradProjTrajectory P xbar ybar c0 k) ∧
      constraintMatrix P *ᵥ gradProjTrajectory P xbar ybar c0 k = ![xbar, ybar] := fun k => by
    induction k with
    | zero => rw [gradProjTrajectory_def]; exact ⟨hc0, heq0⟩
    | succ k ih =>
        rw [gradProjTrajectory_def P xbar ybar c0 (k + 1), Function.iterate_succ_apply',
          ← gradProjTrajectory_def]
        refine ⟨(gradProjStep_properties P ih.1).2.2.1, ?_⟩
        rw [gradProjStep_def, gradProjDir_def]
        exact constraintMatrix_mulVec_add_smul_projMatrix P hUnit ih.2 _
  refine ⟨fun t => ⟨(hinv t).1, (hinv t).2, ?_⟩, fun δc hδc => ?_⟩
  · rw [gradProjTrajectory_def P xbar ybar c0 (t + 1), Function.iterate_succ_apply',
      ← gradProjTrajectory_def]
    exact (gradProjStep_properties P (hinv t).1).2.2.2.1
  · obtain ⟨cMax, _, hcMax⟩ := (isCompact_univ_pi fun m : Fin M =>
      isCompact_Icc (a := 0) (b := P.userDensity m)).exists_isMaxOn
      ⟨c0, fun m _ => (P.isFeasibleCache_iff c0).1 hc0 m⟩
      (continuous_generalSubObj P xbar ybar).continuousOn
    by_contra! hno
    set N : ℕ := Nat.floor ((generalSubObj P xbar ybar cMax -
      generalSubObj P xbar ybar c0) / δc) + 1
    have hlow : ∀ k : ℕ, generalSubObj P xbar ybar c0 + (k : ℝ) * δc ≤
        generalSubObj P xbar ybar (gradProjTrajectory P xbar ybar c0 k) := fun k => by
      induction k with
      | zero => simp [gradProjTrajectory_def]
      | succ k ih =>
          have hs := hno (k + 1) (Nat.succ_pos k); simp only [Nat.add_sub_cancel] at hs
          push_cast; linarith
    have hN_gt : (generalSubObj P xbar ybar cMax - generalSubObj P xbar ybar c0) / δc < N := by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
    have hbdd : generalSubObj P xbar ybar (gradProjTrajectory P xbar ybar c0 N) ≤
        generalSubObj P xbar ybar cMax :=
      hcMax fun m _ => (P.isFeasibleCache_iff _).1 (hinv N).1 m
    linarith [hlow N, (div_lt_iff₀ hδc).1 hN_gt]

/-- Outer 1D grid `{0, δx, ..., ⌊λ_0 / δx⌋ δx}` for `x̄`. -/
noncomputable def alg1XGrid {M : ℕ} (P : SystemParams M) (δx : ℝ) : Finset ℝ := by
  classical
  exact (Finset.range (Nat.floor (P.totalUserDensity / δx) + 1)).image fun kx : ℕ => (kx : ℝ) * δx

/-- Inner 1D grid `{y_d(x̄) + ky δy | 0 ≤ ky ≤ ⌊(y_u(x̄) - y_d(x̄)) / δy⌋}` for `ȳ`. -/
noncomputable def alg1YGrid {M : ℕ} [NeZero M] (P : SystemParams M) (xbar δy : ℝ) : Finset ℝ := by
  classical
  exact (Finset.range (Nat.floor ((yUpperBound P xbar - yLowerBound P xbar) / δy) + 1)).image
    fun ky : ℕ => yLowerBound P xbar + (ky : ℝ) * δy

/-- Two-dimensional search grid `{(x̄, ȳ)}` evaluated by Algorithm 1. -/
noncomputable def alg1Grid {M : ℕ} [NeZero M] (P : SystemParams M) (δx δy : ℝ) :
    Finset (ℝ × ℝ) := by
  classical
  exact (alg1XGrid P δx).biUnion fun xbar => (alg1YGrid P xbar δy).image fun ybar => (xbar, ybar)

/-- Rescaled offloading score `U(x̄, ȳ) = (λ_0 - x̄) ℱ(c | x̄, ȳ)` evaluated on the 2D grid. -/
noncomputable def alg1Score {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (c : Fin M → ℝ) : ℝ :=
  (P.totalUserDensity - xbar) * generalSubObj P xbar ybar c

@[simp]
theorem alg1Score_apply {M : ℕ} (P : SystemParams M) (xbar ybar : ℝ) (c : Fin M → ℝ) :
    alg1Score P xbar ybar c = (P.totalUserDensity - xbar) * generalSubObj P xbar ybar c := by
  rw [alg1Score]

/-- Feasibility enclosure and cardinality bound for the 2D grid of Algorithm 1. -/
theorem alg1Grid_bounds_and_card {M : ℕ} [NeZero M] (P : SystemParams M) {δx δy : ℝ}
    (hδx : 0 < δx) (hδy : 0 < δy) :
    (∀ p ∈ alg1Grid P δx δy, 0 ≤ p.1 ∧ p.1 ≤ P.totalUserDensity ∧
      yLowerBound P p.1 ≤ p.2 ∧ p.2 ≤ yUpperBound P p.1) ∧
    (alg1Grid P δx δy).card ≤
      (Nat.floor (P.totalUserDensity / δx) + 1) *
        (Nat.floor ((∑ m, P.biasWeight m * P.userDensity m) / δy) + 1) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨xbar, ybar⟩ hmem
    rw [alg1Grid, Finset.mem_biUnion] at hmem; obtain ⟨x', hx', hy'⟩ := hmem
    rw [Finset.mem_image] at hy'; obtain ⟨y', hy'_m, hpair⟩ := hy'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rw [alg1XGrid, Finset.mem_image] at hx'; obtain ⟨kx, hkx, rfl⟩ := hx'
    rw [Finset.mem_range, Nat.lt_succ_iff] at hkx
    have htot_nn : 0 ≤ P.totalUserDensity := by
      rw [P.totalUserDensity_def]; exact Finset.sum_nonneg fun m _ => (P.userDensity_pos m).le
    have hx0 : 0 ≤ (kx : ℝ) * δx := mul_nonneg (Nat.cast_nonneg kx) hδx.le
    have hx1 : (kx : ℝ) * δx ≤ P.totalUserDensity := (le_div_iff₀ hδx).1
      ((Nat.cast_le.2 hkx).trans (Nat.floor_le (div_nonneg htot_nn hδx.le)))
    rw [alg1YGrid, Finset.mem_image] at hy'_m; obtain ⟨ky, hky, rfl⟩ := hy'_m
    rw [Finset.mem_range, Nat.lt_succ_iff] at hky
    have hyd_le := yLowerBound_le_yUpperBound P hx0 hx1
    have hle := (Nat.cast_le.2 hky).trans (Nat.floor_le (div_nonneg (sub_nonneg.2 hyd_le) hδy.le))
    exact ⟨hx0, hx1, le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg ky) hδy.le),
      by linarith [(le_div_iff₀ hδy).1 hle]⟩
  · have hx_card : (alg1XGrid P δx).card ≤ Nat.floor (P.totalUserDensity / δx) + 1 := by
      rw [alg1XGrid]; exact Finset.card_image_le.trans (by simp)
    have hy_card : ∀ xbar ∈ alg1XGrid P δx,
        ((alg1YGrid P xbar δy).image fun ybar => (xbar, ybar)).card ≤
          Nat.floor ((∑ m, P.biasWeight m * P.userDensity m) / δy) + 1 := by
      intro xbar hxbar; rw [alg1XGrid, Finset.mem_image] at hxbar; obtain ⟨kx, _, rfl⟩ := hxbar
      have hyd_nn : 0 ≤ yLowerBound P ((kx : ℝ) * δx) := by
        rw [yLowerBound_def]; exact mul_nonneg
          (Finset.le_inf' Finset.univ_nonempty _ fun m _ => (P.biasWeight_pos m).le)
          (mul_nonneg (Nat.cast_nonneg kx) hδx.le)
      have hyu_le : yUpperBound P ((kx : ℝ) * δx) ≤ ∑ m, P.biasWeight m * P.userDensity m := by
        rw [yUpperBound_def]; exact min_le_right _ _
      have hfl := Nat.floor_mono (div_le_div_of_nonneg_right
        (by linarith : yUpperBound P ((kx : ℝ) * δx) - yLowerBound P ((kx : ℝ) * δx) ≤
          ∑ m, P.biasWeight m * P.userDensity m) hδy.le)
      refine Finset.card_image_le.trans ?_
      rw [alg1YGrid]
      exact (Finset.card_image_le.trans (by simp)).trans (Nat.add_le_add_right hfl 1)
    exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum hy_card).trans
      (by simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hx_card))

/-- Exact polynomial identity for the per-iteration floating-point operation count of the
gradient-projection direction update. -/
theorem gradProj_flop_count_eq (M : ℕ) :
    (2 / 3 : ℝ) * 2 ^ 3 + 8 * (M : ℝ) * 2 ^ 2 + 8 * (M : ℝ) * 2 ^ 3 + 2 * (M : ℝ) ^ 2 =
      2 * (M : ℝ) ^ 2 + 96 * (M : ℝ) + 16 / 3 := by ring

/-- Explicit dominance bound matching `O(3 M^2 + 192 M)` for every `M ≥ 1`. -/
theorem gradProj_flop_count_le_bigO (M : ℕ) [NeZero M] :
    (2 / 3 : ℝ) * 2 ^ 3 + 8 * (M : ℝ) * 2 ^ 2 + 8 * (M : ℝ) * 2 ^ 3 + 2 * (M : ℝ) ^ 2 ≤
      3 * (M : ℝ) ^ 2 + 192 * (M : ℝ) := by
  rw [gradProj_flop_count_eq]
  have hM : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  nlinarith

/-- Joint intended-domain witness for `M = 2` with distinct trust biases `B = (0.1, 0.9)`. -/
theorem exists_biased_generalOptimization_fin2 :
    ∃ (P : SystemParams 2) (c : Fin 2 → ℝ) (xbar ybar : ℝ),
      IsUnit (constraintMatrix P * (constraintMatrix P)ᵀ) ∧
      (∀ m, 0 < c m) ∧ P.IsFeasibleCache c ∧
      ∑ m, c m = xbar ∧ ∑ m, P.biasWeight m * c m = ybar ∧
      0 < ybar ∧ xbar < P.totalUserDensity ∧
      (∀ d : Fin 2 → ℝ, d ≠ 0 → dotProduct d (generalHessianMatrix P xbar ybar c *ᵥ d) < 0) ∧
      StrictConcaveOn ℝ
        {z | P.IsFeasibleCache z ∧ ∑ m, z m = xbar ∧ ∑ m, P.biasWeight m * z m = ybar}
        (generalSubObj P xbar ybar) := by
  let P : SystemParams 2 :=
    { userDensity := ![0.02, 0.02], trustBias := ![0.1, 0.9], d2dPower := 0.0316, bsPower := 0.1,
      bsDensity := 0.0001, pathLossExp := 3, maxDist := 15, sirThreshold := 2,
      userDensity_pos := by intro m; fin_cases m <;> norm_num,
      trustBias_pos := by intro m; fin_cases m <;> norm_num,
      sum_trustBias_eq_one := by simp [Fin.sum_univ_two]; norm_num,
      d2dPower_pos := by norm_num, bsPower_pos := by norm_num, bsDensity_nonneg := by norm_num,
      two_lt_pathLossExp := by norm_num, maxDist_pos := by norm_num,
      sirThreshold_pos := by norm_num }
  let c : Fin 2 → ℝ := ![0.01, 0.01]
  have hUnit := isUnit_constraintGram_of_trustBias_ne P (m₁ := 0) (m₂ := 1) (by norm_num [P])
  have hc_pos : ∀ m, 0 < c m := by intro m; fin_cases m <;> norm_num [c]
  have hc_feas : P.IsFeasibleCache c := by
    rw [P.isFeasibleCache_iff]; intro m; fin_cases m <;> constructor <;> norm_num [P, c]
  have hy_pos : 0 < ∑ m, P.biasWeight m * c m := Finset.sum_pos
    (fun m _ => mul_pos (P.biasWeight_pos m) (hc_pos m)) Finset.univ_nonempty
  have hx_lt : ∑ m, c m < P.totalUserDensity := by
    simp [P.totalUserDensity_def, Fin.sum_univ_two, P, c]; norm_num
  exact ⟨P, c, ∑ m, c m, ∑ m, P.biasWeight m * c m, hUnit, hc_pos, hc_feas, rfl, rfl, hy_pos,
    hx_lt, fun d hd => generalHessianMatrix_negDef P hy_pos hx_lt (fun m => (hc_pos m).le) hd,
    strictConcaveOn_generalSubObj P hy_pos hx_lt⟩

private lemma rpow_two_thirds_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (h : y ^ 3 < x ^ 2) :
    y < x ^ ((2 : ℝ) / 3) := by
  have h1 := Real.rpow_lt_rpow (pow_pos hy 3).le h (by norm_num : (0 : ℝ) < 1 / 3)
  rw [← Real.rpow_natCast y 3, ← Real.rpow_mul hy.le,
    show (3 : ℕ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast x 2, ← Real.rpow_mul hx,
    show (2 : ℕ) * ((1 : ℝ) / 3) = 2 / 3 by norm_num] at h1
  exact h1

private lemma rpow_two_thirds_gt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 < y ^ 3) :
    x ^ ((2 : ℝ) / 3) < y := by
  have h1 := Real.rpow_lt_rpow (sq_nonneg x) h (by norm_num : (0 : ℝ) < 1 / 3)
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx,
    show (2 : ℕ) * ((1 : ℝ) / 3) = 2 / 3 by norm_num,
    ← Real.rpow_natCast y 3, ← Real.rpow_mul hy,
    show (3 : ℕ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
  exact h1

/-- Compiling counterexample showing that omitting `(λ_0 - x̄)` in Eq. (53) (`arXiv:1908.00786v1`,
line 670) causes the full-caching point `c = λ` (`totalOffloadingGain = 0`) to achieve a strictly
larger `generalSubObj` value (`> 0.032`) than any feasible allocation with `∑ c_m ≤ 0.02`, including
`c₁ = (0.01, 0.01)` which has strictly positive offloading gain. -/
theorem errata_P3_missing_ur_factor_counterexample :
    ∃ (P : SystemParams 2) (c₁ : Fin 2 → ℝ),
      (∀ m, 0 < c₁ m) ∧ P.IsFeasibleCache c₁ ∧ ∑ m, c₁ m < P.totalUserDensity ∧
      (∀ c, P.IsFeasibleCache c → ∑ m, c m ≤ ∑ m, c₁ m →
        generalSubObj P (∑ m, c m) (∑ m, P.biasWeight m * c m) c ≤ 0.02 ∧
        0.032 < generalSubObj P P.totalUserDensity
          (∑ m, P.biasWeight m * P.userDensity m) P.userDensity) ∧
      P.totalOffloadingGain P.userDensity = 0 ∧ 0 < P.totalOffloadingGain c₁ := by
  let P : SystemParams 2 :=
    { userDensity := ![0.02, 0.02], trustBias := ![0.1, 0.9], d2dPower := 0.0316, bsPower := 0.1
      bsDensity := 0.0001, pathLossExp := 3, maxDist := 0.5, sirThreshold := 2
      userDensity_pos := by intro m; fin_cases m <;> norm_num
      trustBias_pos := by intro m; fin_cases m <;> norm_num
      sum_trustBias_eq_one := by simp [Fin.sum_univ_two]; norm_num
      d2dPower_pos := by norm_num, bsPower_pos := by norm_num, bsDensity_nonneg := by norm_num
      two_lt_pathLossExp := by norm_num, maxDist_pos := by norm_num
      sirThreshold_pos := by norm_num }
  let c₁ : Fin 2 → ℝ := ![0.01, 0.01]
  have hc₁_pos : ∀ m, 0 < c₁ m := by intro m; fin_cases m <;> norm_num [c₁]
  have hc₁_feas : P.IsFeasibleCache c₁ :=
    (P.isFeasibleCache_iff c₁).2 fun m => by fin_cases m <;> constructor <;> norm_num [P, c₁]
  have hx₁_sum : ∑ m, c₁ m = 0.02 := by simp [Fin.sum_univ_two, c₁]; norm_num
  have htot : P.totalUserDensity = 0.04 := by
    simp [P.totalUserDensity_def, Fin.sum_univ_two, P]; norm_num
  have hx₁_lt : ∑ m, c₁ m < P.totalUserDensity := by linarith
  have hv0_gt : (0.21 : ℝ) < P.biasWeight 0 := by
    rw [P.biasWeight_def]; change (0.21 : ℝ) < (0.1 : ℝ) ^ ((2 : ℝ) / 3)
    exact rpow_two_thirds_lt (by norm_num) (by norm_num) (by norm_num)
  have hv_le1 : ∀ m : Fin 2, P.biasWeight m ≤ 1 := fun m => by
    rw [P.biasWeight_def]
    refine Real.rpow_le_one (P.trustBias_pos m).le ?_ (by norm_num [P])
    fin_cases m <;> norm_num [P]
  have hv_min : ∀ m : Fin 2, (0.21 : ℝ) < P.biasWeight m := fun m => by
    fin_cases m
    · exact hv0_gt
    · refine hv0_gt.trans ?_
      rw [P.biasWeight_def, P.biasWeight_def]
      exact Real.rpow_lt_rpow (P.trustBias_pos 0).le (by norm_num [P]) (by norm_num [P])
  have hthetaB_le : thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp ≤ 12 := by
    rw [thetaB_def]
    have hα : P.pathLossExp = 3 := rfl
    have hfac1 : (P.sirThreshold * (P.bsPower / P.d2dPower)) ^ ((2 : ℝ) / P.pathLossExp) ≤ 4 := by
      rw [hα]
      have hbase : P.sirThreshold * (P.bsPower / P.d2dPower) ≤ (2 : ℝ) ^ (3 : ℕ) := by
        norm_num [P]
      calc (P.sirThreshold * (P.bsPower / P.d2dPower)) ^ ((2 : ℝ) / 3)
          ≤ ((2 : ℝ) ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow (by norm_num [P]) hbase (by norm_num)
        _ = 4 := by
            rw [← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
            norm_num
    have hint_split : ∫ u in Ioi (0 : ℝ), (1 + u ^ (P.pathLossExp / 2))⁻¹ =
        (∫ u in Ioc (0 : ℝ) 1, (1 + u ^ (P.pathLossExp / 2))⁻¹) +
          ∫ u in Ioi (1 : ℝ), (1 + u ^ (P.pathLossExp / 2))⁻¹ := by
      have hint_all := integrableOn_inv_one_add_rpow P.two_lt_pathLossExp
      rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)] at hint_all ⊢
      exact MeasureTheory.setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_all.mono_set Set.subset_union_left) (hint_all.mono_set Set.subset_union_right)
    have hint1 : ∫ u in Ioc (0 : ℝ) 1, (1 + u ^ (P.pathLossExp / 2))⁻¹ ≤ 1 := by
      have hi1 : IntegrableOn (fun u : ℝ => (1 + u ^ (P.pathLossExp / 2))⁻¹) (Ioc 0 1) volume :=
        (integrableOn_inv_one_add_rpow P.two_lt_pathLossExp).mono_set Ioc_subset_Ioi_self
      calc ∫ u in Ioc (0 : ℝ) 1, (1 + u ^ (P.pathLossExp / 2))⁻¹
          ≤ ∫ _u in Ioc (0 : ℝ) 1, (1 : ℝ) := by
            refine MeasureTheory.setIntegral_mono_on hi1 (integrableOn_const (by simp))
              measurableSet_Ioc fun u hu => ?_
            have hup : 0 ≤ u ^ (P.pathLossExp / 2) := Real.rpow_nonneg hu.1.le _
            exact inv_le_one_of_one_le₀ (by linarith)
        _ = 1 := by simp
    have hint2 : ∫ u in Ioi (1 : ℝ), (1 + u ^ (P.pathLossExp / 2))⁻¹ ≤ 2 := by
      have hi2 : IntegrableOn (fun u : ℝ => (1 + u ^ (P.pathLossExp / 2))⁻¹) (Ioi 1) volume :=
        (integrableOn_inv_one_add_rpow P.two_lt_pathLossExp).mono_set (Ioi_subset_Ioi zero_le_one)
      have hir : IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      calc ∫ u in Ioi (1 : ℝ), (1 + u ^ (P.pathLossExp / 2))⁻¹
          ≤ ∫ u in Ioi (1 : ℝ), u ^ (-(3 / 2 : ℝ)) := by
            refine MeasureTheory.setIntegral_mono_on hi2 hir measurableSet_Ioi fun u hu => ?_
            have hu1 : (1 : ℝ) < u := hu
            have hu0 : 0 < u := zero_lt_one.trans hu1
            rw [hα, Real.rpow_neg hu0.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hu0 _) (by linarith)
        _ = 2 := by
            rw [integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one]
            norm_num
    have hint_le : ∫ u in Ioi (0 : ℝ), (1 + u ^ (P.pathLossExp / 2))⁻¹ ≤ 3 := by linarith
    have hint_nn : 0 ≤ ∫ u in Ioi (0 : ℝ), (1 + u ^ (P.pathLossExp / 2))⁻¹ :=
      (integral_Ioi_inv_one_add_rpow_pos le_rfl P.two_lt_pathLossExp).le
    nlinarith
  set yTop := ∑ m, P.biasWeight m * P.userDensity m
  have hyTop_pos : 0 < yTop :=
    Finset.sum_pos (fun m _ => mul_pos (P.biasWeight_pos m) (P.userDensity_pos m))
      Finset.univ_nonempty
  have hyTop_le : yTop ≤ 0.04 := by
    calc yTop = P.biasWeight 0 * 0.02 + P.biasWeight 1 * 0.02 := by
          simp [yTop, Fin.sum_univ_two, P]
      _ ≤ 1 * 0.02 + 1 * 0.02 := by linarith [hv_le1 0, hv_le1 1]
      _ = 0.04 := by norm_num
  have hrho_top : ∀ m : Fin 2, generalActiveRatio P P.totalUserDensity yTop m = 0 := fun m => by
    rw [generalActiveRatio_def]; dsimp only
    simp only [sub_self, mul_zero, zero_div, zero_mul, zero_add, add_zero, Real.one_rpow, one_mul]
    set X := (7 / 2 : ℝ) * yTop / (P.biasWeight m *
        (1 - Real.exp (-Real.pi * P.maxDist ^ 2 * (yTop / P.biasWeight m)))) *
      Real.pi * P.maxDist ^ 2
    have hX_pos : 0 < X := mul_pos (mul_pos (div_pos (mul_pos (by norm_num) hyTop_pos)
      (mul_pos (P.biasWeight_pos m) (expFactor_pos P hyTop_pos m))) Real.pi_pos)
      (sq_pos_of_pos P.maxDist_pos)
    have hreg := TauCeti.regularizedGamma_pos (by norm_num : (0 : ℝ) < 7 / 2) hX_pos
    rw [TauCeti.regularizedGamma_eq_div] at hreg
    have hgam_ne : TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) X ≠ 0 :=
      (div_ne_zero_iff.1 hreg.ne').1
    rw [div_self hgam_ne, sub_self]
  have hphi_top_lt : ∀ m : Fin 2,
      generalPhiTerm P P.totalUserDensity yTop m (P.userDensity m) < 0.2 := fun m => by
    rw [generalPhiTerm_def, hrho_top m, zero_mul, zero_mul, add_zero]
    have hdiv_lt : yTop / P.biasWeight m < 0.04 / 0.21 := by
      rw [div_lt_div_iff₀ (P.biasWeight_pos m) (by norm_num)]
      nlinarith [hv_min m]
    have hB_le :
        P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp ≤ 0.0012 := by
      calc P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp
          = 0.0001 * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp := rfl
        _ ≤ 0.0001 * 12 := mul_le_mul_of_nonneg_left hthetaB_le (by norm_num)
        _ = 0.0012 := by norm_num
    have hpiR : Real.pi * P.maxDist ^ 2 < 1 := by
      have hm : P.maxDist = 0.5 := rfl
      rw [hm]; nlinarith [Real.pi_lt_four]
    have hsum_pos : 0 < yTop / P.biasWeight m +
        P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp :=
      add_pos_of_pos_of_nonneg (div_pos hyTop_pos (P.biasWeight_pos m))
        (mul_nonneg P.bsDensity_nonneg
          (thetaB_pos P.sirThreshold_pos P.bsPower_pos P.d2dPower_pos P.two_lt_pathLossExp).le)
    have hsum_lt : yTop / P.biasWeight m +
        P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp < 0.2 := by linarith
    calc Real.pi * P.maxDist ^ 2 * (yTop / P.biasWeight m +
          P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp)
        < 1 * 0.2 := mul_lt_mul' hpiR.le hsum_lt hsum_pos.le zero_lt_one
      _ = 0.2 := one_mul _
  have hf_lb : ∀ {t : ℝ}, 0 < t → t < 0.2 → (0.8 : ℝ) < successKernel t := fun {t} ht0 ht2 => by
    rw [successKernel_of_ne_zero ht0.ne']
    have hexp_le : Real.exp (-t) ≤ (1 + t)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp t])
    have hinv : t / (1 + t) ≤ 1 - Real.exp (-t) := by
      have h1 : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [(by linarith : 1 + t ≠ 0)]; ring
      linarith
    have hlb : (1 + t)⁻¹ ≤ (1 - Real.exp (-t)) / t := by
      calc (1 + t)⁻¹ = (t / (1 + t)) / t := by field_simp [ht0.ne']
        _ ≤ (1 - Real.exp (-t)) / t := div_le_div_of_nonneg_right hinv ht0.le
    have h08 : (0.8 : ℝ) < (1 + t)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith
    linarith
  have htop_gt : 0.032 < generalSubObj P P.totalUserDensity yTop P.userDensity := by
    have hterm_gt : ∀ m : Fin 2, 0.8 * P.userDensity m <
        P.userDensity m * successKernel
          (generalPhiTerm P P.totalUserDensity yTop m (P.userDensity m)) := fun m => by
      have hpos := generalPhiTerm_pos P hyTop_pos le_rfl (P.userDensity_pos m).le m
      nlinarith [hf_lb hpos (hphi_top_lt m), P.userDensity_pos m]
    have hsum : 0.8 * P.userDensity 0 + 0.8 * P.userDensity 1 <
        generalSubObj P P.totalUserDensity yTop P.userDensity := by
      rw [generalSubObj_def, Fin.sum_univ_two]; linarith [hterm_gt 0, hterm_gt 1]
    have hlam : 0.8 * P.userDensity 0 + 0.8 * P.userDensity 1 = 0.032 := by
      norm_num [P]
    rw [← hlam]; exact hsum
  have hf_le1 : ∀ {t : ℝ}, 0 ≤ t → successKernel t ≤ 1 := fun {t} ht => by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · rw [successKernel_of_ne_zero ht_pos.ne', div_le_one ht_pos]
      linarith [Real.add_one_le_exp (-t)]
  refine ⟨P, c₁, hc₁_pos, hc₁_feas, hx₁_lt, fun c hc hsum => ⟨?_, htop_gt⟩, ?_, ?_⟩
  · have hcb := (P.isFeasibleCache_iff c).1 hc
    set x := ∑ m, c m; set y := ∑ m, P.biasWeight m * c m
    have hx_le_tot : x ≤ P.totalUserDensity := hsum.trans (le_of_lt hx₁_lt)
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun m _ =>
        mul_nonneg (P.biasWeight_pos m).le (hcb m).1) with hy0 | hy_pos
    · have hc0 : ∀ m, c m = 0 := fun m => (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
          fun k _ => mul_nonneg (P.biasWeight_pos k).le (hcb k).1).1 hy0.symm m
          (Finset.mem_univ m))).resolve_left (P.biasWeight_pos m).ne'
      rw [generalSubObj_def]
      simp [hc0]; norm_num
    · rw [generalSubObj_def]
      calc ∑ m, c m * successKernel (generalPhiTerm P x y m (c m))
          ≤ ∑ m, c m * 1 := Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
            (hf_le1 (generalPhiTerm_pos P hy_pos hx_le_tot (hcb m).1 m).le) (hcb m).1
        _ ≤ 0.02 := by simpa [x, hx₁_sum] using hsum
  · rw [P.totalOffloadingGain_eq_sub_mul, totalCacheDensity_def, ← P.totalUserDensity_def,
      sub_self, zero_mul]
  · have hy₁ : 0 < ∑ m, P.biasWeight m * c₁ m := Finset.sum_pos
      (fun m _ => mul_pos (P.biasWeight_pos m) (hc₁_pos m)) Finset.univ_nonempty
    rw [totalOffloadingGain_eq_generalSubObj P hc₁_pos rfl rfl hx₁_lt.le, generalSubObj_def]
    have hsub : 0 < P.totalUserDensity - ∑ m, c₁ m := sub_pos.2 hx₁_lt
    have hsum_pos : 0 < ∑ m, c₁ m * successKernel
        (generalPhiTerm P (∑ k, c₁ k) (∑ k, P.biasWeight k * c₁ k) m (c₁ m)) := by
      refine Finset.sum_pos (fun m _ => ?_) Finset.univ_nonempty
      have hphi := generalPhiTerm_pos P hy₁ hx₁_lt.le (hc₁_pos m).le m
      rw [successKernel_of_ne_zero hphi.ne']
      exact mul_pos (hc₁_pos m) (div_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))) hphi)
    exact mul_pos (mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos)) hsub) hsum_pos

/-- Compiling counterexample showing that the unshifted grid step `1 * δy` in Algorithm 1
(`arXiv:1908.00786v1`, line 686) lies strictly below `yLowerBound P xbar` (while still inside
`1 ≤ ⌊(y_u - y_d) / δy⌋`), so no feasible allocation can realize `∑ v_m c_m = δy`. -/
theorem errata_alg0_yGrid_missing_offset_counterexample :
    ∃ (P : SystemParams 2) (xbar δy : ℝ),
      0 < xbar ∧ xbar < P.totalUserDensity ∧ 0 < δy ∧
      1 ≤ Nat.floor ((yUpperBound P xbar - yLowerBound P xbar) / δy) ∧
      (1 : ℝ) * δy < yLowerBound P xbar ∧
      ¬ ∃ c : Fin 2 → ℝ, P.IsFeasibleCache c ∧ ∑ m, c m = xbar ∧
        ∑ m, P.biasWeight m * c m = (1 : ℝ) * δy := by
  let P : SystemParams 2 :=
    { userDensity := ![0.02, 0.02], trustBias := ![0.1, 0.9], d2dPower := 0.0316, bsPower := 0.1
      bsDensity := 0.0001, pathLossExp := 3, maxDist := 15, sirThreshold := 2
      userDensity_pos := by intro m; fin_cases m <;> norm_num
      trustBias_pos := by intro m; fin_cases m <;> norm_num
      sum_trustBias_eq_one := by simp [Fin.sum_univ_two]; norm_num
      d2dPower_pos := by norm_num, bsPower_pos := by norm_num, bsDensity_nonneg := by norm_num
      two_lt_pathLossExp := by norm_num, maxDist_pos := by norm_num
      sirThreshold_pos := by norm_num }
  have hv0_gt : (0.21 : ℝ) < P.biasWeight 0 := by
    rw [P.biasWeight_def]; change (0.21 : ℝ) < (0.1 : ℝ) ^ ((2 : ℝ) / 3)
    exact rpow_two_thirds_lt (by norm_num) (by norm_num) (by norm_num)
  have hv0_lt : P.biasWeight 0 < 0.25 := by
    rw [P.biasWeight_def]; change (0.1 : ℝ) ^ ((2 : ℝ) / 3) < (0.25 : ℝ)
    exact rpow_two_thirds_gt (by norm_num) (by norm_num) (by norm_num)
  have hv1_gt : (0.9 : ℝ) < P.biasWeight 1 := by
    rw [P.biasWeight_def]; change (0.9 : ℝ) < (0.9 : ℝ) ^ ((2 : ℝ) / 3)
    exact rpow_two_thirds_lt (by norm_num) (by norm_num) (by norm_num)
  have hv0_lt_v1 : P.biasWeight 0 < P.biasWeight 1 := by linarith
  have hyd_eq : yLowerBound P 0.02 = P.biasWeight 0 * 0.02 := by
    rw [yLowerBound_def]; congr 1
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.le_inf' Finset.univ_nonempty _ fun m _ => by fin_cases m <;> dsimp <;> linarith)
  have hyu_eq : yUpperBound P 0.02 = P.biasWeight 1 * 0.02 := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun m : Fin 2 => P.biasWeight m) =
        P.biasWeight 1 :=
      le_antisymm
        (Finset.sup'_le Finset.univ_nonempty _ fun m _ => by fin_cases m <;> dsimp <;> linarith)
        (Finset.le_sup' _ (Finset.mem_univ 1))
    rw [yUpperBound_def, hsup]
    have hsum_lam : P.biasWeight 1 * 0.02 ≤ ∑ m, P.biasWeight m * P.userDensity m := by
      rw [Fin.sum_univ_two, show P.userDensity 0 = 0.02 from rfl,
        show P.userDensity 1 = 0.02 from rfl]
      nlinarith [P.biasWeight_pos 0]
    exact min_eq_left hsum_lam
  have hstep1 : 1 ≤ Nat.floor ((yUpperBound P 0.02 - yLowerBound P 0.02) / 0.001) :=
    Nat.le_floor (by rw [hyd_eq, hyu_eq]; push_cast; rw [le_div_iff₀ (by norm_num)]; linarith)
  have hlt_yd : (1 : ℝ) * 0.001 < yLowerBound P 0.02 := by rw [hyd_eq]; linarith
  have htot : P.totalUserDensity = 0.04 := by
    simp [P.totalUserDensity_def, Fin.sum_univ_two, P]; norm_num
  refine ⟨P, 0.02, 0.001, by norm_num, by linarith, by norm_num, hstep1, hlt_yd, ?_⟩
  rintro ⟨c, hc, hx, hy⟩
  linarith [(weightedCacheDensity_mem_yBounds P hc hx).1, hy]

end

end Papers.arxiv_1908_00786
