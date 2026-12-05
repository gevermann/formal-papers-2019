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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1908_00786.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unbiased D2D Caching Optimization and Water-Filling Solution

Optimization of multi-group D2D-assisted caching in the unbiased regime (`B_m = B_k`), covering
two-stage decomposition (`𝒫2`, `𝒫2.1`, `𝒫2.2`), calculus of `successKernel`, negative-definiteness
of the diagonal Hessian and strict concavity of `𝒫2.1`, KKT optimality, the clipped water-filling
closed-form allocation, and the 1D search step count bound (`arXiv:1908.00786v1`, Section IV-A).

## Main declarations

- `Papers.arxiv_1908_00786.IsUnbiased`, `Papers.arxiv_1908_00786.unbiasedActiveRatio`,
  `Papers.arxiv_1908_00786.unbiasedPhiTerm`, `Papers.arxiv_1908_00786.unbiasedSubObj`:
  equal-bias regime and simplified objective components (Eqs. (32)–(36)).
- `Papers.arxiv_1908_00786.successKernelDeriv`,
  `Papers.arxiv_1908_00786.successKernelSecondDeriv`,
  `Papers.arxiv_1908_00786.unbiasedHessianEntry`,
  `Papers.arxiv_1908_00786.strictConcaveOn_unbiasedSubObj`: derivatives of `f(t)`, negative
  definite diagonal Hessian, and strict concavity (Eqs. (37)–(39)).
- `Papers.arxiv_1908_00786.unbiasedGradComponent`, `Papers.arxiv_1908_00786.waterFillCache`,
  `Papers.arxiv_1908_00786.waterFillCache_isUniqueGlobalMax`,
  `Papers.arxiv_1908_00786.waterFillLevel_closedForm_dichotomy`,
  `Papers.arxiv_1908_00786.unbiasedSearchSteps`: KKT stationarity, water-filling global
  maximizer, piecewise closed form, and 1D grid step count (Eqs. (40)–(46), line 604).
- `Papers.arxiv_1908_00786.errata_P22_missing_ur_factor_counterexample`,
  `Papers.arxiv_1908_00786.errata_diff2rd_exponent_counterexample`,
  `Papers.arxiv_1908_00786.errata_unbiasedKKT_missing_boxMultipliers_counterexample`,
  `Papers.arxiv_1908_00786.errata_gradLowerBound_expSign_counterexample`: counterexamples to
  Section IV-A display typos.

## Formalization notes

Compiling counterexamples document four Section IV-A display typos (`arXiv:1908.00786v1`, lines
523, 550, 561, and 572): omitted `(λ_0 - x̄)` in Eq. (36), `-e^{-φ_m} φ_m^2 / φ_m^3` in Eq. (39),
omitted box multipliers in the unclipped KKT display Eq. (41) (line 561), and
`e^{φ_m}` / `g(c_m) ≥ e^{φ_m}` in Eq. (44) (line 572). Strict negative definiteness of the Hessian
requires `x̄ < λ_0` (`ρ > 0`), since the Hessian vanishes identically at `x̄ = λ_0`. Corrected
identities and global optimality hold under standard Lean axioms; see `README.md`
(`## Formalization Notes`).
-/

namespace Papers.arxiv_1908_00786

open Filter Set Topology

public section

/-- Unbiased trust regime `B_m = B_k` for all user groups `m, k`. -/
def IsUnbiased {M : ℕ} (P : SystemParams M) : Prop := ∀ m k, P.trustBias m = P.trustBias k

@[simp] theorem isUnbiased_iff {M : ℕ} (P : SystemParams M) :
    IsUnbiased P ↔ ∀ m k, P.trustBias m = P.trustBias k := by rw [IsUnbiased]

theorem IsUnbiased.biasWeight_eq {M : ℕ} {P : SystemParams M} (hU : IsUnbiased P) (m k : Fin M) :
    P.biasWeight m = P.biasWeight k := by
  rw [SystemParams.biasWeight_def, SystemParams.biasWeight_def, (isUnbiased_iff P).mp hU m k]

theorem IsUnbiased.trustBias_eq_inv_card {M : ℕ} {P : SystemParams M}
    (hU : IsUnbiased P) (m : Fin M) : P.trustBias m = (M : ℝ)⁻¹ := by
  have hsum := P.sum_trustBias_eq_one
  have hc : ∑ k, P.trustBias k = ∑ _k : Fin M, P.trustBias m :=
    Finset.sum_congr rfl fun k _ => (isUnbiased_iff P).mp hU k m
  rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at hsum
  exact eq_inv_of_mul_eq_one_left hsum

/-- Group-independent active UT ratio `ρ` in the unbiased regime (`Eq. (34)`). -/
noncomputable def unbiasedActiveRatio {M : ℕ} (P : SystemParams M) (xbar : ℝ) : ℝ :=
  let ex := 1 - Real.exp (-Real.pi * P.maxDist ^ 2 * xbar)
  let ur := P.totalUserDensity - xbar
  1 - (1 + ur / ((7 / 2 : ℝ) * xbar) * ex) ^ (-(7 / 2 : ℝ)) *
    (TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
        ((ur + (7 / 2 : ℝ) * xbar / ex) * Real.pi * P.maxDist ^ 2) /
      TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
        (((7 / 2 : ℝ) * xbar / ex) * Real.pi * P.maxDist ^ 2))

theorem unbiasedActiveRatio_def {M : ℕ} (P : SystemParams M) (xbar : ℝ) :
    unbiasedActiveRatio P xbar =
      let ex := 1 - Real.exp (-Real.pi * P.maxDist ^ 2 * xbar)
      let ur := P.totalUserDensity - xbar
      1 - (1 + ur / ((7 / 2 : ℝ) * xbar) * ex) ^ (-(7 / 2 : ℝ)) *
        (TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
            ((ur + (7 / 2 : ℝ) * xbar / ex) * Real.pi * P.maxDist ^ 2) /
          TauCeti.lowerIncompleteGamma (7 / 2 : ℝ)
            (((7 / 2 : ℝ) * xbar / ex) * Real.pi * P.maxDist ^ 2)) := by rw [unbiasedActiveRatio]

/-- Simplified interference exponent `φ_m = π R^2 (x̄ + λ_B θ_B + c_m ρ θ_I)` (`line 506`). -/
noncomputable def unbiasedPhiTerm {M : ℕ} (P : SystemParams M) (xbar cm : ℝ) : ℝ :=
  Real.pi * P.maxDist ^ 2 *
    (xbar + P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp +
      cm * unbiasedActiveRatio P xbar * thetaI P.sirThreshold P.pathLossExp)

theorem unbiasedPhiTerm_def {M : ℕ} (P : SystemParams M) (xbar cm : ℝ) :
    unbiasedPhiTerm P xbar cm =
      Real.pi * P.maxDist ^ 2 *
        (xbar + P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp +
          cm * unbiasedActiveRatio P xbar * thetaI P.sirThreshold P.pathLossExp) := by
  rw [unbiasedPhiTerm]

/-- Fixed-sum subproblem objective `ℱ(c | x = x̄) = ∑_m c_m f(φ_m)` (`Eq. (33a)`). -/
noncomputable def unbiasedSubObj {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ) : ℝ :=
  ∑ m, c m * successKernel (unbiasedPhiTerm P xbar (c m))

theorem unbiasedSubObj_def {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ) :
    unbiasedSubObj P xbar c = ∑ m, c m * successKernel (unbiasedPhiTerm P xbar (c m)) := by
  rw [unbiasedSubObj]

/-- Unbiased association probability `(c_m / x̄) (1 - exp(-π R^2 x̄))`. -/
theorem assocProb_eq_of_isUnbiased {M : ℕ} {P : SystemParams M} {c : Fin M → ℝ} {xbar : ℝ}
    (hU : IsUnbiased P) (hc : ∀ k, 0 < c k) (hsum : ∑ k, c k = xbar) (m : Fin M) :
    P.assocProb c m = (c m / xbar) * (1 - Real.exp (-Real.pi * P.maxDist ^ 2 * xbar)) := by
  have hxbar : 0 < xbar := hsum ▸ Finset.sum_pos (fun k _ => hc k) ⟨m, Finset.mem_univ m⟩
  have hweight : P.weightedCacheDensity c = P.biasWeight m * xbar := by
    rw [SystemParams.weightedCacheDensity_def, ← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hU.biasWeight_eq i m]
  have hv : P.biasWeight m ≠ 0 := (P.biasWeight_pos m).ne'
  rw [SystemParams.assocProb_def, hweight]
  congr 1 <;> [field_simp [hv, hxbar.ne']; (congr 2; field_simp [hv])]

/-- Every group's active ratio `ρ_m` equals `unbiasedActiveRatio P xbar` in the unbiased regime. -/
theorem activeRatio_eq_unbiasedActiveRatio {M : ℕ} {P : SystemParams M} {c : Fin M → ℝ}
    {xbar : ℝ} (hU : IsUnbiased P) (hc : ∀ k, 0 < c k) (hsum : ∑ k, c k = xbar) (m : Fin M) :
    P.activeRatio c m = unbiasedActiveRatio P xbar := by
  have hxbar : 0 < xbar := hsum ▸ Finset.sum_pos (fun k _ => hc k) ⟨m, Finset.mem_univ m⟩
  have hex : 0 < 1 - Real.exp (-Real.pi * P.maxDist ^ 2 * xbar) := by
    have hneg : -Real.pi * P.maxDist ^ 2 * xbar < 0 := by
      nlinarith [mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos)) hxbar]
    linarith [Real.exp_lt_one_iff.2 hneg]
  have hur : ∑ k, (P.userDensity k - c k) = P.totalUserDensity - xbar := by
    rw [Finset.sum_sub_distrib, SystemParams.totalUserDensity_def, hsum]
  have hcm : c m ≠ 0 := (hc m).ne'
  rw [SystemParams.activeRatio_def, unbiasedActiveRatio_def]; dsimp only
  rw [hur, assocProb_eq_of_isUnbiased hU hc hsum m]
  set ex := 1 - Real.exp (-Real.pi * P.maxDist ^ 2 * xbar)
  set ur := P.totalUserDensity - xbar
  rw [show c m / xbar * ex * ur / ((7 / 2 : ℝ) * c m) = ur / ((7 / 2 : ℝ) * xbar) * ex by
      field_simp [hcm, hxbar.ne'],
    show (7 / 2 : ℝ) * c m / (c m / xbar * ex) = (7 / 2 : ℝ) * xbar / ex by
      field_simp [hcm, hxbar.ne', hex.ne']]

theorem activeRatio_eq_of_isUnbiased {M : ℕ} {P : SystemParams M} {c : Fin M → ℝ}
    (hU : IsUnbiased P) (hc : ∀ i, 0 < c i) (m k : Fin M) :
    P.activeRatio c m = P.activeRatio c k := by
  rw [activeRatio_eq_unbiasedActiveRatio hU hc rfl m,
    activeRatio_eq_unbiasedActiveRatio hU hc rfl k]

/-- `P.phiTerm c m` simplifies to `unbiasedPhiTerm P xbar (c m)` in the unbiased regime. -/
theorem phiTerm_eq_unbiasedPhiTerm {M : ℕ} {P : SystemParams M} {c : Fin M → ℝ} {xbar : ℝ}
    (hU : IsUnbiased P) (hc : ∀ k, 0 < c k) (hsum : ∑ k, c k = xbar) (m : Fin M) :
    P.phiTerm c m = unbiasedPhiTerm P xbar (c m) := by
  rw [SystemParams.phiTerm_def, unbiasedPhiTerm_def,
    activeRatio_eq_unbiasedActiveRatio hU hc hsum m]
  have hs : ∑ i, c i * (P.trustBias i / P.trustBias m) ^ ((2 : ℝ) / P.pathLossExp) = xbar := by
    rw [← hsum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [(isUnbiased_iff P).mp hU i m, div_self (P.trustBias_pos m).ne', Real.one_rpow, mul_one]
  rw [hs]

/-- Total offloading gain factors through `unbiasedSubObj P xbar c` in the unbiased regime. -/
theorem totalOffloadingGain_eq_unbiasedSubObj {M : ℕ} [NeZero M] {P : SystemParams M}
    {c : Fin M → ℝ} {xbar : ℝ} (hU : IsUnbiased P) (hc_pos : ∀ m, 0 < c m)
    (hc_le : ∀ m, c m ≤ P.userDensity m) (hsum : ∑ m, c m = xbar) :
    P.totalOffloadingGain c =
      Real.pi * P.maxDist ^ 2 * (P.totalUserDensity - xbar) * unbiasedSubObj P xbar c := by
  rw [P.totalOffloadingGain_eq_sub_mul, totalCacheDensity_def, hsum,
    P.d2dSuccessProb_eq_sum_successKernel hc_pos hc_le, unbiasedSubObj_def]
  have hc : ∑ m, c m * successKernel (P.phiTerm c m) =
      ∑ m, c m * successKernel (unbiasedPhiTerm P xbar (c m)) :=
    Finset.sum_congr rfl fun m _ => by rw [phiTerm_eq_unbiasedPhiTerm hU hc_pos hsum m]
  rw [hc]; ring

/-- Two-stage decomposition connecting `𝒫2`, `𝒫2.1`, and `𝒫2.2` (`Eqs. (32)–(36)`). -/
theorem unbiased_twoStage_decomposition {M : ℕ} (P : SystemParams M)
    (cStar : ℝ → Fin M → ℝ) (xStar : ℝ) (hxStar_mem : xStar ∈ Icc 0 P.totalUserDensity)
    (hcStar_feas : ∀ x ∈ Icc 0 P.totalUserDensity,
      P.IsFeasibleCache (cStar x) ∧ ∑ m, cStar x m = x)
    (hcStar_opt : ∀ x ∈ Icc 0 P.totalUserDensity, ∀ c, P.IsFeasibleCache c → ∑ m, c m = x →
      unbiasedSubObj P x c ≤ unbiasedSubObj P x (cStar x))
    (hxStar_opt : ∀ x ∈ Icc 0 P.totalUserDensity,
      (P.totalUserDensity - x) * unbiasedSubObj P x (cStar x) ≤
        (P.totalUserDensity - xStar) * unbiasedSubObj P xStar (cStar xStar)) :
    P.IsFeasibleCache (cStar xStar) ∧
      ∀ c, P.IsFeasibleCache c →
        Real.pi * P.maxDist ^ 2 * (P.totalUserDensity - ∑ m, c m) *
            unbiasedSubObj P (∑ m, c m) c ≤
          Real.pi * P.maxDist ^ 2 * (P.totalUserDensity - ∑ m, cStar xStar m) *
            unbiasedSubObj P (∑ m, cStar xStar m) (cStar xStar) := by
  refine ⟨(hcStar_feas xStar hxStar_mem).1, fun c hc => ?_⟩
  have hc' := (SystemParams.isFeasibleCache_iff P c).1 hc
  have hx : ∑ m, c m ∈ Icc 0 P.totalUserDensity := ⟨Finset.sum_nonneg fun m _ => (hc' m).1,
    P.totalUserDensity_def ▸ Finset.sum_le_sum fun m _ => (hc' m).2⟩
  have h2 := (mul_le_mul_of_nonneg_left (hcStar_opt _ hx c hc rfl)
    (sub_nonneg.2 hx.2)).trans (hxStar_opt _ hx)
  rw [(hcStar_feas xStar hxStar_mem).2]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h2
    (mul_nonneg Real.pi_pos.le (sq_nonneg P.maxDist))

private lemma lowerIncompleteGamma_pos_of_pos {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    0 < TauCeti.lowerIncompleteGamma s x := by
  have hreg := TauCeti.regularizedGamma_pos hs hx
  rw [TauCeti.regularizedGamma_eq_div] at hreg
  exact (div_pos_iff.1 hreg).elim (fun h => h.1)
    (fun h => absurd h.2 (not_lt.2 (Real.Gamma_pos_of_pos hs).le))

private lemma strictAntiOn_rpow_neg_mul_lowerIncompleteGamma {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (fun x : ℝ => x ^ (-s) * TauCeti.lowerIncompleteGamma s x) (Ioi 0) := by
  have hdiff : ∀ x > (0 : ℝ), HasDerivAt
      (fun y : ℝ => y ^ (-s) * TauCeti.lowerIncompleteGamma s y)
      ((-s * x ^ (-s - 1)) * TauCeti.lowerIncompleteGamma s x +
        x ^ (-s) * (x ^ (s - 1) * Real.exp (-x))) x := fun x hx =>
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).mul
      (TauCeti.hasDerivAt_lowerIncompleteGamma hs hx)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx; rw [(hdiff x hx).deriv]
  have hgam : 0 < TauCeti.lowerIncompleteGamma (s + 1) x :=
    lowerIncompleteGamma_pos_of_pos (by linarith) hx
  have hrec := TauCeti.lowerIncompleteGamma_add_one hs (le_of_lt hx)
  have hp1 : x ^ (s + 1) * x ^ (-s - 1) = 1 := by rw [← Real.rpow_add hx]; norm_num
  have hp2 : x ^ (s + 1) * (x ^ (-s) * x ^ (s - 1)) = x ^ s := by
    rw [← mul_assoc, ← Real.rpow_add hx, ← Real.rpow_add hx]; ring_nf
  have hprod : x ^ (s + 1) * ((-s * x ^ (-s - 1)) * TauCeti.lowerIncompleteGamma s x +
      x ^ (-s) * (x ^ (s - 1) * Real.exp (-x))) = -TauCeti.lowerIncompleteGamma (s + 1) x := by
    calc x ^ (s + 1) * ((-s * x ^ (-s - 1)) * TauCeti.lowerIncompleteGamma s x +
          x ^ (-s) * (x ^ (s - 1) * Real.exp (-x)))
        = -s * (x ^ (s + 1) * x ^ (-s - 1)) * TauCeti.lowerIncompleteGamma s x +
            (x ^ (s + 1) * (x ^ (-s) * x ^ (s - 1))) * Real.exp (-x) := by ring
      _ = -TauCeti.lowerIncompleteGamma (s + 1) x := by rw [hp1, hp2]; linarith
  nlinarith [Real.rpow_pos_of_pos hx (s + 1)]

private lemma unbiasedActiveRatio_ratio_form {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    (hx_pos : 0 < xbar) (hx_le : xbar ≤ P.totalUserDensity) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ (xbar < P.totalUserDensity → a < b) ∧
      (xbar = P.totalUserDensity → a = b) ∧
      unbiasedActiveRatio P xbar = 1 -
        (b ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) b) /
          (a ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a) := by
  set ex := 1 - Real.exp (-Real.pi * P.maxDist ^ 2 * xbar)
  set ur := P.totalUserDensity - xbar
  have hpiR : 0 < Real.pi * P.maxDist ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos)
  have hex : 0 < ex := by
    have hneg : -Real.pi * P.maxDist ^ 2 * xbar < 0 := by nlinarith [mul_pos hpiR hx_pos]
    dsimp only [ex]; linarith [Real.exp_lt_one_iff.2 hneg]
  set a := ((7 / 2 : ℝ) * xbar / ex) * Real.pi * P.maxDist ^ 2
  set b := (ur + (7 / 2 : ℝ) * xbar / ex) * Real.pi * P.maxDist ^ 2
  have ha : 0 < a := mul_pos (mul_pos (div_pos (mul_pos (by norm_num) hx_pos) hex) Real.pi_pos)
    (sq_pos_of_pos P.maxDist_pos)
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith [sub_nonneg.2 hx_le]
  refine ⟨a, b, ha, hab, fun hlt => by dsimp only [a, b]; nlinarith [sub_pos.2 hlt],
    fun heq => by dsimp only [a, b, ur]; rw [heq, sub_self, zero_add], ?_⟩
  rw [unbiasedActiveRatio_def]; dsimp only
  have hbase : 1 + ur / ((7 / 2 : ℝ) * xbar) * ex = b / a := by
    dsimp only [a, b]; field_simp [hx_pos.ne', hex.ne', Real.pi_pos.ne', P.maxDist_pos.ne']; ring
  rw [hbase, Real.div_rpow (ha.trans_le hab).le ha.le]; ring

/-- Bounds `0 ≤ unbiasedActiveRatio P xbar < 1` for `0 < xbar ≤ P.totalUserDensity`. -/
theorem unbiasedActiveRatio_nonneg_and_lt_one {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    (hx_pos : 0 < xbar) (hx_le : xbar ≤ P.totalUserDensity) :
    0 ≤ unbiasedActiveRatio P xbar ∧ unbiasedActiveRatio P xbar < 1 := by
  obtain ⟨a, b, ha, hab, _, _, heq⟩ := unbiasedActiveRatio_ratio_form P hx_pos hx_le
  rw [heq]
  have hle := (strictAntiOn_rpow_neg_mul_lowerIncompleteGamma (by norm_num : (0 : ℝ) < 7 / 2))
    |>.antitoneOn ha (ha.trans_le hab) hab
  have hda : 0 < a ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a :=
    mul_pos (Real.rpow_pos_of_pos ha _) (lowerIncompleteGamma_pos_of_pos (by norm_num) ha)
  have hnb : 0 < b ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) b :=
    mul_pos (Real.rpow_pos_of_pos (ha.trans_le hab) _)
      (lowerIncompleteGamma_pos_of_pos (by norm_num) (ha.trans_le hab))
  exact ⟨sub_nonneg.2 ((div_le_one hda).2 hle), by linarith [div_pos hnb hda]⟩

/-- Strict positivity `0 < unbiasedActiveRatio P xbar` whenever `0 < xbar < P.totalUserDensity`. -/
theorem unbiasedActiveRatio_pos {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    (hx_pos : 0 < xbar) (hx_lt : xbar < P.totalUserDensity) :
    0 < unbiasedActiveRatio P xbar := by
  obtain ⟨a, b, ha, _, hlt_fn, _, heq⟩ := unbiasedActiveRatio_ratio_form P hx_pos hx_lt.le
  rw [heq]
  have hlt := strictAntiOn_rpow_neg_mul_lowerIncompleteGamma (by norm_num : (0 : ℝ) < 7 / 2)
    ha (ha.trans (hlt_fn hx_lt)) (hlt_fn hx_lt)
  have hda : 0 < a ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a :=
    mul_pos (Real.rpow_pos_of_pos ha _) (lowerIncompleteGamma_pos_of_pos (by norm_num) ha)
  exact sub_pos.2 ((div_lt_one hda).2 hlt)

/-- Strict positivity of `unbiasedPhiTerm P xbar cm` for `0 < xbar ≤ λ_0` and `0 ≤ cm`. -/
theorem unbiasedPhiTerm_pos {M : ℕ} (P : SystemParams M) {xbar cm : ℝ}
    (hx_pos : 0 < xbar) (hx_le : xbar ≤ P.totalUserDensity) (hcm : 0 ≤ cm) :
    0 < unbiasedPhiTerm P xbar cm := by
  rw [unbiasedPhiTerm_def]
  have hB := mul_nonneg P.bsDensity_nonneg
    (thetaB_pos P.sirThreshold_pos P.bsPower_pos P.d2dPower_pos P.two_lt_pathLossExp).le
  have hI := mul_nonneg (mul_nonneg hcm (unbiasedActiveRatio_nonneg_and_lt_one P hx_pos hx_le).1)
    (thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp).le
  exact mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos)) (by linarith)

/-- Strict upper bound `c_m θ_I ρ π R^2 < φ_m` when `0 < xbar`. -/
theorem mul_lt_unbiasedPhiTerm {M : ℕ} (P : SystemParams M) {xbar : ℝ} (hx_pos : 0 < xbar)
    (cm : ℝ) :
    cm * thetaI P.sirThreshold P.pathLossExp * unbiasedActiveRatio P xbar *
        Real.pi * P.maxDist ^ 2 < unbiasedPhiTerm P xbar cm := by
  rw [unbiasedPhiTerm_def]
  have hpiR : 0 < Real.pi * P.maxDist ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos)
  have hB := mul_nonneg P.bsDensity_nonneg
    (thetaB_pos P.sirThreshold_pos P.bsPower_pos P.d2dPower_pos P.two_lt_pathLossExp).le
  nlinarith

/-- First derivative `f'(t) = e^{-t} (t - e^t + 1) / t^2` for `t ≠ 0` (and `0` at `0`). -/
noncomputable def successKernelDeriv (t : ℝ) : ℝ :=
  if t = 0 then 0 else Real.exp (-t) * (t - Real.exp t + 1) / t ^ 2

theorem successKernelDeriv_def (t : ℝ) :
    successKernelDeriv t = if t = 0 then 0 else Real.exp (-t) * (t - Real.exp t + 1) / t ^ 2 := by
  rw [successKernelDeriv]

@[simp] theorem successKernelDeriv_zero : successKernelDeriv 0 = 0 := by
  rw [successKernelDeriv_def]; simp

theorem successKernelDeriv_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    successKernelDeriv t = Real.exp (-t) * (t - Real.exp t + 1) / t ^ 2 := by
  rw [successKernelDeriv_def]; exact ite_eq_right ht

/-- Second derivative `f''(t) = e^{-t} (-2 + 2 e^t - 2 t - t^2) / t^3` (`0` at `0`). -/
noncomputable def successKernelSecondDeriv (t : ℝ) : ℝ :=
  if t = 0 then 0 else Real.exp (-t) * (-2 + 2 * Real.exp t - 2 * t - t ^ 2) / t ^ 3

theorem successKernelSecondDeriv_def (t : ℝ) :
    successKernelSecondDeriv t =
      if t = 0 then 0 else Real.exp (-t) * (-2 + 2 * Real.exp t - 2 * t - t ^ 2) / t ^ 3 := by
  rw [successKernelSecondDeriv]

@[simp] theorem successKernelSecondDeriv_zero : successKernelSecondDeriv 0 = 0 := by
  rw [successKernelSecondDeriv_def]; simp

theorem successKernelSecondDeriv_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    successKernelSecondDeriv t =
      Real.exp (-t) * (-2 + 2 * Real.exp t - 2 * t - t ^ 2) / t ^ 3 := by
  rw [successKernelSecondDeriv_def]; exact ite_eq_right ht

private lemma exp_neg_mul_exp (t : ℝ) : Real.exp (-t) * Real.exp t = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma hasDerivAt_one_sub_exp_neg (t : ℝ) :
    HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-t)) t := by
  convert (((hasDerivAt_neg t).exp.neg).const_add (1 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun x => (sub_eq_add_neg 1 (Real.exp (-x))).symm) using 1
  ring

/-- Global continuity of `successKernel` on `ℝ` (including `t = 0`). -/
theorem continuous_successKernel : Continuous successKernel := by
  rw [continuous_iff_continuousAt]; intro t
  by_cases ht : t = 0
  · subst ht; rw [continuousAt_iff_punctured_nhds, successKernel_zero]
    have hd : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
      simpa using hasDerivAt_one_sub_exp_neg 0
    refine (hasDerivAt_iff_tendsto_slope_zero.mp hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [successKernel_of_ne_zero hx, smul_eq_mul]; simp [div_eq_inv_mul]
  · have heq : (fun x : ℝ => (1 - Real.exp (-x)) / x) =ᶠ[𝓝 t] successKernel := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds ht] with x hx
      exact (successKernel_of_ne_zero hx).symm
    exact ((continuousAt_const.sub (Real.continuous_exp.comp continuous_neg).continuousAt).div
      continuousAt_id ht).congr heq

/-- Exact first derivative of `successKernel` for `t ≠ 0`. -/
theorem hasDerivAt_successKernel {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt successKernel (successKernelDeriv t) t := by
  have heq : (fun x : ℝ => (1 - Real.exp (-x)) / x) =ᶠ[𝓝 t] successKernel := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds ht] with x hx
    exact (successKernel_of_ne_zero hx).symm
  have hval : (Real.exp (-t) * t - (1 - Real.exp (-t)) * 1) / t ^ 2 = successKernelDeriv t := by
    rw [successKernelDeriv_of_ne_zero ht]; congr 1
    calc Real.exp (-t) * t - (1 - Real.exp (-t)) * 1
        = Real.exp (-t) * t - Real.exp (-t) * Real.exp t + Real.exp (-t) := by
          rw [exp_neg_mul_exp t]; ring
      _ = Real.exp (-t) * (t - Real.exp t + 1) := by ring
  exact hval ▸ ((hasDerivAt_one_sub_exp_neg t).div (hasDerivAt_id' t) ht).congr_of_eventuallyEq
    heq.symm

/-- Exact second derivative of `successKernel` (`HasDerivAt successKernelDeriv`) for `t ≠ 0`. -/
theorem hasDerivAt_successKernelDeriv {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt successKernelDeriv (successKernelSecondDeriv t) t := by
  have heq : (fun x : ℝ => ((x + 1) * Real.exp (-x) - 1) / x ^ 2) =ᶠ[𝓝 t] successKernelDeriv := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds ht] with x hx
    rw [successKernelDeriv_of_ne_zero hx]; congr 1; linear_combination exp_neg_mul_exp x
  have hnum : HasDerivAt (fun x : ℝ => (x + 1) * Real.exp (-x) - 1) (-t * Real.exp (-t)) t := by
    convert (((hasDerivAt_id' t).add_const 1).mul (hasDerivAt_neg t).exp).sub_const 1 using 1; ring
  have hden : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    convert (hasDerivAt_id' t).pow 2 using 1; ring
  have hval : ((-t * Real.exp (-t)) * t ^ 2 - ((t + 1) * Real.exp (-t) - 1) * (2 * t)) /
      (t ^ 2) ^ 2 = successKernelSecondDeriv t := by
    rw [successKernelSecondDeriv_of_ne_zero ht,
      div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 ht)) (pow_ne_zero 3 ht)]
    linear_combination -2 * t ^ 4 * exp_neg_mul_exp t
  exact hval ▸ (hnum.div hden (pow_ne_zero 2 ht)).congr_of_eventuallyEq heq.symm

/-- Strict negativity `f'(t) < 0` for `t > 0`. -/
theorem successKernelDeriv_neg {t : ℝ} (ht : 0 < t) : successKernelDeriv t < 0 := by
  rw [successKernelDeriv_of_ne_zero ht.ne']
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (Real.exp_pos (-t)) (by linarith [Real.add_one_lt_exp ht.ne']))
    (sq_pos_of_pos ht)

/-- Strict positivity `0 < f''(t)` for `t > 0`. -/
theorem successKernelSecondDeriv_pos {t : ℝ} (ht : 0 < t) : 0 < successKernelSecondDeriv t := by
  rw [successKernelSecondDeriv_of_ne_zero ht.ne']
  have hsum := Real.sum_le_exp_of_nonneg ht.le 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at hsum
  norm_num [Nat.factorial] at hsum
  have hp3 : 0 < t ^ 3 := pow_pos ht 3
  exact div_pos (mul_pos (Real.exp_pos (-t)) (by linarith)) hp3

/-- Exact differential identity `2 f'(t) + t f''(t) = -e^{-t}` for `t ≠ 0` (`Eq. (39)`). -/
theorem two_mul_successKernelDeriv_add_mul_secondDeriv {t : ℝ} (ht : t ≠ 0) :
    2 * successKernelDeriv t + t * successKernelSecondDeriv t = -Real.exp (-t) := by
  rw [successKernelDeriv_of_ne_zero ht, successKernelSecondDeriv_of_ne_zero ht]
  field_simp [ht]; ring

theorem two_mul_successKernelDeriv_add_mul_secondDeriv_neg {t : ℝ} (ht : 0 < t) :
    2 * successKernelDeriv t + t * successKernelSecondDeriv t < 0 := by
  rw [two_mul_successKernelDeriv_add_mul_secondDeriv ht.ne']; linarith [Real.exp_pos (-t)]

/-- Exact differential identity `f(t) + t f'(t) = e^{-t}` for `t ≠ 0` (`Eq. (44)`, line 572). -/
theorem successKernel_add_mul_deriv {t : ℝ} (ht : t ≠ 0) :
    successKernel t + t * successKernelDeriv t = Real.exp (-t) := by
  rw [successKernel_of_ne_zero ht, successKernelDeriv_of_ne_zero ht, mul_div_assoc',
    div_add_div _ _ ht (pow_ne_zero 2 ht), div_eq_iff (mul_ne_zero ht (pow_ne_zero 2 ht))]
  linear_combination -t ^ 2 * exp_neg_mul_exp t

/-- `(m, n)`-th entry `h_{m,n}` of the Hessian matrix of `unbiasedSubObj P xbar` (`Eq. (37)`). -/
noncomputable def unbiasedHessianEntry {M : ℕ} (P : SystemParams M) (xbar : ℝ)
    (c : Fin M → ℝ) (m n : Fin M) : ℝ :=
  if m = n then
    let κ := thetaI P.sirThreshold P.pathLossExp * unbiasedActiveRatio P xbar *
      Real.pi * P.maxDist ^ 2
    let φ := unbiasedPhiTerm P xbar (c m)
    κ * (2 * successKernelDeriv φ + c m * κ * successKernelSecondDeriv φ)
  else 0

theorem unbiasedHessianEntry_def {M : ℕ} (P : SystemParams M) (xbar : ℝ)
    (c : Fin M → ℝ) (m n : Fin M) :
    unbiasedHessianEntry P xbar c m n =
      if m = n then
        let κ := thetaI P.sirThreshold P.pathLossExp * unbiasedActiveRatio P xbar *
          Real.pi * P.maxDist ^ 2
        let φ := unbiasedPhiTerm P xbar (c m)
        κ * (2 * successKernelDeriv φ + c m * κ * successKernelSecondDeriv φ)
      else 0 := by rw [unbiasedHessianEntry]

@[simp] theorem unbiasedHessianEntry_self {M : ℕ} (P : SystemParams M) (xbar : ℝ)
    (c : Fin M → ℝ) (m : Fin M) :
    unbiasedHessianEntry P xbar c m m =
      let κ := thetaI P.sirThreshold P.pathLossExp * unbiasedActiveRatio P xbar *
        Real.pi * P.maxDist ^ 2
      let φ := unbiasedPhiTerm P xbar (c m)
      κ * (2 * successKernelDeriv φ + c m * κ * successKernelSecondDeriv φ) := by
  rw [unbiasedHessianEntry_def]; simp

theorem unbiasedHessianEntry_of_ne {M : ℕ} (P : SystemParams M) (xbar : ℝ)
    (c : Fin M → ℝ) {m n : Fin M} (hmn : m ≠ n) : unbiasedHessianEntry P xbar c m n = 0 := by
  rw [unbiasedHessianEntry_def]; exact ite_eq_right hmn

private lemma hessianScalar_neg {M : ℕ} (P : SystemParams M) {xbar u : ℝ}
    (hx_pos : 0 < xbar) (hx_le : xbar ≤ P.totalUserDensity)
    (hρ : 0 < unbiasedActiveRatio P xbar) (hu : 0 ≤ u) :
    let κ := thetaI P.sirThreshold P.pathLossExp * unbiasedActiveRatio P xbar *
      Real.pi * P.maxDist ^ 2
    let φ := unbiasedPhiTerm P xbar u
    κ * (2 * successKernelDeriv φ + u * κ * successKernelSecondDeriv φ) < 0 := by
  dsimp only
  set κ := thetaI P.sirThreshold P.pathLossExp * unbiasedActiveRatio P xbar *
    Real.pi * P.maxDist ^ 2
  set φ := unbiasedPhiTerm P xbar u
  have hκ : 0 < κ := mul_pos (mul_pos (mul_pos
    (thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp) hρ) Real.pi_pos)
    (sq_pos_of_pos P.maxDist_pos)
  have hφ : 0 < φ := unbiasedPhiTerm_pos P hx_pos hx_le hu
  have hlt_φ : u * κ < φ := by
    have h := mul_lt_unbiasedPhiTerm P hx_pos u; dsimp only [κ, φ]
    linarith [show u * κ = u * thetaI P.sirThreshold P.pathLossExp *
      unbiasedActiveRatio P xbar * Real.pi * P.maxDist ^ 2 by ring]
  have hf'' : 0 < successKernelSecondDeriv φ := successKernelSecondDeriv_pos hφ
  exact mul_neg_of_pos_of_neg hκ ((by nlinarith :
    2 * successKernelDeriv φ + u * κ * successKernelSecondDeriv φ <
      2 * successKernelDeriv φ + φ * successKernelSecondDeriv φ).trans
    (two_mul_successKernelDeriv_add_mul_secondDeriv_neg hφ))

/-- Diagonal Hessian entries are strictly negative (`Eq. (39)`). -/
theorem unbiasedHessianEntry_diag_neg {M : ℕ} (P : SystemParams M) {xbar : ℝ} {c : Fin M → ℝ}
    {m : Fin M} (hx_pos : 0 < xbar) (hx_le : xbar ≤ P.totalUserDensity)
    (hρ : 0 < unbiasedActiveRatio P xbar) (hcm : 0 ≤ c m) :
    unbiasedHessianEntry P xbar c m m < 0 := by
  rw [unbiasedHessianEntry_self]; exact hessianScalar_neg P hx_pos hx_le hρ hcm

/-- Negative-definiteness of the Hessian quadratic form `d^T 𝐇 d < 0` for all `d ≠ 0`. -/
theorem unbiasedHessian_quadForm_neg {M : ℕ} (P : SystemParams M) {xbar : ℝ} {c d : Fin M → ℝ}
    (hx_pos : 0 < xbar) (hx_le : xbar ≤ P.totalUserDensity)
    (hρ : 0 < unbiasedActiveRatio P xbar) (hc : ∀ m, 0 ≤ c m) (hd : d ≠ 0) :
    ∑ m, ∑ n, d m * unbiasedHessianEntry P xbar c m n * d n < 0 := by
  have hdiag : ∑ m, ∑ n, d m * unbiasedHessianEntry P xbar c m n * d n =
      ∑ m, unbiasedHessianEntry P xbar c m m * d m ^ 2 :=
    Finset.sum_congr rfl fun m _ => (Finset.sum_eq_single m
      (fun n _ hnm => by rw [unbiasedHessianEntry_of_ne P xbar c hnm.symm, mul_zero, zero_mul])
      fun hm => absurd (Finset.mem_univ m) hm).trans (by ring)
  rw [hdiag]; obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hd
  simpa using Finset.sum_lt_sum
    (fun m _ => mul_nonpos_of_nonpos_of_nonneg
      (unbiasedHessianEntry_diag_neg P hx_pos hx_le hρ (hc m)).le (sq_nonneg _))
    ⟨m₀, Finset.mem_univ m₀, mul_neg_of_neg_of_pos
      (unbiasedHessianEntry_diag_neg P hx_pos hx_le hρ (hc m₀)) (sq_pos_of_ne_zero hm₀)⟩

/-- Marginal derivative `g(c_m) = f(φ_m) + θ_I ρ π R^2 c_m f'(φ_m)` (`Eq. (43)`). -/
noncomputable def unbiasedGradComponent {M : ℕ} (P : SystemParams M) (xbar cm : ℝ) : ℝ :=
  let φ := unbiasedPhiTerm P xbar cm
  successKernel φ +
    thetaI P.sirThreshold P.pathLossExp * unbiasedActiveRatio P xbar *
      Real.pi * P.maxDist ^ 2 * cm * successKernelDeriv φ

theorem unbiasedGradComponent_def {M : ℕ} (P : SystemParams M) (xbar cm : ℝ) :
    unbiasedGradComponent P xbar cm =
      let φ := unbiasedPhiTerm P xbar cm
      successKernel φ +
        thetaI P.sirThreshold P.pathLossExp * unbiasedActiveRatio P xbar *
          Real.pi * P.maxDist ^ 2 * cm * successKernelDeriv φ := by rw [unbiasedGradComponent]

private lemma hasDerivAt_unbiasedPhiTerm {M : ℕ} (P : SystemParams M) (xbar u : ℝ) :
    HasDerivAt (unbiasedPhiTerm P xbar)
      (thetaI P.sirThreshold P.pathLossExp * unbiasedActiveRatio P xbar *
        Real.pi * P.maxDist ^ 2) u := by
  have hlin := (((hasDerivAt_id' u).mul_const
    (unbiasedActiveRatio P xbar * thetaI P.sirThreshold P.pathLossExp)).const_add
    (xbar + P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp)).const_mul
    (Real.pi * P.maxDist ^ 2)
  have hlin' : HasDerivAt (unbiasedPhiTerm P xbar) _ u :=
    hlin.congr_of_eventuallyEq (Eventually.of_forall fun z => by rw [unbiasedPhiTerm_def]; ring)
  convert hlin' using 1; ring

/-- First derivative of a single summand `u ↦ u f(φ(u))` of `unbiasedSubObj`. -/
theorem hasDerivAt_unbiasedSubObjTerm {M : ℕ} (P : SystemParams M) {xbar u : ℝ}
    (hφ : unbiasedPhiTerm P xbar u ≠ 0) :
    HasDerivAt (fun z => z * successKernel (unbiasedPhiTerm P xbar z))
      (unbiasedGradComponent P xbar u) u := by
  have hcomp : HasDerivAt (fun z => successKernel (unbiasedPhiTerm P xbar z)) _ u :=
    (hasDerivAt_successKernel hφ).comp u (hasDerivAt_unbiasedPhiTerm P xbar u)
  convert (hasDerivAt_id' u).mul hcomp using 1
  rw [unbiasedGradComponent_def]; dsimp only; ring

/-- Derivative of `unbiasedGradComponent P xbar` equals the diagonal Hessian expression. -/
theorem hasDerivAt_unbiasedGradComponent {M : ℕ} (P : SystemParams M) {xbar u : ℝ}
    (hφ : unbiasedPhiTerm P xbar u ≠ 0) :
    HasDerivAt (unbiasedGradComponent P xbar)
      (let κ := thetaI P.sirThreshold P.pathLossExp * unbiasedActiveRatio P xbar *
          Real.pi * P.maxDist ^ 2
        let φ := unbiasedPhiTerm P xbar u
        κ * (2 * successKernelDeriv φ + u * κ * successKernelSecondDeriv φ)) u := by
  set κ := thetaI P.sirThreshold P.pathLossExp * unbiasedActiveRatio P xbar *
    Real.pi * P.maxDist ^ 2
  have hφd : HasDerivAt (unbiasedPhiTerm P xbar) κ u := hasDerivAt_unbiasedPhiTerm P xbar u
  have h1 : HasDerivAt (fun z => successKernel (unbiasedPhiTerm P xbar z)) _ u :=
    (hasDerivAt_successKernel hφ).comp u hφd
  have h2 : HasDerivAt (fun z => successKernelDeriv (unbiasedPhiTerm P xbar z)) _ u :=
    (hasDerivAt_successKernelDeriv hφ).comp u hφd
  have h3 : HasDerivAt (fun z => κ * z) κ u := by
    convert (hasDerivAt_id' u).const_mul κ using 1; ring
  have hcongr : (fun z => successKernel (unbiasedPhiTerm P xbar z) +
      κ * z * successKernelDeriv (unbiasedPhiTerm P xbar z)) = unbiasedGradComponent P xbar := by
    ext z; rw [unbiasedGradComponent_def]
  have hsum : HasDerivAt (unbiasedGradComponent P xbar) _ u :=
    (h1.add (h3.mul h2)).congr_of_eventuallyEq (Eventually.of_forall (congrFun hcongr.symm))
  have hval : successKernelDeriv (unbiasedPhiTerm P xbar u) * κ +
      (κ * successKernelDeriv (unbiasedPhiTerm P xbar u) +
        κ * u * (successKernelSecondDeriv (unbiasedPhiTerm P xbar u) * κ)) =
      κ * (2 * successKernelDeriv (unbiasedPhiTerm P xbar u) +
        u * κ * successKernelSecondDeriv (unbiasedPhiTerm P xbar u)) := by ring
  exact hval ▸ hsum

/-- Lower bound `e^{-φ_m} < g(c_m)` when `0 < xbar ≤ λ_0` and `0 ≤ cm` (`Eq. (44)`, line 572). -/
theorem exp_neg_lt_unbiasedGradComponent {M : ℕ} (P : SystemParams M) {xbar cm : ℝ}
    (hx_pos : 0 < xbar) (hx_le : xbar ≤ P.totalUserDensity) (hcm : 0 ≤ cm) :
    Real.exp (-unbiasedPhiTerm P xbar cm) < unbiasedGradComponent P xbar cm := by
  have hφ : 0 < unbiasedPhiTerm P xbar cm := unbiasedPhiTerm_pos P hx_pos hx_le hcm
  rw [← successKernel_add_mul_deriv hφ.ne', unbiasedGradComponent_def]; dsimp only
  have hf' : successKernelDeriv (unbiasedPhiTerm P xbar cm) < 0 := successKernelDeriv_neg hφ
  have hlt := mul_lt_unbiasedPhiTerm P hx_pos cm
  nlinarith [show thetaI P.sirThreshold P.pathLossExp * unbiasedActiveRatio P xbar *
    Real.pi * P.maxDist ^ 2 * cm = cm * thetaI P.sirThreshold P.pathLossExp *
      unbiasedActiveRatio P xbar * Real.pi * P.maxDist ^ 2 by ring]

/-- Strict positivity `0 < g(c_m)` for `0 < xbar ≤ λ_0` and `0 ≤ cm`. -/
theorem unbiasedGradComponent_pos {M : ℕ} (P : SystemParams M) {xbar cm : ℝ}
    (hx_pos : 0 < xbar) (hx_le : xbar ≤ P.totalUserDensity) (hcm : 0 ≤ cm) :
    0 < unbiasedGradComponent P xbar cm :=
  (Real.exp_pos _).trans (exp_neg_lt_unbiasedGradComponent P hx_pos hx_le hcm)

/-- Strict antitonicity of `unbiasedGradComponent P xbar` on `[0, ∞)` when `0 < xbar < λ_0`. -/
theorem strictAntiOn_unbiasedGradComponent {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    (hx_pos : 0 < xbar) (hx_lt : xbar < P.totalUserDensity) :
    StrictAntiOn (unbiasedGradComponent P xbar) (Ici 0) := by
  have hρ : 0 < unbiasedActiveRatio P xbar := unbiasedActiveRatio_pos P hx_pos hx_lt
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun u hu => (hasDerivAt_unbiasedGradComponent P
      (unbiasedPhiTerm_pos P hx_pos hx_lt.le hu).ne').continuousAt.continuousWithinAt)
    fun u hu => ?_
  rw [interior_Ici] at hu
  rw [(hasDerivAt_unbiasedGradComponent P
    (unbiasedPhiTerm_pos P hx_pos hx_lt.le (le_of_lt hu)).ne').deriv]
  exact hessianScalar_neg P hx_pos hx_lt.le hρ (le_of_lt hu)

/-- `unbiasedGradComponent P xbar` is antitone on `[0, ∞)` when `0 < xbar ≤ λ_0`. -/
theorem antitoneOn_unbiasedGradComponent {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    (hx_pos : 0 < xbar) (hx_le : xbar ≤ P.totalUserDensity) :
    AntitoneOn (unbiasedGradComponent P xbar) (Ici 0) := by
  rcases eq_or_lt_of_le hx_le with rfl | hx_lt
  · intro u _ v _ _
    obtain ⟨a, b, ha, _, _, hab_eq, heq⟩ := unbiasedActiveRatio_ratio_form P hx_pos le_rfl
    have hda : a ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos ha _) (lowerIncompleteGamma_pos_of_pos (by norm_num) ha)).ne'
    have hρ0 : unbiasedActiveRatio P P.totalUserDensity = 0 := by
      rw [heq, ← hab_eq rfl, div_self hda, sub_self]
    have hφ_eq : ∀ z, unbiasedPhiTerm P P.totalUserDensity z = Real.pi * P.maxDist ^ 2 *
        (P.totalUserDensity +
          P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp) :=
      fun z => by rw [unbiasedPhiTerm_def, hρ0]; ring
    simp [unbiasedGradComponent_def, hρ0, hφ_eq]
  · exact (strictAntiOn_unbiasedGradComponent P hx_pos hx_lt).antitoneOn

private lemma strictConcaveOn_unbiasedSubObjTerm {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    (hx_pos : 0 < xbar) (hx_lt : xbar < P.totalUserDensity) :
    StrictConcaveOn ℝ (Ici 0) (fun u => u * successKernel (unbiasedPhiTerm P xbar u)) := by
  have hanti := strictAntiOn_unbiasedGradComponent P hx_pos hx_lt
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (fun u hu => (hasDerivAt_unbiasedSubObjTerm P
      (unbiasedPhiTerm_pos P hx_pos hx_lt.le hu).ne').continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]; intro u hu v hv huv
  rw [(hasDerivAt_unbiasedSubObjTerm P
      (unbiasedPhiTerm_pos P hx_pos hx_lt.le (le_of_lt hu)).ne').deriv,
    (hasDerivAt_unbiasedSubObjTerm P
      (unbiasedPhiTerm_pos P hx_pos hx_lt.le (le_of_lt hv)).ne').deriv]
  exact hanti (le_of_lt hu) (le_of_lt hv) huv

/-- Strict concavity of `unbiasedSubObj P xbar` on `{c | P.IsFeasibleCache c ∧ ∑ m, c m = xbar}`
for `0 < xbar < P.totalUserDensity`. -/
theorem strictConcaveOn_unbiasedSubObj {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    (hx_pos : 0 < xbar) (hx_lt : xbar < P.totalUserDensity) :
    StrictConcaveOn ℝ {c : Fin M → ℝ | P.IsFeasibleCache c ∧ ∑ m, c m = xbar}
      (unbiasedSubObj P xbar) := by
  have hterm := strictConcaveOn_unbiasedSubObjTerm P hx_pos hx_lt
  refine ⟨fun c₁ hc₁ c₂ hc₂ a b ha hb hab => ?_, fun c₁ hc₁ c₂ hc₂ hne a b ha hb hab => ?_⟩
  · have hc₁_f := (SystemParams.isFeasibleCache_iff P c₁).1 hc₁.1
    have hc₂_f := (SystemParams.isFeasibleCache_iff P c₂).1 hc₂.1
    refine ⟨(SystemParams.isFeasibleCache_iff P _).2 fun m => ⟨add_nonneg
      (mul_nonneg ha (hc₁_f m).1) (mul_nonneg hb (hc₂_f m).1), ?_⟩, ?_⟩
    · exact (add_le_add (mul_le_mul_of_nonneg_left (hc₁_f m).2 ha)
        (mul_le_mul_of_nonneg_left (hc₂_f m).2 hb)).trans_eq
        (by linear_combination P.userDensity m * hab)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hc₁.2, hc₂.2]
      linear_combination xbar * hab
  · have hc₁_f := (SystemParams.isFeasibleCache_iff P c₁).1 hc₁.1
    have hc₂_f := (SystemParams.isFeasibleCache_iff P c₂).1 hc₂.1
    obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hne
    rw [unbiasedSubObj_def, unbiasedSubObj_def, unbiasedSubObj_def, smul_eq_mul, smul_eq_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun m _ => ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hm : c₁ m = c₂ m
      · rw [hm, show a * c₂ m + b * c₂ m = c₂ m by linear_combination c₂ m * hab]
        exact le_of_eq (by
          linear_combination c₂ m * successKernel (unbiasedPhiTerm P xbar (c₂ m)) * hab)
      · exact (hterm.2 (hc₁_f m).1 (hc₂_f m).1 hm ha hb hab).le
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hterm.2 (hc₁_f m₀).1 (hc₂_f m₀).1 hm₀ ha hb hab

/-- Equality-constraint Lagrangian `ℒ_0(c, η) = -ℱ(c | x̄) + η (∑_i c_i - x̄)` (`Eq. (40)`). -/
noncomputable def unbiasedLagrangian {M : ℕ} (P : SystemParams M) (xbar : ℝ)
    (c : Fin M → ℝ) (η : ℝ) : ℝ := -unbiasedSubObj P xbar c + η * (∑ i, c i - xbar)

theorem unbiasedLagrangian_def {M : ℕ} (P : SystemParams M) (xbar : ℝ)
    (c : Fin M → ℝ) (η : ℝ) :
    unbiasedLagrangian P xbar c η = -unbiasedSubObj P xbar c + η * (∑ i, c i - xbar) := by
  rw [unbiasedLagrangian]

/-- Full box- and sum-constrained KKT optimality conditions for `𝒫2.1` (`Eqs. (41)–(42)`). -/
def IsUnbiasedKKT {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ)
    (η : ℝ) (μ ν : Fin M → ℝ) : Prop :=
  P.IsFeasibleCache c ∧ ∑ m, c m = xbar ∧ (∀ m, 0 ≤ μ m ∧ 0 ≤ ν m) ∧
    η * (∑ m, c m - xbar) = 0 ∧ (∀ m, μ m * c m = 0 ∧ ν m * (P.userDensity m - c m) = 0) ∧
    (∀ m, -unbiasedGradComponent P xbar (c m) + η - μ m + ν m = 0)

theorem isUnbiasedKKT_iff {M : ℕ} (P : SystemParams M) (xbar : ℝ) (c : Fin M → ℝ)
    (η : ℝ) (μ ν : Fin M → ℝ) :
    IsUnbiasedKKT P xbar c η μ ν ↔
      P.IsFeasibleCache c ∧ ∑ m, c m = xbar ∧ (∀ m, 0 ≤ μ m ∧ 0 ≤ ν m) ∧
        η * (∑ m, c m - xbar) = 0 ∧ (∀ m, μ m * c m = 0 ∧ ν m * (P.userDensity m - c m) = 0) ∧
        (∀ m, -unbiasedGradComponent P xbar (c m) + η - μ m + ν m = 0) := by rw [IsUnbiasedKKT]

/-- Clipped water-filling cache allocation `c_m^* = [C_0]_0^{λ_m}` (`Eq. (45)`). -/
def waterFillCache {M : ℕ} (P : SystemParams M) (C0 : ℝ) (m : Fin M) : ℝ :=
  max 0 (min C0 (P.userDensity m))

theorem waterFillCache_def {M : ℕ} (P : SystemParams M) (C0 : ℝ) :
    waterFillCache P C0 = fun m => max 0 (min C0 (P.userDensity m)) := by
  ext m; rw [waterFillCache]

@[simp] theorem waterFillCache_apply {M : ℕ} (P : SystemParams M) (C0 : ℝ) (m : Fin M) :
    waterFillCache P C0 m = max 0 (min C0 (P.userDensity m)) := by rw [waterFillCache]

/-- Maximum group user density `max_m λ_m`. -/
def maxUserDensity {M : ℕ} [NeZero M] (P : SystemParams M) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty P.userDensity

theorem maxUserDensity_def {M : ℕ} [NeZero M] (P : SystemParams M) :
    maxUserDensity P = Finset.univ.sup' Finset.univ_nonempty P.userDensity := by
  rw [maxUserDensity]

theorem le_maxUserDensity {M : ℕ} [NeZero M] (P : SystemParams M) (m : Fin M) :
    P.userDensity m ≤ maxUserDensity P := by
  rw [maxUserDensity_def]; exact Finset.le_sup' P.userDensity (Finset.mem_univ m)

theorem maxUserDensity_pos {M : ℕ} [NeZero M] (P : SystemParams M) : 0 < maxUserDensity P :=
  (P.userDensity_pos ⟨0, NeZero.pos M⟩).trans_le (le_maxUserDensity P ⟨0, NeZero.pos M⟩)

theorem waterFillCache_eq_min_of_nonneg {M : ℕ} (P : SystemParams M) {C0 : ℝ}
    (hC0 : 0 ≤ C0) (m : Fin M) : waterFillCache P C0 m = min C0 (P.userDensity m) := by
  rw [waterFillCache_apply]; exact max_eq_right (le_min hC0 (P.userDensity_pos m).le)

/-- `waterFillCache P C0` is box-feasible (`0 ≤ c_m ≤ λ_m`) for every real level `C0`. -/
theorem waterFillCache_isFeasibleCache {M : ℕ} (P : SystemParams M) (C0 : ℝ) :
    P.IsFeasibleCache (waterFillCache P C0) :=
  (SystemParams.isFeasibleCache_iff P _).2 fun m => by
    rw [waterFillCache_apply]
    exact ⟨le_max_left 0 _, max_le (P.userDensity_pos m).le (min_le_right C0 _)⟩

/-- Strict monotonicity of `C0 ↦ ∑_m waterFillCache P C0 m` on `[0, max_m λ_m]`. -/
theorem strictMonoOn_sum_waterFillCache {M : ℕ} [NeZero M] (P : SystemParams M) :
    StrictMonoOn (fun C0 => ∑ m, waterFillCache P C0 m) (Icc 0 (maxUserDensity P)) := by
  intro C₁ hC₁ C₂ hC₂ hlt
  obtain ⟨mStar, _, hmStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty P.userDensity
  rw [← maxUserDensity_def] at hmStar
  refine Finset.sum_lt_sum (fun m _ => ?_) ⟨mStar, Finset.mem_univ mStar, ?_⟩
  · rw [waterFillCache_apply, waterFillCache_apply]
    exact max_le_max_left 0 (min_le_min_right _ hlt.le)
  · rw [waterFillCache_eq_min_of_nonneg P hC₁.1, waterFillCache_eq_min_of_nonneg P hC₂.1,
      ← hmStar, min_eq_left (hlt.le.trans hC₂.2), min_eq_left hC₂.2]
    exact hlt

/-- Existence and uniqueness of `C0 ∈ [0, max_m λ_m]` with `∑_m waterFillCache P C0 m = xbar`
for any `xbar ∈ [0, P.totalUserDensity]`. -/
theorem existsUnique_waterFillLevel {M : ℕ} [NeZero M] (P : SystemParams M) {xbar : ℝ}
    (hx : xbar ∈ Icc 0 P.totalUserDensity) :
    ∃! C0 : ℝ, C0 ∈ Icc 0 (maxUserDensity P) ∧ ∑ m, waterFillCache P C0 m = xbar := by
  set S : ℝ → ℝ := fun C0 => ∑ m, waterFillCache P C0 m
  have hS0 : S 0 = 0 := Finset.sum_eq_zero fun m _ => by
    rw [waterFillCache_eq_min_of_nonneg P le_rfl, min_eq_left (P.userDensity_pos m).le]
  have hSmax : S (maxUserDensity P) = P.totalUserDensity :=
    (Finset.sum_congr rfl fun m _ => by
      rw [waterFillCache_eq_min_of_nonneg P (maxUserDensity_pos P).le,
        min_eq_right (le_maxUserDensity P m)]).trans P.totalUserDensity_def.symm
  have hcont : Continuous S := by
    classical
    suffices ∀ s : Finset (Fin M), Continuous (fun C0 => ∑ m ∈ s, waterFillCache P C0 m) from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s has ih =>
      simp only [Finset.sum_insert has, waterFillCache_apply]
      exact (continuous_const.max (continuous_id.min continuous_const)).add ih
  obtain ⟨C0, hC0_mem, hC0_eq⟩ := intermediate_value_Icc (maxUserDensity_pos P).le
    hcont.continuousOn (by rwa [hS0, hSmax] : xbar ∈ Icc (S 0) (S (maxUserDensity P)))
  exact ⟨C0, ⟨hC0_mem, hC0_eq⟩, fun C' ⟨hC'_mem, hC'_eq⟩ =>
    (strictMonoOn_sum_waterFillCache P).injOn hC'_mem hC0_mem (hC'_eq.trans hC0_eq.symm)⟩

/-- Water-filling satisfies the full KKT conditions with multiplier `η = g(C_0) > 0`. -/
theorem waterFillCache_satisfies_kkt {M : ℕ} (P : SystemParams M) {xbar C0 : ℝ}
    (hx_pos : 0 < xbar) (hx_le : xbar ≤ P.totalUserDensity) (hC0 : 0 ≤ C0)
    (hsum : ∑ m, waterFillCache P C0 m = xbar) :
    0 < unbiasedGradComponent P xbar C0 ∧
      IsUnbiasedKKT P xbar (waterFillCache P C0) (unbiasedGradComponent P xbar C0) (fun _ => 0)
        (fun m => unbiasedGradComponent P xbar (waterFillCache P C0 m) -
          unbiasedGradComponent P xbar C0) := by
  have hanti := antitoneOn_unbiasedGradComponent P hx_pos hx_le
  have hwf := (SystemParams.isFeasibleCache_iff P _).1 (waterFillCache_isFeasibleCache P C0)
  rw [isUnbiasedKKT_iff]
  refine ⟨unbiasedGradComponent_pos P hx_pos hx_le hC0, waterFillCache_isFeasibleCache P C0,
    hsum, ?_, by rw [hsum, sub_self, mul_zero], ?_, fun m => by ring⟩
  · exact fun m => ⟨le_rfl, sub_nonneg.2 (hanti (hwf m).1 hC0
      (waterFillCache_eq_min_of_nonneg P hC0 m ▸ min_le_left C0 _))⟩
  · intro m; refine ⟨zero_mul _, ?_⟩; rw [waterFillCache_eq_min_of_nonneg P hC0]
    rcases le_total C0 (P.userDensity m) with hle | hge
    · rw [min_eq_left hle, sub_self, zero_mul]
    · rw [min_eq_right hge, sub_self, mul_zero]

private lemma subObjTerm_le_linear {M : ℕ} (P : SystemParams M) {xbar u v : ℝ}
    (hx_pos : 0 < xbar) (hx_le : xbar ≤ P.totalUserDensity) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    v * successKernel (unbiasedPhiTerm P xbar v) ≤
      u * successKernel (unbiasedPhiTerm P xbar u) +
        unbiasedGradComponent P xbar u * (v - u) := by
  set h : ℝ → ℝ := fun z => z * successKernel (unbiasedPhiTerm P xbar z)
  have hanti := antitoneOn_unbiasedGradComponent P hx_pos hx_le
  have hmvt : ∀ {a b : ℝ}, 0 ≤ a → a < b →
      ∃ ξ ∈ Ioo a b, h b - h a = unbiasedGradComponent P xbar ξ * (b - a) := fun {a b} ha hab => by
    have hd : ∀ z ≥ 0, HasDerivAt h (unbiasedGradComponent P xbar z) z := fun z hz =>
      hasDerivAt_unbiasedSubObjTerm P (unbiasedPhiTerm_pos P hx_pos hx_le hz).ne'
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope h (unbiasedGradComponent P xbar) hab
      (fun z hz => (hd z (ha.trans hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (ha.trans hz.1.le))
    exact ⟨ξ, hξ, ((eq_div_iff (sub_pos.2 hab).ne').mp hs).symm⟩
  rcases lt_trichotomy u v with huv | rfl | hvu
  · obtain ⟨ξ, hξ, heq⟩ := hmvt hu huv
    nlinarith [hanti hu (hu.trans hξ.1.le) hξ.1.le, sub_pos.2 huv]
  · simp
  · obtain ⟨ξ, hξ, heq⟩ := hmvt hv hvu
    nlinarith [hanti (hv.trans hξ.1.le) hu hξ.2.le, sub_pos.2 hvu]

/-- Any KKT solution of `𝒫2.1` globally maximizes `unbiasedSubObj P xbar` over the feasible set. -/
theorem isMax_of_isUnbiasedKKT {M : ℕ} (P : SystemParams M) {xbar : ℝ}
    {c c' : Fin M → ℝ} {η : ℝ} {μ ν : Fin M → ℝ}
    (hx_pos : 0 < xbar) (hx_le : xbar ≤ P.totalUserDensity)
    (hkkt : IsUnbiasedKKT P xbar c η μ ν)
    (hc'_feas : P.IsFeasibleCache c') (hc'_sum : ∑ m, c' m = xbar) :
    unbiasedSubObj P xbar c' ≤ unbiasedSubObj P xbar c := by
  rcases (isUnbiasedKKT_iff P xbar c η μ ν).1 hkkt with ⟨hc_feas, hc_sum, hdual, _, hcompl, hstat⟩
  rw [SystemParams.isFeasibleCache_iff] at hc_feas hc'_feas
  have hgrad : ∀ m, unbiasedGradComponent P xbar (c m) = η - μ m + ν m := fun m => by
    linarith [hstat m]
  have hdir : ∑ m, unbiasedGradComponent P xbar (c m) * (c' m - c m) ≤ 0 := by
    have h1 : ∑ m, unbiasedGradComponent P xbar (c m) * (c' m - c m) =
        η * (∑ m, c' m - ∑ m, c m) + ∑ m, (-μ m * (c' m - c m) + ν m * (c' m - c m)) := by
      simp only [hgrad, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [h1, hc'_sum, hc_sum, sub_self, mul_zero, zero_add]
    exact Finset.sum_nonpos fun m _ => by nlinarith [(hcompl m).1, (hcompl m).2, (hdual m).1,
      (hdual m).2, (hc'_feas m).1, (hc'_feas m).2]
  have hsum_le := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) =>
    subObjTerm_le_linear P hx_pos hx_le (hc_feas m).1 (hc'_feas m).1
  rw [Finset.sum_add_distrib] at hsum_le; rw [unbiasedSubObj_def, unbiasedSubObj_def]; linarith

/-- `waterFillCache P C0` is the **unique global maximizer** of `unbiasedSubObj P xbar` over
`{c | P.IsFeasibleCache c ∧ ∑ m, c m = xbar}` for every `xbar ∈ [0, P.totalUserDensity]`. -/
theorem waterFillCache_isUniqueGlobalMax {M : ℕ} (P : SystemParams M) {xbar C0 : ℝ}
    (hx : xbar ∈ Icc 0 P.totalUserDensity) (hC0 : 0 ≤ C0)
    (hsum : ∑ m, waterFillCache P C0 m = xbar) :
    P.IsFeasibleCache (waterFillCache P C0) ∧
      (∀ c, P.IsFeasibleCache c → ∑ m, c m = xbar →
        unbiasedSubObj P xbar c ≤ unbiasedSubObj P xbar (waterFillCache P C0)) ∧
      (∀ c, P.IsFeasibleCache c → ∑ m, c m = xbar → c ≠ waterFillCache P C0 →
        unbiasedSubObj P xbar c < unbiasedSubObj P xbar (waterFillCache P C0)) := by
  have hwf_feas := waterFillCache_isFeasibleCache P C0
  have hwf_iff := (SystemParams.isFeasibleCache_iff P _).1 hwf_feas
  have hzero_uniq : ∀ c, P.IsFeasibleCache c → ∑ m, c m = 0 → (hx0 : xbar = 0) →
      c = waterFillCache P C0 := fun c hc hc0 hx0 => by
    have hc' := (SystemParams.isFeasibleCache_iff P c).1 hc
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => (hc' m).1).1 hc0
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => (hwf_iff m).1).1 (hx0 ▸ hsum)
    ext m; rw [h1 m (Finset.mem_univ m), h2 m (Finset.mem_univ m)]
  have hmax : ∀ c, P.IsFeasibleCache c → ∑ m, c m = xbar →
      unbiasedSubObj P xbar c ≤ unbiasedSubObj P xbar (waterFillCache P C0) :=
    fun c hc_feas hc_sum => (eq_or_lt_of_le hx.1).elim
      (fun hx0 => by rw [hzero_uniq c hc_feas (hx0.symm ▸ hc_sum) hx0.symm])
      (fun hx_pos => isMax_of_isUnbiasedKKT P hx_pos hx.2
        (waterFillCache_satisfies_kkt P hx_pos hx.2 hC0 hsum).2 hc_feas hc_sum)
  refine ⟨hwf_feas, hmax, fun c hc_feas hc_sum hne => ?_⟩
  rcases eq_or_lt_of_le hx.1 with hx0 | hx_pos
  · exact absurd (hzero_uniq c hc_feas (hx0.symm ▸ hc_sum) hx0.symm) hne
  · rcases eq_or_lt_of_le hx.2 with hx_top | hx_lt
    · exfalso; apply hne; have hc' := (SystemParams.isFeasibleCache_iff P c).1 hc_feas
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => sub_nonneg.2 (hc' m).2).1
        (by rw [Finset.sum_sub_distrib, ← P.totalUserDensity_def, hc_sum, hx_top, sub_self])
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => sub_nonneg.2 (hwf_iff m).2).1
        (by rw [Finset.sum_sub_distrib, ← P.totalUserDensity_def, hsum, hx_top, sub_self])
      ext m; linarith [h1 m (Finset.mem_univ m), h2 m (Finset.mem_univ m)]
    · have hconc := strictConcaveOn_unbiasedSubObj P hx_pos hx_lt
      have hmid := hconc.1 ⟨hc_feas, hc_sum⟩ ⟨hwf_feas, hsum⟩
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hstr := hconc.2 ⟨hc_feas, hc_sum⟩ ⟨hwf_feas, hsum⟩ hne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hstr; linarith [hmax _ hmid.1 hmid.2]

private lemma card_filter_lt_val {M n : ℕ} (hn : n ≤ M) :
    ((Finset.univ : Finset (Fin M)).filter (fun i : Fin M => i.1 < n)).card = n := by
  let f : Fin n ↪ Fin M := ⟨fun j => ⟨j.1, j.2.trans_le hn⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have heq : (Finset.univ : Finset (Fin M)).filter (fun i : Fin M => i.1 < n) =
      Finset.univ.map f := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma sum_waterFillCache_cutoff {M : ℕ} {P : SystemParams M} {C0 : ℝ} {n : ℕ}
    (hn : n ≤ M) (hC0 : 0 ≤ C0) (hlt : ∀ i : Fin M, i.1 < n → P.userDensity i ≤ C0)
    (hge : ∀ i : Fin M, ¬ i.1 < n → C0 ≤ P.userDensity i) :
    ∑ m, waterFillCache P C0 m =
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < n), P.userDensity i) +
        ((M : ℝ) - (n : ℝ)) * C0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin M => i.1 < n)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < n), waterFillCache P C0 i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < n), P.userDensity i :=
    Finset.sum_congr rfl fun i hi => by
      rw [waterFillCache_eq_min_of_nonneg P hC0, min_eq_right (hlt i (Finset.mem_filter.mp hi).2)]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin M => ¬ i.1 < n), waterFillCache P C0 i =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin M => ¬ i.1 < n), C0 :=
    Finset.sum_congr rfl fun i hi => by
      rw [waterFillCache_eq_min_of_nonneg P hC0, min_eq_left (hge i (Finset.mem_filter.mp hi).2)]
  have hcompl : (Finset.univ.filter (fun i : Fin M => ¬ i.1 < n)) =
      (Finset.univ.filter (fun i : Fin M => i.1 < n))ᶜ := by ext i; simp
  rw [h1, h2, Finset.sum_const, hcompl, Finset.card_compl, Fintype.card_fin,
    card_filter_lt_val hn, nsmul_eq_mul, Nat.cast_sub hn]

/-- Closed-form water-filling level `C_0 = x̄ / M` when `x̄ / M ≤ λ_1` (`Eq. (46)`, branch 1). -/
theorem waterFillLevel_eq_div_card {M : ℕ} [NeZero M] {P : SystemParams M} {xbar : ℝ}
    (hmono : Monotone P.userDensity) (hx_nonneg : 0 ≤ xbar)
    (hle : xbar / (M : ℝ) ≤ P.userDensity ⟨0, NeZero.pos M⟩) :
    xbar / (M : ℝ) ∈ Icc 0 (maxUserDensity P) ∧
      ∑ m, waterFillCache P (xbar / (M : ℝ)) m = xbar := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hc0 : 0 ≤ xbar / (M : ℝ) := div_nonneg hx_nonneg hM_pos.le
  refine ⟨⟨hc0, hle.trans (le_maxUserDensity P ⟨0, NeZero.pos M⟩)⟩, ?_⟩
  rw [sum_waterFillCache_cutoff (Nat.zero_le M) hc0 (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun m _ => hle.trans (hmono (Fin.zero_le m)))]
  simp [mul_div_cancel₀ xbar hM_pos.ne']

/-- Closed-form water-filling level `C_0 = (x̄ - ∑_{i < n} λ_i) / (M - n)`
(`Eq. (46)`, branch 2). -/
theorem waterFillLevel_eq_sub_sum_div {M : ℕ} [NeZero M] {P : SystemParams M} {xbar : ℝ}
    (hmono : Monotone P.userDensity) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < M)
    (hgt : P.userDensity ⟨n - 1, by omega⟩ <
      (xbar - ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < n), P.userDensity i) /
        ((M : ℝ) - (n : ℝ)))
    (hle : (xbar - ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < n), P.userDensity i) /
        ((M : ℝ) - (n : ℝ)) ≤ P.userDensity ⟨n, hn2⟩) :
    let C0 := (xbar - ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < n), P.userDensity i) /
      ((M : ℝ) - (n : ℝ))
    C0 ∈ Icc 0 (maxUserDensity P) ∧ ∑ m, waterFillCache P C0 m = xbar := by
  intro C0
  have hC0_pos : 0 < C0 := (P.userDensity_pos ⟨n - 1, by omega⟩).trans hgt
  have hMn_ne : (M : ℝ) - (n : ℝ) ≠ 0 := by linarith [show (n : ℝ) < M from Nat.cast_lt.mpr hn2]
  refine ⟨⟨hC0_pos.le, hle.trans (le_maxUserDensity P ⟨n, hn2⟩)⟩, ?_⟩
  rw [sum_waterFillCache_cutoff hn2.le hC0_pos.le
    (fun i hi => (hmono (Fin.mk_le_mk.mpr (by omega : i.1 ≤ n - 1))).trans hgt.le)
    (fun i hi => hle.trans (hmono (Fin.mk_le_mk.mpr (by omega : n ≤ i.1))))]
  dsimp only [C0]; rw [mul_div_cancel₀ _ hMn_ne, add_sub_cancel]

/-- Exhaustive piecewise closed-form classification (`Eq. (46)`) under `Monotone P.userDensity`. -/
theorem waterFillLevel_closedForm_dichotomy {M : ℕ} [NeZero M] {P : SystemParams M}
    {xbar C0 : ℝ} (hmono : Monotone P.userDensity) (_hx : xbar ∈ Icc 0 P.totalUserDensity)
    (hC0_mem : C0 ∈ Icc 0 (maxUserDensity P)) (hsum : ∑ m, waterFillCache P C0 m = xbar) :
    (xbar / (M : ℝ) ≤ P.userDensity ⟨0, NeZero.pos M⟩ ∧ C0 = xbar / (M : ℝ)) ∨
      ∃ (n : ℕ) (_hn1 : 1 ≤ n) (hn2 : n < M),
        P.userDensity ⟨n - 1, by omega⟩ <
            (xbar - ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < n), P.userDensity i) /
              ((M : ℝ) - (n : ℝ)) ∧
          (xbar - ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < n), P.userDensity i) /
              ((M : ℝ) - (n : ℝ)) ≤ P.userDensity ⟨n, hn2⟩ ∧
          C0 = (xbar - ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < n), P.userDensity i) /
            ((M : ℝ) - (n : ℝ)) := by
  classical
  set Slt := (Finset.univ : Finset (Fin M)).filter (fun i : Fin M => P.userDensity i < C0)
  set n := Slt.card
  have hmax_le : maxUserDensity P ≤
      P.userDensity ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ := by
    rw [maxUserDensity_def, Finset.sup'_le_iff]
    exact fun i _ => hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))
  have hn_lt : n < M := by
    have hnot : (⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ : Fin M) ∉ Slt := by
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; linarith [hC0_mem.2]
    exact Fintype.card_fin M ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => hnot (h ▸ Finset.mem_univ _)⟩)
  have hSlt_eq : Slt = Finset.univ.filter (fun i : Fin M => i.1 < n) := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [card_filter_lt_val hn_lt.le])
    intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; by_contra hge
    have hsub : Finset.univ.filter (fun j : Fin M => j.1 < i.1 + 1) ⊆ Slt := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (hmono (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2))).trans_lt
          (Finset.mem_filter.mp hi).2⟩
    have hc := Finset.card_le_card hsub
    rw [card_filter_lt_val (Nat.succ_le_of_lt i.2)] at hc; omega
  have hiff_lt : ∀ i : Fin M, P.userDensity i < C0 ↔ i.1 < n := fun i => by
    simpa [Slt] using Finset.ext_iff.mp hSlt_eq i
  have hxbar_eq := hsum.symm.trans (sum_waterFillCache_cutoff hn_lt.le hC0_mem.1
    (fun i hi => ((hiff_lt i).mpr hi).le) (fun i hi => not_lt.mp (mt (hiff_lt i).mp hi)))
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · left
    have hC0_le : C0 ≤ P.userDensity ⟨0, NeZero.pos M⟩ :=
      not_lt.mp fun h => Nat.not_lt_zero _ (hn0 ▸ (hiff_lt ⟨0, NeZero.pos M⟩).mp h)
    simp only [hn0, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, zero_add,
      Nat.cast_zero, sub_zero] at hxbar_eq
    have hval : C0 = xbar / (M : ℝ) := by
      rw [hxbar_eq, mul_div_cancel_left₀ C0 (Nat.cast_ne_zero.mpr (NeZero.ne M))]
    exact ⟨hval ▸ hC0_le, hval⟩
  · right
    have hgt : P.userDensity ⟨n - 1, by omega⟩ < C0 :=
      (hiff_lt ⟨n - 1, by omega⟩).mpr (by simp only; omega)
    have hle : C0 ≤ P.userDensity ⟨n, hn_lt⟩ := not_lt.mp (mt (hiff_lt ⟨n, hn_lt⟩).mp (by simp))
    have hMn_ne : (M : ℝ) - (n : ℝ) ≠ 0 := by linarith [show (n : ℝ) < M from Nat.cast_lt.mpr hn_lt]
    have hval : C0 = (xbar - ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < n), P.userDensity i) /
        ((M : ℝ) - (n : ℝ)) := by rw [hxbar_eq, add_sub_cancel_left, mul_div_cancel_left₀ C0 hMn_ne]
    exact ⟨n, hn_pos, hn_lt, hval ▸ hgt, hval ▸ hle, hval⟩

/-- Number of positive grid steps `⌊λ_0 / δ_x⌋` in the 1D search (`line 604`). -/
noncomputable def unbiasedSearchSteps {M : ℕ} (P : SystemParams M) (δ_x : ℝ) : ℕ :=
  Nat.floor (P.totalUserDensity / δ_x)

theorem unbiasedSearchSteps_def {M : ℕ} (P : SystemParams M) (δ_x : ℝ) :
    unbiasedSearchSteps P δ_x = Nat.floor (P.totalUserDensity / δ_x) := by rw [unbiasedSearchSteps]

/-- Positive 1D exhaustive-search grid `{k δ_x : 1 ≤ k ≤ ⌊λ_0 / δ_x⌋} ⊆ [0, λ_0]`. -/
noncomputable def unbiasedSearchGrid {M : ℕ} (P : SystemParams M) (δ_x : ℝ) : Finset ℝ :=
  (Finset.Icc 1 (unbiasedSearchSteps P δ_x)).image (fun k : ℕ => (k : ℝ) * δ_x)

theorem unbiasedSearchGrid_def {M : ℕ} (P : SystemParams M) (δ_x : ℝ) :
    unbiasedSearchGrid P δ_x =
      (Finset.Icc 1 (unbiasedSearchSteps P δ_x)).image (fun k : ℕ => (k : ℝ) * δ_x) := by
  rw [unbiasedSearchGrid]

/-- Exact cardinality `⌊λ_0 / δ_x⌋`, containment in `[0, λ_0]`, and `δ_x`-resolution of the 1D
search grid (`arXiv:1908.00786v1`, lines 525–526, 603–604). -/
theorem unbiasedSearchGrid_card_and_approx {M : ℕ} (P : SystemParams M) {δ_x : ℝ}
    (hδ : 0 < δ_x) :
    (unbiasedSearchGrid P δ_x).card = Nat.floor (P.totalUserDensity / δ_x) ∧
      (∀ x ∈ unbiasedSearchGrid P δ_x, x ∈ Icc 0 P.totalUserDensity) ∧
      (∀ x ∈ Icc 0 P.totalUserDensity,
        let k := Nat.floor (x / δ_x)
        k ≤ unbiasedSearchSteps P δ_x ∧ (k : ℝ) * δ_x ∈ Icc 0 P.totalUserDensity ∧
          0 ≤ x - (k : ℝ) * δ_x ∧ x - (k : ℝ) * δ_x < δ_x) := by
  have htot : 0 ≤ P.totalUserDensity :=
    P.totalUserDensity_def ▸ Finset.sum_nonneg fun m _ => (P.userDensity_pos m).le
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [unbiasedSearchGrid_def, Finset.card_image_of_injective _
      fun a b h => Nat.cast_injective (mul_right_cancel₀ hδ.ne' h)]
    simp [unbiasedSearchSteps_def]
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (unbiasedSearchGrid_def P δ_x ▸ hx)
    rw [Finset.mem_Icc, unbiasedSearchSteps_def] at hk
    exact ⟨mul_nonneg (Nat.cast_nonneg k) hδ.le, (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hk.2).trans (Nat.floor_le (div_nonneg htot hδ.le))) hδ.le).trans_eq
      (div_mul_cancel₀ _ hδ.ne')⟩
  · dsimp only
    have hk_le : (Nat.floor (x / δ_x) : ℝ) * δ_x ≤ x :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hx.1 hδ.le)) hδ.le).trans_eq
        (div_mul_cancel₀ _ hδ.ne')
    have hx_lt : x < ((Nat.floor (x / δ_x) : ℝ) + 1) * δ_x := by
      simpa [div_mul_cancel₀ _ hδ.ne'] using
        mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (x / δ_x)) hδ
    rw [unbiasedSearchSteps_def]
    exact ⟨Nat.floor_mono (div_le_div_of_nonneg_right hx.2 hδ.le),
      ⟨mul_nonneg (Nat.cast_nonneg _) hδ.le, hk_le.trans hx.2⟩, sub_nonneg.2 hk_le, by linarith⟩

private noncomputable def mkUnbiasedFin2Params (lam : Fin 2 → ℝ)
    (hlam : ∀ m, 0 < lam m) : SystemParams 2 where
  userDensity := lam
  trustBias := ![0.5, 0.5]
  d2dPower := 0.0316
  bsPower := 0.1
  bsDensity := 0.0001
  pathLossExp := 3
  maxDist := 15
  sirThreshold := 2
  userDensity_pos := hlam
  trustBias_pos := by intro m; fin_cases m <;> norm_num
  sum_trustBias_eq_one := by simp [Fin.sum_univ_two]; norm_num
  d2dPower_pos := by norm_num
  bsPower_pos := by norm_num
  bsDensity_nonneg := by norm_num
  two_lt_pathLossExp := by norm_num
  maxDist_pos := by norm_num
  sirThreshold_pos := by norm_num

private lemma mkUnbiasedFin2_isUnbiased (lam : Fin 2 → ℝ) (hlam : ∀ m, 0 < lam m) :
    IsUnbiased (mkUnbiasedFin2Params lam hlam) :=
  (isUnbiased_iff _).mpr fun m k => by fin_cases m <;> fin_cases k <;> rfl

private noncomputable def errataUnbiasedParams : SystemParams 2 :=
  mkUnbiasedFin2Params ![0.02, 0.02] (fun m => by fin_cases m <;> norm_num)

private noncomputable def errataUnbiasedCache : Fin 2 → ℝ := ![0.01, 0.01]

private lemma errataUnbiased_setup :
    IsUnbiased errataUnbiasedParams ∧
      (∀ m, 0 < errataUnbiasedCache m) ∧
      errataUnbiasedParams.IsFeasibleCache errataUnbiasedCache ∧
      ∑ m, errataUnbiasedCache m = 0.02 ∧
      errataUnbiasedParams.totalUserDensity = 0.04 := by
  refine ⟨mkUnbiasedFin2_isUnbiased _ _, fun m => by fin_cases m <;> norm_num [errataUnbiasedCache],
    (errataUnbiasedParams.isFeasibleCache_iff _).2 fun m => by
      fin_cases m <;> constructor <;>
        norm_num [errataUnbiasedParams, mkUnbiasedFin2Params, errataUnbiasedCache],
    by simp [Fin.sum_univ_two, errataUnbiasedCache]; norm_num,
    by simp [SystemParams.totalUserDensity_def, Fin.sum_univ_two, errataUnbiasedParams,
      mkUnbiasedFin2Params]; norm_num⟩

/-- Non-vacuity check on `M = 2` with `λ = (0.01, 0.03)` and `x̄ = 0.03 ∈ (0, 0.04)`, exercising
the active cutoff branch (`n = 1`) of `waterFillCache`. -/
theorem exists_unbiased_waterFill_fin2 :
    ∃ (P : SystemParams 2) (xbar C0 : ℝ),
      IsUnbiased P ∧ Monotone P.userDensity ∧ 0 < xbar ∧ xbar < P.totalUserDensity ∧
        0 < unbiasedActiveRatio P xbar ∧ C0 = 0.02 ∧ waterFillCache P C0 0 = 0.01 ∧
        waterFillCache P C0 1 = 0.02 ∧ ∑ m, waterFillCache P C0 m = xbar := by
  let P := mkUnbiasedFin2Params ![0.01, 0.03] (fun m => by fin_cases m <;> norm_num)
  have hU : IsUnbiased P := mkUnbiasedFin2_isUnbiased _ _
  have hmono : Monotone P.userDensity := by
    intro m k hmk; fin_cases m <;> fin_cases k <;> simp_all [P, mkUnbiasedFin2Params]; norm_num
  have htot : P.totalUserDensity = 0.04 := by
    simp [SystemParams.totalUserDensity_def, Fin.sum_univ_two, P, mkUnbiasedFin2Params]; norm_num
  have hx_pos : (0 : ℝ) < 0.03 := by norm_num
  have hx_lt : (0.03 : ℝ) < P.totalUserDensity := by rw [htot]; norm_num
  refine ⟨P, 0.03, 0.02, hU, hmono, hx_pos, hx_lt, unbiasedActiveRatio_pos P hx_pos hx_lt, rfl,
    ?_, ?_, ?_⟩ <;>
    (simp [waterFillCache_apply, Fin.sum_univ_two, P, mkUnbiasedFin2Params]; norm_num)

/-- Compiling counterexample showing that omitting the factor `(\lambda_0 - \bar{x})` in Eq. (36)
(`arXiv:1908.00786v1`, line 523) makes the unscaled objective `\mathcal{F}(c | \bar{x})` strictly
higher at the full-caching point `c = \lambda` (`x̄ = λ_0`, offloading gain `0`) than at any
interior point with sum `x_1 = 0.02`, even though `c_1 = (0.01, 0.01)` yields positive gain. -/
theorem errata_P22_missing_ur_factor_counterexample :
    ∃ (P : SystemParams 2) (c₁ : Fin 2 → ℝ),
      IsUnbiased P ∧ (∀ m, 0 < c₁ m) ∧ P.IsFeasibleCache c₁ ∧
      ∑ m, c₁ m < P.totalUserDensity ∧
      (∀ c, P.IsFeasibleCache c → ∑ m, c m = ∑ m, c₁ m →
        unbiasedSubObj P (∑ m, c₁ m) c < unbiasedSubObj P P.totalUserDensity P.userDensity) ∧
      P.totalOffloadingGain P.userDensity = 0 ∧ 0 < P.totalOffloadingGain c₁ := by
  let P := errataUnbiasedParams
  let c₁ := errataUnbiasedCache
  obtain ⟨hU, hc₁_pos, hc₁_feas, hx₁_eq, htot⟩ := errataUnbiased_setup
  have hx₁_pos : 0 < ∑ m, c₁ m := by linarith
  have hx₁_lt : ∑ m, c₁ m < P.totalUserDensity := by linarith
  have htot_pos : 0 < P.totalUserDensity := hx₁_pos.trans hx₁_lt
  have hanti_f : AntitoneOn successKernel (Ici 0) :=
    (strictAntiOn_of_deriv_neg (convex_Ici 0) continuous_successKernel.continuousOn fun t ht => by
      rw [interior_Ici] at ht
      rw [(hasDerivAt_successKernel ht.ne').deriv]
      exact successKernelDeriv_neg ht).antitoneOn
  have hρ0 : unbiasedActiveRatio P P.totalUserDensity = 0 := by
    obtain ⟨a, b, ha, _, _, hab_eq, heq⟩ := unbiasedActiveRatio_ratio_form P htot_pos le_rfl
    have hda : a ^ (-(7 / 2 : ℝ)) * TauCeti.lowerIncompleteGamma (7 / 2 : ℝ) a ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos ha _) (lowerIncompleteGamma_pos_of_pos (by norm_num) ha)).ne'
    rw [heq, ← hab_eq rfl, div_self hda, sub_self]
  set b := P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp
  have hb_nn : 0 ≤ b := mul_nonneg P.bsDensity_nonneg
    (thetaB_pos P.sirThreshold_pos P.bsPower_pos P.d2dPower_pos P.two_lt_pathLossExp).le
  have hpiR : 0 < Real.pi * P.maxDist ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos)
  have htop_obj : unbiasedSubObj P P.totalUserDensity P.userDensity =
      P.totalUserDensity * successKernel (Real.pi * P.maxDist ^ 2 * (P.totalUserDensity + b)) := by
    rw [unbiasedSubObj_def]
    have hterm : ∀ m : Fin 2,
        unbiasedPhiTerm P P.totalUserDensity (P.userDensity m) =
          Real.pi * P.maxDist ^ 2 * (P.totalUserDensity + b) := fun m => by
      rw [unbiasedPhiTerm_def, hρ0]; ring
    simp only [hterm, ← Finset.sum_mul, ← P.totalUserDensity_def]
  refine ⟨P, c₁, hU, hc₁_pos, hc₁_feas, hx₁_lt, fun c hc hsum => ?_, ?_, ?_⟩
  · have hcb := (P.isFeasibleCache_iff c).1 hc
    have hρ_nn := (unbiasedActiveRatio_nonneg_and_lt_one P hx₁_pos hx₁_lt.le).1
    have hthI := (thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp).le
    have hphi_base_pos : 0 < Real.pi * P.maxDist ^ 2 * (∑ m, c₁ m + b) :=
      mul_pos hpiR (by linarith)
    have hle1 : unbiasedSubObj P (∑ m, c₁ m) c ≤
        (∑ m, c₁ m) * successKernel (Real.pi * P.maxDist ^ 2 * (∑ m, c₁ m + b)) := by
      rw [unbiasedSubObj_def]
      calc ∑ m, c m * successKernel (unbiasedPhiTerm P (∑ k, c₁ k) (c m))
          ≤ ∑ m, c m * successKernel (Real.pi * P.maxDist ^ 2 * (∑ k, c₁ k + b)) := by
            refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hanti_f
              hphi_base_pos.le (unbiasedPhiTerm_pos P hx₁_pos hx₁_lt.le (hcb m).1).le ?_)
              (hcb m).1
            rw [unbiasedPhiTerm_def]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
              (mul_nonneg (mul_nonneg (hcb m).1 hρ_nn) hthI)) hpiR.le
        _ = (∑ m, c₁ m) * successKernel (Real.pi * P.maxDist ^ 2 * (∑ m, c₁ m + b)) := by
            rw [← Finset.sum_mul, hsum]
    have htop_phi_pos : 0 < Real.pi * P.maxDist ^ 2 * (P.totalUserDensity + b) :=
      mul_pos hpiR (by linarith)
    have hlt2 : (∑ m, c₁ m) * successKernel (Real.pi * P.maxDist ^ 2 * (∑ m, c₁ m + b)) <
        P.totalUserDensity *
          successKernel (Real.pi * P.maxDist ^ 2 * (P.totalUserDensity + b)) := by
      rw [successKernel_of_ne_zero hphi_base_pos.ne', successKernel_of_ne_zero htop_phi_pos.ne']
      have hfac1 : (∑ m, c₁ m) / (Real.pi * P.maxDist ^ 2 * (∑ m, c₁ m + b)) ≤
          P.totalUserDensity / (Real.pi * P.maxDist ^ 2 * (P.totalUserDensity + b)) := by
        rw [div_le_div_iff₀ hphi_base_pos htop_phi_pos]
        nlinarith [hpiR, mul_le_mul_of_nonneg_left hx₁_lt.le hb_nn]
      have hfac2 : 1 - Real.exp (-(Real.pi * P.maxDist ^ 2 * (∑ m, c₁ m + b))) <
          1 - Real.exp (-(Real.pi * P.maxDist ^ 2 * (P.totalUserDensity + b))) := by
        have hexp : Real.exp (-(Real.pi * P.maxDist ^ 2 * (P.totalUserDensity + b))) <
            Real.exp (-(Real.pi * P.maxDist ^ 2 * (∑ m, c₁ m + b))) :=
          Real.exp_lt_exp.2 (by nlinarith [hpiR])
        linarith
      have hnum_pos : 0 < 1 - Real.exp (-(Real.pi * P.maxDist ^ 2 * (∑ m, c₁ m + b))) := by
        linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hphi_base_pos)]
      have hq_pos : 0 < P.totalUserDensity / (Real.pi * P.maxDist ^ 2 * (P.totalUserDensity + b)) :=
        div_pos htot_pos htop_phi_pos
      calc (∑ m, c₁ m) * ((1 - Real.exp (-(Real.pi * P.maxDist ^ 2 * (∑ m, c₁ m + b)))) /
            (Real.pi * P.maxDist ^ 2 * (∑ m, c₁ m + b)))
          = ((∑ m, c₁ m) / (Real.pi * P.maxDist ^ 2 * (∑ m, c₁ m + b))) *
              (1 - Real.exp (-(Real.pi * P.maxDist ^ 2 * (∑ m, c₁ m + b)))) := by ring
        _ ≤ (P.totalUserDensity / (Real.pi * P.maxDist ^ 2 * (P.totalUserDensity + b))) *
              (1 - Real.exp (-(Real.pi * P.maxDist ^ 2 * (∑ m, c₁ m + b)))) :=
            mul_le_mul_of_nonneg_right hfac1 hnum_pos.le
        _ < (P.totalUserDensity / (Real.pi * P.maxDist ^ 2 * (P.totalUserDensity + b))) *
              (1 - Real.exp (-(Real.pi * P.maxDist ^ 2 * (P.totalUserDensity + b)))) :=
            mul_lt_mul_of_pos_left hfac2 hq_pos
        _ = P.totalUserDensity * ((1 - Real.exp (-(Real.pi * P.maxDist ^ 2 *
              (P.totalUserDensity + b)))) / (Real.pi * P.maxDist ^ 2 *
              (P.totalUserDensity + b))) := by ring
    exact hle1.trans_lt (hlt2.trans_eq htop_obj.symm)
  · rw [P.totalOffloadingGain_eq_sub_mul, totalCacheDensity_def, ← P.totalUserDensity_def,
      sub_self, zero_mul]
  · rw [totalOffloadingGain_eq_unbiasedSubObj hU hc₁_pos
        (fun m => ((P.isFeasibleCache_iff c₁).1 hc₁_feas m).2) rfl,
      unbiasedSubObj_def]
    have hsub_pos : 0 < P.totalUserDensity - ∑ m, c₁ m := sub_pos.2 hx₁_lt
    have hsum_pos : 0 < ∑ m, c₁ m * successKernel (unbiasedPhiTerm P (∑ k, c₁ k) (c₁ m)) := by
      refine Finset.sum_pos (fun m _ => ?_) Finset.univ_nonempty
      have hphi := unbiasedPhiTerm_pos P hx₁_pos hx₁_lt.le (hc₁_pos m).le (cm := c₁ m)
      rw [successKernel_of_ne_zero hphi.ne']
      have hexp : Real.exp (-unbiasedPhiTerm P (∑ k, c₁ k) (c₁ m)) < 1 :=
        Real.exp_lt_one_iff.2 (by linarith)
      exact mul_pos (hc₁_pos m) (div_pos (by linarith) hphi)
    exact mul_pos (mul_pos hpiR hsub_pos) hsum_pos

/-- Compiling counterexample to the intermediate fraction `(-e^{-φ_m} φ_m^2) / φ_m^3` in
Eq. (39) (`arXiv:1908.00786v1`, line 550); the true value is `-e^{-φ_m}`. -/
theorem errata_diff2rd_exponent_counterexample :
    ∃ (P : SystemParams 2) (xbar : ℝ) (c : Fin 2 → ℝ),
      IsUnbiased P ∧ 0 < xbar ∧ xbar < P.totalUserDensity ∧ P.IsFeasibleCache c ∧
      ∑ m, c m = xbar ∧
      let φ := unbiasedPhiTerm P xbar (c 0);
      1 < φ ∧
      2 * successKernelDeriv φ + φ * successKernelSecondDeriv φ ≠
        (-Real.exp (-φ) * φ ^ 2) / φ ^ 3 := by
  let P := errataUnbiasedParams
  let c := errataUnbiasedCache
  obtain ⟨hU, hc_pos, hc_feas, hx_sum, htot⟩ := errataUnbiased_setup
  have hx_pos : (0 : ℝ) < 0.02 := by norm_num
  have hx_lt : (0.02 : ℝ) < P.totalUserDensity := by linarith
  refine ⟨P, 0.02, c, hU, hx_pos, hx_lt, hc_feas, hx_sum, ?_⟩
  dsimp only
  set φ := unbiasedPhiTerm P 0.02 (c 0)
  have hφ_gt : 1 < φ := by
    rw [show φ = unbiasedPhiTerm P 0.02 (c 0) from rfl, unbiasedPhiTerm_def]
    have hB := mul_nonneg P.bsDensity_nonneg
      (thetaB_pos P.sirThreshold_pos P.bsPower_pos P.d2dPower_pos P.two_lt_pathLossExp).le
    have hI := mul_nonneg (mul_nonneg (hc_pos 0).le
      (unbiasedActiveRatio_nonneg_and_lt_one P hx_pos hx_lt.le).1)
      (thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp).le
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpiR : 0 < Real.pi * P.maxDist ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos P.maxDist_pos)
    have hR : P.maxDist = 15 := rfl
    have h1 : (1 : ℝ) < Real.pi * P.maxDist ^ 2 * 0.02 := by rw [hR]; nlinarith
    have h2 : Real.pi * P.maxDist ^ 2 * 0.02 ≤ Real.pi * P.maxDist ^ 2 *
        (0.02 + P.bsDensity * thetaB P.sirThreshold P.bsPower P.d2dPower P.pathLossExp +
          c 0 * unbiasedActiveRatio P 0.02 * thetaI P.sirThreshold P.pathLossExp) :=
      mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl hB) hI)
        hpiR.le
    linarith
  refine ⟨hφ_gt, fun heq => ?_⟩
  have hφ_ne : φ ≠ 0 := (zero_lt_one.trans hφ_gt).ne'
  rw [two_mul_successKernelDeriv_add_mul_secondDeriv hφ_ne, eq_div_iff (pow_ne_zero 3 hφ_ne)] at heq
  have hpow : φ ^ 2 < φ ^ 3 := calc
    φ ^ 2 = 1 * φ ^ 2 := (one_mul _).symm
    _ < φ * φ ^ 2 := mul_lt_mul_of_pos_right hφ_gt (sq_pos_of_pos (zero_lt_one.trans hφ_gt))
    _ = φ ^ 3 := by ring
  have hlt : Real.exp (-φ) * φ ^ 2 < Real.exp (-φ) * φ ^ 3 :=
    mul_lt_mul_of_pos_left hpow (Real.exp_pos (-φ))
  linarith

/-- Compiling counterexample showing that the unclipped KKT stationarity display Eq. (41)
(line 561, `-g(c_m) + η = 0`) has no multiplier `η` at the unique clipped water-filling optimum
(`exists_unbiased_waterFill_fin2`, where `c_1^* = 0.01 = λ_1 < 0.02 = c_2^*` in 1-based notation,
corresponding to `Fin 2` indices `0` and `1`). -/
theorem errata_unbiasedKKT_missing_boxMultipliers_counterexample :
    ∃ (P : SystemParams 2) (xbar C0 : ℝ),
      IsUnbiased P ∧ 0 < xbar ∧ xbar < P.totalUserDensity ∧ 0 ≤ C0 ∧
      P.IsFeasibleCache (waterFillCache P C0) ∧
      ∑ m, waterFillCache P C0 m = xbar ∧
      (∀ c, P.IsFeasibleCache c → ∑ m, c m = xbar →
        unbiasedSubObj P xbar c ≤ unbiasedSubObj P xbar (waterFillCache P C0)) ∧
      ¬ ∃ η : ℝ, ∀ m : Fin 2, -unbiasedGradComponent P xbar (waterFillCache P C0 m) + η = 0 := by
  obtain ⟨P, xbar, C0, hU, _, hx_pos, hx_lt, _, hC0, hc0, hc1, hsum⟩ :=
    exists_unbiased_waterFill_fin2
  have hC0_nn : 0 ≤ C0 := by linarith
  have hmax := waterFillCache_isUniqueGlobalMax P ⟨hx_pos.le, hx_lt.le⟩ hC0_nn hsum
  refine ⟨P, xbar, C0, hU, hx_pos, hx_lt, hC0_nn, hmax.1, hsum, hmax.2.1, ?_⟩
  rintro ⟨η, hη⟩
  have hlt := strictAntiOn_unbiasedGradComponent P hx_pos hx_lt
    (by rw [hc0]; norm_num : waterFillCache P C0 0 ∈ Ici 0)
    (by rw [hc1]; norm_num : waterFillCache P C0 1 ∈ Ici 0)
    (by rw [hc0, hc1]; norm_num : waterFillCache P C0 0 < waterFillCache P C0 1)
  linarith [hη 0, hη 1]

/-- Compiling counterexample showing both discrepancies in Eq. (44) (`arXiv:1908.00786v1`,
line 572): `f(φ) + φ f'(φ) = e^{-φ} ≠ e^φ`, and `g(c_m) ≤ f(φ) < 1 < e^φ` (refuting
`g(c_m) ≥ e^{φ_m}`). -/
theorem errata_gradLowerBound_expSign_counterexample :
    ∃ (P : SystemParams 2) (xbar : ℝ) (c : Fin 2 → ℝ),
      IsUnbiased P ∧ 0 < xbar ∧ xbar < P.totalUserDensity ∧ P.IsFeasibleCache c ∧
      ∑ m, c m = xbar ∧
      let φ := unbiasedPhiTerm P xbar (c 0);
      successKernel φ + φ * successKernelDeriv φ ≠ Real.exp φ ∧
      unbiasedGradComponent P xbar (c 0) < Real.exp φ := by
  let P := errataUnbiasedParams
  let c := errataUnbiasedCache
  obtain ⟨hU, hc_pos, hc_feas, hx_sum, htot⟩ := errataUnbiased_setup
  have hx_pos : (0 : ℝ) < 0.02 := by norm_num
  have hx_lt : (0.02 : ℝ) < P.totalUserDensity := by linarith
  have hφ : 0 < unbiasedPhiTerm P 0.02 (c 0) :=
    unbiasedPhiTerm_pos P hx_pos hx_lt.le (hc_pos 0).le
  have h1_lt_exp : 1 < Real.exp (unbiasedPhiTerm P 0.02 (c 0)) := Real.one_lt_exp_iff.2 hφ
  have hexp_neg_lt_one : Real.exp (-unbiasedPhiTerm P 0.02 (c 0)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 hφ)
  have hf_lt_one : successKernel (unbiasedPhiTerm P 0.02 (c 0)) < 1 := by
    rw [successKernel_of_ne_zero hφ.ne', div_lt_one hφ]
    linarith [Real.add_one_lt_exp (neg_ne_zero.2 hφ.ne')]
  have hg_le_f : unbiasedGradComponent P 0.02 (c 0) ≤
      successKernel (unbiasedPhiTerm P 0.02 (c 0)) := by
    rw [unbiasedGradComponent_def]; dsimp only
    have hcoeff_nn : 0 ≤ thetaI P.sirThreshold P.pathLossExp * unbiasedActiveRatio P 0.02 *
        Real.pi * P.maxDist ^ 2 * c 0 := by
      have hthI := (thetaI_pos P.sirThreshold_pos P.two_lt_pathLossExp).le
      have hρ := (unbiasedActiveRatio_nonneg_and_lt_one P hx_pos hx_lt.le).1
      have hc0 : 0 ≤ c 0 := (hc_pos 0).le
      positivity
    linarith [mul_nonpos_of_nonneg_of_nonpos hcoeff_nn
      (successKernelDeriv_neg hφ).le]
  refine ⟨P, 0.02, c, hU, hx_pos, hx_lt, hc_feas, hx_sum, ?_, ?_⟩
  · rw [successKernel_add_mul_deriv hφ.ne']; linarith
  · linarith

end

end Papers.arxiv_1908_00786
