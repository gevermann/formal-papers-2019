module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ren, Cunhua Pan, Yansha Deng, Maged
   Elkashlan, Arumugam Nallanathan, "Joint Pilot and Payload Power Allocation for
   Massive-MIMO-enabled URLLC IIoT Networks", arXiv:1912.12438 (v1),
   https://arxiv.org/abs/1912.12438. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_12438.Defs
public import Papers.arxiv_1912_12438.RateCalculus

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Problem (24)–(26) Formulation, Threshold Transformation, and Equivalence

Formalization of Section 2.4 (`Massive_MIMO_URLLC.tex:299-339`, eqs. `(24)`–`(26)`) for
*Joint Pilot and Payload Power Allocation for Massive-MIMO-enabled URLLC IIoT Networks*
(`arXiv:1912.12438v1`):

1. **Power and rate upper bounds**: `pilotPower_le_of_energyBudgetFeasible`,
   `payloadPower_le_of_energyBudgetFeasible`, and energy-budget upper bounds on MRC/ZF SINRs,
   `weightedSumRate`, and `weightedSumAuxObj`.
2. **Problem `(24)` and threshold transformation `(25)`**: `Problem17Feasible`, `IsProblem17Opt`,
   strict positivity of feasible SINRs and MRC/ZF powers, and
   `problem17Feasible_iff_reqSinrThreshold`.
3. **Problem `(26)` and equivalence**: `Problem20Feasible`, `IsProblem20Opt`, saturation
   `eq_effSinr_of_isProblem20Opt` by contradiction (`Function.update`), equivalence of `(24)`-
   and `(26)`-optima, equality of `sSup` optimal values, and boundedness above.
4. **Non-vacuity witness**: concrete `(K = 2, M = 20, L = 100)` parameters inhabiting both
   `Problem17Feasible` and `Problem20Feasible` for MRC and ZF.

## Main declarations

- `Papers.arxiv_1912_12438.Problem17Feasible`, `Papers.arxiv_1912_12438.IsProblem17Opt`,
  `Papers.arxiv_1912_12438.Problem20Feasible`, `Papers.arxiv_1912_12438.IsProblem20Opt`.
- `Papers.arxiv_1912_12438.problem17Feasible_iff_reqSinrThreshold`,
  `Papers.arxiv_1912_12438.problem17Feasible_mrc_pos`,
  `Papers.arxiv_1912_12438.problem17Feasible_zf_pos`.
- `Papers.arxiv_1912_12438.eq_effSinr_of_isProblem20Opt`,
  `Papers.arxiv_1912_12438.isProblem20Opt_of_isProblem17Opt`,
  `Papers.arxiv_1912_12438.isProblem17Opt_of_isProblem20Opt`,
  `Papers.arxiv_1912_12438.problem20Opt_iff_problem17Opt`,
  `Papers.arxiv_1912_12438.sSup_problem20ValueSet_eq_sSup_problem17ValueSet`.
- `Papers.arxiv_1912_12438.weightedSumAuxObj_le_of_energyBudgetFeasible_mrc`,
  `Papers.arxiv_1912_12438.weightedSumAuxObj_le_of_energyBudgetFeasible_zf`,
  `Papers.arxiv_1912_12438.witness_problem17_problem20_feasible_fin_two`.

## Source correspondence

Compiled `Massive_MIMO_URLLC.tex` (`arXiv:1912.12438v1`):
- Section 2.4 (`:299-339`): Problem `(24)`, threshold transformation `(25)`, Problem `(26)`, and
  contradiction equivalence proof (`:338`).
- Section 3.2.2 (`:539`): upper bound on objective value from per-device energy constraints.

## Formalization notes

In `Massive_MIMO_URLLC.tex:330-336` (`Problem (26)`), the display cites eq. `(25)`
($\hat{\gamma}_k \ge \theta_k$) alongside $\hat{\gamma}_k \ge \chi_k$ (`eq. (26b)`) without
printing a lower bound on $\chi_k$ explicitly. `Problem20Feasible` includes
`reqSinrThreshold K L (ε k) (Rreq k) ≤ χ k` (consistent with the GP formulations `(36c)` and
`:641`), keeping $\chi_k > 0$ in the increasing dispersion regime and preserving equivalence with
Problem `(24)`.
-/

public section

noncomputable section

namespace Papers.arxiv_1912_12438

open Finset Real Set
open scoped BigOperators

/-! ### 1. Energy-Budget Power, SINR, and Objective Upper Bounds -/

/-- Under `EnergyBudgetFeasible`, pilot power satisfies `pP k ≤ E k / K` when `0 < K < L`. -/
theorem pilotPower_le_of_energyBudgetFeasible {K L : ℕ} (hK : 0 < K) (hKL : K < L)
    {E pP pD : Fin K → ℝ} (hE : EnergyBudgetFeasible K L E pP pD) (k : Fin K) :
    pP k ≤ E k / (K : ℝ) := by
  obtain ⟨_, hpD, hbud⟩ := (energyBudgetFeasible_iff K L E pP pD).mp hE
  have hLK : (0 : ℝ) < (L : ℝ) - (K : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hKL)
  have hterm : 0 ≤ ((L : ℝ) - (K : ℝ)) * pD k := mul_nonneg hLK.le (hpD k)
  exact (le_div_iff₀ (Nat.cast_pos.mpr hK)).mpr (by linarith [hbud k])

/-- Under `EnergyBudgetFeasible`, payload power satisfies `pD k ≤ E k / (L - K)` when `K < L`. -/
theorem payloadPower_le_of_energyBudgetFeasible {K L : ℕ} (hKL : K < L)
    {E pP pD : Fin K → ℝ} (hE : EnergyBudgetFeasible K L E pP pD) (k : Fin K) :
    pD k ≤ E k / ((L : ℝ) - (K : ℝ)) := by
  obtain ⟨hpP, _, hbud⟩ := (energyBudgetFeasible_iff K L E pP pD).mp hE
  have hLK : (0 : ℝ) < (L : ℝ) - (K : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hKL)
  have hterm : 0 ≤ (K : ℝ) * pP k := mul_nonneg (Nat.cast_nonneg K) (hpP k)
  exact (le_div_iff₀ hLK).mpr (by linarith [hbud k])

/-- Strict positivity of `pP k` and `pD k` from `0 ≤ pP k`, `0 ≤ pD k`, and `0 < mrcEffSinr`. -/
theorem powers_pos_of_mrcEffSinr_pos {K M : ℕ} {α pP pD : Fin K → ℝ} {k : Fin K}
    (hpP : 0 ≤ pP k) (hpD : 0 ≤ pD k) (hpos : 0 < mrcEffSinr K M α pP pD k) :
    0 < pP k ∧ 0 < pD k := by
  refine ⟨lt_of_le_of_ne hpP fun h0 ↦ ?_, lt_of_le_of_ne hpD fun h0 ↦ ?_⟩
  · have hz : mrcEffSinr K M α pP pD k = 0 := by rw [mrcEffSinr_def, pilotEstVar_def, ← h0]; ring
    linarith
  · have hz : mrcEffSinr K M α pP pD k = 0 := by rw [mrcEffSinr_def, ← h0]; ring
    linarith

/-- Strict positivity of `pP k` and `pD k` from `0 ≤ pP k`, `0 ≤ pD k`, and `0 < zfEffSinr`. -/
theorem powers_pos_of_zfEffSinr_pos {K M : ℕ} {α pP pD : Fin K → ℝ} {k : Fin K}
    (hpP : 0 ≤ pP k) (hpD : 0 ≤ pD k) (hpos : 0 < zfEffSinr K M α pP pD k) :
    0 < pP k ∧ 0 < pD k := by
  refine ⟨lt_of_le_of_ne hpP fun h0 ↦ ?_, lt_of_le_of_ne hpD fun h0 ↦ ?_⟩
  · have hz : zfEffSinr K M α pP pD k = 0 := by rw [zfEffSinr_def, pilotEstVar_def, ← h0]; ring
    linarith
  · have hz : zfEffSinr K M α pP pD k = 0 := by rw [zfEffSinr_def, ← h0]; ring
    linarith

/-- Energy-budget upper bound on `mrcEffSinr K M α pP pD k`. -/
theorem mrcEffSinr_le_of_energyBudgetFeasible {K L M : ℕ} (hKL : K < L) (hM : 1 ≤ M)
    {α E pP pD : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hE : EnergyBudgetFeasible K L E pP pD)
    (k : Fin K) :
    mrcEffSinr K M α pP pD k ≤ ((M : ℝ) - 1) * α k * (E k / ((L : ℝ) - (K : ℝ))) := by
  obtain ⟨hpP, hpD, _⟩ := (energyBudgetFeasible_iff K L E pP pD).mp hE
  have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hM)
  have hsig_nn := pilotEstVar_nonneg (hα k).le K (hpP k)
  have hpD_le := payloadPower_le_of_energyBudgetFeasible hKL hE k
  rw [mrcEffSinr_def]
  refine (div_le_self (mul_nonneg (mul_nonneg (hpD k) hM1) hsig_nn)
    (mrcEffSinr_denom_ge_one hα hpP hpD k)).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hpD_le hM1)
    (pilotEstVar_lt_alpha (hα k) K (hpP k)).le hsig_nn
    (mul_nonneg ((hpD k).trans hpD_le) hM1)).trans_eq (by ring)

/-- Energy-budget upper bound on `zfEffSinr K M α pP pD k`. -/
theorem zfEffSinr_le_of_energyBudgetFeasible {K L M : ℕ} (hKL : K < L) (hKM : K ≤ M)
    {α E pP pD : Fin K → ℝ} (hα : ∀ i, 0 < α i) (hE : EnergyBudgetFeasible K L E pP pD)
    (k : Fin K) :
    zfEffSinr K M α pP pD k ≤ ((M : ℝ) - (K : ℝ)) * α k * (E k / ((L : ℝ) - (K : ℝ))) := by
  obtain ⟨hpP, hpD, _⟩ := (energyBudgetFeasible_iff K L E pP pD).mp hE
  have hMK : (0 : ℝ) ≤ (M : ℝ) - (K : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hKM)
  have hsig_nn := pilotEstVar_nonneg (hα k).le K (hpP k)
  rw [zfEffSinr_def]
  exact (div_le_self (mul_nonneg (mul_nonneg hMK hsig_nn) (hpD k))
    (zfEffSinr_denom_ge_one hα hpP hpD)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (pilotEstVar_lt_alpha (hα k) K (hpP k)).le hMK)
      (payloadPower_le_of_energyBudgetFeasible hKL hE k) (hpD k) (mul_nonneg hMK (hα k).le))

/-- Continuous boundary value `effRateAlt K L ε 0 = 0` (avoiding `0⁻¹` totalization). -/
@[simp] theorem effRateAlt_zero (K L : ℕ) (ε : ℝ) : effRateAlt K L ε 0 = 0 := by
  rw [effRateAlt_def, sqrtDispersion_def, channelDispersion_def]
  norm_num

/-- Strict positivity `0 < γ` whenever `0 < Rreq`, `0 ≤ γ`, and `Rreq ≤ effRateAlt K L ε γ`. -/
theorem pos_of_effRateAlt_ge {K L : ℕ} {ε Rreq γ : ℝ} (hR : 0 < Rreq) (hγ0 : 0 ≤ γ)
    (hge : Rreq ≤ effRateAlt K L ε γ) : 0 < γ :=
  lt_of_le_of_ne hγ0 fun h0 ↦ by
    rw [← h0, effRateAlt_zero] at hge
    linarith

private theorem effRateAlt_le_of_le {K L : ℕ} (hKL : K < L) {ε χ U : ℝ} (hε0 : 0 < ε)
    (hεHalf : ε < 1 / 2) (hχ0 : 0 ≤ χ) (hχU : χ ≤ U) :
    effRateAlt K L ε χ ≤ (1 - pilotFraction K L) / Real.log 2 * Real.log (1 + U) := by
  have hc := div_pos (one_sub_pilotFraction_pos hKL) (Real.log_pos one_lt_two)
  have ha := (penaltyCoeff_pos hKL hε0 hεHalf).le
  rw [effRateAlt_def]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (mul_nonneg ha (sqrtDispersion_nonneg χ))).trans
    (Real.log_le_log (by linarith) (by linarith))) hc.le

private theorem effRateFromSinr_le_of_le {K L : ℕ} (hKL : K < L) {ε γ U : ℝ} (hε0 : 0 < ε)
    (hεHalf : ε < 1 / 2) (hγ0 : 0 < γ) (hγU : γ ≤ U) :
    effRateFromSinr K L ε γ ≤ (1 - pilotFraction K L) / Real.log 2 * Real.log (1 + U) := by
  rw [effRateFromSinr_eq_effRateAlt K L ε hγ0]
  exact effRateAlt_le_of_le hKL hε0 hεHalf hγ0.le hγU

/-- Express `weightedSumAuxObj` as `∑ k, w k * effRateAlt K L (ε k) (χ k)`. -/
theorem weightedSumAuxObj_eq_sum_effRateAlt (K L : ℕ) (w ε χ : Fin K → ℝ) :
    weightedSumAuxObj K L w ε χ = ∑ k : Fin K, w k * effRateAlt K L (ε k) (χ k) := by
  rw [weightedSumAuxObj_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [scaledWeight_def, effRateAlt_def]; ring

/-- Upper bound on `weightedSumAuxObj` when `0 ≤ χ k ≤ U k` componentwise. -/
theorem weightedSumAuxObj_le_of_le {K L : ℕ} (hKL : K < L) {w ε χ U : Fin K → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hχ0 : ∀ k, 0 ≤ χ k) (hχU : ∀ k, χ k ≤ U k) :
    weightedSumAuxObj K L w ε χ ≤ ∑ k : Fin K, scaledWeight K L (w k) * Real.log (1 + U k) := by
  rw [weightedSumAuxObj_eq_sum_effRateAlt]
  exact Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_left
    (effRateAlt_le_of_le hKL (hε0 k) (hεHalf k) (hχ0 k) (hχU k)) (hw k)).trans_eq
    (by rw [scaledWeight_def]; ring)

/-- Upper bound on `weightedSumRate` when `0 < γ k ≤ U k` componentwise. -/
theorem weightedSumRate_le_of_le {K L : ℕ} (hKL : K < L) {w ε γ U : Fin K → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hγ0 : ∀ k, 0 < γ k) (hγU : ∀ k, γ k ≤ U k) :
    weightedSumRate K L w ε γ ≤ ∑ k : Fin K, scaledWeight K L (w k) * Real.log (1 + U k) := by
  rw [weightedSumRate_def]
  exact Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_left
    (effRateFromSinr_le_of_le hKL (hε0 k) (hεHalf k) (hγ0 k) (hγU k)) (hw k)).trans_eq
    (by rw [scaledWeight_def]; ring)

/-- Generic energy-budget upper bound on `weightedSumAuxObj` given a uniform SINR bound `U`. -/
theorem weightedSumAuxObj_le_of_energyBudgetFeasible {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {w ε E χ pP pD U : Fin K → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hE : EnergyBudgetFeasible K L E pP pD) (hχ0 : ∀ k, 0 ≤ χ k)
    (hχSinr : ∀ k, χ k ≤ effSinr pP pD k)
    (hU : ∀ pP' pD', EnergyBudgetFeasible K L E pP' pD' → ∀ k, effSinr pP' pD' k ≤ U k) :
    weightedSumAuxObj K L w ε χ ≤ ∑ k : Fin K, scaledWeight K L (w k) * Real.log (1 + U k) :=
  weightedSumAuxObj_le_of_le hKL hw hε0 hεHalf hχ0 fun k ↦ (hχSinr k).trans (hU pP pD hE k)

/-- Energy-budget upper bound on `weightedSumAuxObj` for MRC (`1 ≤ M`). -/
theorem weightedSumAuxObj_le_of_energyBudgetFeasible_mrc {K L M : ℕ} (hKL : K < L) (hM : 1 ≤ M)
    {α w ε E χ pP pD : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hw : ∀ k, 0 ≤ w k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hE : EnergyBudgetFeasible K L E pP pD)
    (hχ0 : ∀ k, 0 ≤ χ k) (hχSinr : ∀ k, χ k ≤ mrcEffSinr K M α pP pD k) :
    weightedSumAuxObj K L w ε χ ≤
      ∑ k : Fin K, scaledWeight K L (w k) *
        Real.log (1 + ((M : ℝ) - 1) * α k * (E k / ((L : ℝ) - (K : ℝ)))) :=
  weightedSumAuxObj_le_of_energyBudgetFeasible hKL hw hε0 hεHalf hE hχ0 hχSinr
    fun _ _ hE' k ↦ mrcEffSinr_le_of_energyBudgetFeasible hKL hM hα hE' k

/-- Energy-budget upper bound on `weightedSumAuxObj` for ZF (`K ≤ M`). -/
theorem weightedSumAuxObj_le_of_energyBudgetFeasible_zf {K L M : ℕ} (hKL : K < L) (hKM : K ≤ M)
    {α w ε E χ pP pD : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hw : ∀ k, 0 ≤ w k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hE : EnergyBudgetFeasible K L E pP pD)
    (hχ0 : ∀ k, 0 ≤ χ k) (hχSinr : ∀ k, χ k ≤ zfEffSinr K M α pP pD k) :
    weightedSumAuxObj K L w ε χ ≤
      ∑ k : Fin K, scaledWeight K L (w k) *
        Real.log (1 + ((M : ℝ) - (K : ℝ)) * α k * (E k / ((L : ℝ) - (K : ℝ)))) :=
  weightedSumAuxObj_le_of_energyBudgetFeasible hKL hw hε0 hεHalf hE hχ0 hχSinr
    fun _ _ hE' k ↦ zfEffSinr_le_of_energyBudgetFeasible hKL hKM hα hE' k

/-- Energy-budget upper bound on `weightedSumRate` for MRC (`1 ≤ M`) at strictly positive
effective SINRs. -/
theorem weightedSumRate_le_of_energyBudgetFeasible_mrc {K L M : ℕ} (hKL : K < L) (hM : 1 ≤ M)
    {α w ε E pP pD : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hw : ∀ k, 0 ≤ w k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hE : EnergyBudgetFeasible K L E pP pD)
    (hpos : ∀ k, 0 < mrcEffSinr K M α pP pD k) :
    weightedSumRate K L w ε (mrcEffSinr K M α pP pD) ≤
      ∑ k : Fin K, scaledWeight K L (w k) *
        Real.log (1 + ((M : ℝ) - 1) * α k * (E k / ((L : ℝ) - (K : ℝ)))) :=
  weightedSumRate_le_of_le hKL hw hε0 hεHalf hpos
    (fun k ↦ mrcEffSinr_le_of_energyBudgetFeasible hKL hM hα hE k)

/-- Energy-budget upper bound on `weightedSumRate` for ZF (`K ≤ M`) at strictly positive
effective SINRs. -/
theorem weightedSumRate_le_of_energyBudgetFeasible_zf {K L M : ℕ} (hKL : K < L) (hKM : K ≤ M)
    {α w ε E pP pD : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hw : ∀ k, 0 ≤ w k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hE : EnergyBudgetFeasible K L E pP pD)
    (hpos : ∀ k, 0 < zfEffSinr K M α pP pD k) :
    weightedSumRate K L w ε (zfEffSinr K M α pP pD) ≤
      ∑ k : Fin K, scaledWeight K L (w k) *
        Real.log (1 + ((M : ℝ) - (K : ℝ)) * α k * (E k / ((L : ℝ) - (K : ℝ)))) :=
  weightedSumRate_le_of_le hKL hw hε0 hεHalf hpos
    (fun k ↦ zfEffSinr_le_of_energyBudgetFeasible hKL hKM hα hE k)

/-! ### 2. Problem `(24)` and Threshold Transformation `(25)` -/

/-- Feasibility predicate for Problem `(24)` (eqs. `(24b)`–`(24c)`),
explicitly requiring strictly positive effective SINRs `0 < effSinr pP pD k`
(`Massive_MIMO_URLLC.tex:317` fn. 1) so `effRateFromSinr` is never evaluated at `0`. -/
def Problem17Feasible (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (ε Rreq E pP pD : Fin K → ℝ) : Prop :=
  EnergyBudgetFeasible K L E pP pD ∧ (∀ k, 0 < effSinr pP pD k) ∧
    ∀ k, Rreq k ≤ effRateFromSinr K L (ε k) (effSinr pP pD k)

/-- Definitional unfolding of `Problem17Feasible`. -/
theorem problem17Feasible_def (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (ε Rreq E pP pD : Fin K → ℝ) :
    Problem17Feasible K L effSinr ε Rreq E pP pD =
      (EnergyBudgetFeasible K L E pP pD ∧ (∀ k, 0 < effSinr pP pD k) ∧
        ∀ k, Rreq k ≤ effRateFromSinr K L (ε k) (effSinr pP pD k)) := by rfl

/-- Equational characterization of `Problem17Feasible`. -/
@[simp] theorem problem17Feasible_iff (K L : ℕ)
    (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ) (ε Rreq E pP pD : Fin K → ℝ) :
    Problem17Feasible K L effSinr ε Rreq E pP pD ↔
      EnergyBudgetFeasible K L E pP pD ∧ (∀ k, 0 < effSinr pP pD k) ∧
        ∀ k, Rreq k ≤ effRateFromSinr K L (ε k) (effSinr pP pD k) := by rfl

/-- Construct `Problem17Feasible` from `effRateAlt` lower bounds when `∀ k, 0 < Rreq k` and
`∀ k, 0 ≤ effSinr pP pD k`, deriving `0 < effSinr pP pD k` via `effRateAlt 0 = 0`. -/
theorem problem17Feasible_of_effRateAlt_ge {K L : ℕ}
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {ε Rreq E pP pD : Fin K → ℝ}
    (hR : ∀ k, 0 < Rreq k) (hE : EnergyBudgetFeasible K L E pP pD)
    (hnonneg : ∀ k, 0 ≤ effSinr pP pD k)
    (hle : ∀ k, Rreq k ≤ effRateAlt K L (ε k) (effSinr pP pD k)) :
    Problem17Feasible K L effSinr ε Rreq E pP pD := by
  have hpos : ∀ k, 0 < effSinr pP pD k :=
    fun k ↦ pos_of_effRateAlt_ge (hR k) (hnonneg k) (hle k)
  exact ⟨hE, hpos, fun k ↦ by rw [effRateFromSinr_eq_effRateAlt K L (ε k) (hpos k)]; exact hle k⟩

/-- Global optimality predicate for Problem `(24)` (`eq. (24)`). -/
def IsProblem17Opt (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (w ε Rreq E pP pD : Fin K → ℝ) : Prop :=
  Problem17Feasible K L effSinr ε Rreq E pP pD ∧
    ∀ pP' pD', Problem17Feasible K L effSinr ε Rreq E pP' pD' →
      weightedSumRate K L w ε (effSinr pP' pD') ≤ weightedSumRate K L w ε (effSinr pP pD)

/-- Definitional unfolding of `IsProblem17Opt`. -/
theorem isProblem17Opt_def (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (w ε Rreq E pP pD : Fin K → ℝ) :
    IsProblem17Opt K L effSinr w ε Rreq E pP pD =
      (Problem17Feasible K L effSinr ε Rreq E pP pD ∧
        ∀ pP' pD', Problem17Feasible K L effSinr ε Rreq E pP' pD' →
          weightedSumRate K L w ε (effSinr pP' pD') ≤
            weightedSumRate K L w ε (effSinr pP pD)) := by rfl

/-- Equational characterization of `IsProblem17Opt`. -/
@[simp] theorem isProblem17Opt_iff (K L : ℕ)
    (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ) (w ε Rreq E pP pD : Fin K → ℝ) :
    IsProblem17Opt K L effSinr w ε Rreq E pP pD ↔
      Problem17Feasible K L effSinr ε Rreq E pP pD ∧
        ∀ pP' pD', Problem17Feasible K L effSinr ε Rreq E pP' pD' →
          weightedSumRate K L w ε (effSinr pP' pD') ≤
            weightedSumRate K L w ε (effSinr pP pD) := by rfl

/-- Strict positivity of effective SINRs at any `Problem17Feasible` allocation. -/
theorem problem17Feasible_effSinr_pos {K L : ℕ}
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {ε Rreq E pP pD : Fin K → ℝ}
    (hfeas : Problem17Feasible K L effSinr ε Rreq E pP pD) :
    ∀ k, 0 < effSinr pP pD k := hfeas.2.1

/-- Strict positivity of pilot and payload powers at any MRC `Problem17Feasible` allocation. -/
theorem problem17Feasible_mrc_pos {K L M : ℕ}
    {α ε Rreq E pP pD : Fin K → ℝ}
    (hfeas : Problem17Feasible K L (mrcEffSinr K M α) ε Rreq E pP pD) :
    (∀ k, 0 < pP k) ∧ (∀ k, 0 < pD k) := by
  obtain ⟨hpP, hpD, _⟩ := (energyBudgetFeasible_iff K L E pP pD).mp hfeas.1
  have hpos := problem17Feasible_effSinr_pos hfeas
  exact ⟨fun k ↦ (powers_pos_of_mrcEffSinr_pos (hpP k) (hpD k) (hpos k)).1,
    fun k ↦ (powers_pos_of_mrcEffSinr_pos (hpP k) (hpD k) (hpos k)).2⟩

/-- Strict positivity of pilot and payload powers at any ZF `Problem17Feasible` allocation. -/
theorem problem17Feasible_zf_pos {K L M : ℕ}
    {α ε Rreq E pP pD : Fin K → ℝ}
    (hfeas : Problem17Feasible K L (zfEffSinr K M α) ε Rreq E pP pD) :
    (∀ k, 0 < pP k) ∧ (∀ k, 0 < pD k) := by
  obtain ⟨hpP, hpD, _⟩ := (energyBudgetFeasible_iff K L E pP pD).mp hfeas.1
  have hpos := problem17Feasible_effSinr_pos hfeas
  exact ⟨fun k ↦ (powers_pos_of_zfEffSinr_pos (hpP k) (hpD k) (hpos k)).1,
    fun k ↦ (powers_pos_of_zfEffSinr_pos (hpP k) (hpD k) (hpos k)).2⟩

/-- Threshold transformation `(25)`: `Problem17Feasible` holds iff `EnergyBudgetFeasible` and
`reqSinrThreshold K L (ε k) (Rreq k) ≤ effSinr pP pD k` for all `k` (`0 < Rreq k`, `:317` fn. 1).
-/
theorem problem17Feasible_iff_reqSinrThreshold {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {ε Rreq E pP pD : Fin K → ℝ}
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    Problem17Feasible K L effSinr ε Rreq E pP pD ↔
      EnergyBudgetFeasible K L E pP pD ∧
        ∀ k, reqSinrThreshold K L (ε k) (Rreq k) ≤ effSinr pP pD k := by
  refine ⟨fun hfeas ↦ ⟨hfeas.1, fun k ↦ ?_⟩, fun ⟨hE, hth⟩ ↦ ?_⟩
  · exact (effRateFromSinr_ge_iff hKL (hε0 k) (hεHalf k) (hR k).le
      (hfeas.2.1 k)).mp (hfeas.2.2 k)
  · have hpos : ∀ k, 0 < effSinr pP pD k := fun k ↦
      lt_of_lt_of_le (reqSinrThreshold_pos hKL (hε0 k) (hεHalf k) (hR k).le) (hth k)
    exact ⟨hE, hpos, fun k ↦
      (effRateFromSinr_ge_iff hKL (hε0 k) (hεHalf k) (hR k).le (hpos k)).mpr (hth k)⟩

/-- Lower bound `(rateThresholdInv (penaltyCoeff K L ε))⁻¹ ≤ reqSinrThreshold K L ε Rreq`. -/
theorem reqSinrThreshold_ge_inv_rateThresholdInv {K L : ℕ} (hKL : K < L) {ε Rreq : ℝ}
    (hε0 : 0 < ε) (hεHalf : ε < 1 / 2) (hR : 0 ≤ Rreq) :
    (rateThresholdInv (penaltyCoeff K L ε))⁻¹ ≤ reqSinrThreshold K L ε Rreq := by
  have ha := penaltyCoeff_pos hKL hε0 hεHalf
  have h1b := one_sub_pilotFraction_pos hKL; have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmem := rateCoreInv_mem_rateCoreOmega ha
    (show 0 ≤ Rreq * Real.log 2 / (1 - pilotFraction K L) by positivity)
  rw [mem_rateCoreOmega_iff] at hmem; rw [reqSinrThreshold_def]
  exact inv_anti₀ hmem.1 hmem.2

/-- Lower bound `(√17 - 3) / 4 ≤ reqSinrThreshold K L ε Rreq` when
`(√17 - 3) / 4 ≤ (rateThresholdInv (penaltyCoeff K L ε))⁻¹`. -/
theorem lemma3_const_le_reqSinrThreshold {K L : ℕ} (hKL : K < L) {ε Rreq : ℝ}
    (hε0 : 0 < ε) (hεHalf : ε < 1 / 2) (hR : 0 ≤ Rreq)
    (h : (Real.sqrt 17 - 3) / 4 ≤ (rateThresholdInv (penaltyCoeff K L ε))⁻¹) :
    (Real.sqrt 17 - 3) / 4 ≤ reqSinrThreshold K L ε Rreq :=
  h.trans (reqSinrThreshold_ge_inv_rateThresholdInv hKL hε0 hεHalf hR)

/-! ### 3. Problem `(26)` and Equivalence with Problem `(24)` -/

/-- Feasibility predicate for Problem `(26)` (eqs. `(26b)` and `(25)`). -/
def Problem20Feasible (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (ε Rreq E χ pP pD : Fin K → ℝ) : Prop :=
  EnergyBudgetFeasible K L E pP pD ∧ (∀ k, χ k ≤ effSinr pP pD k) ∧
    (∀ k, reqSinrThreshold K L (ε k) (Rreq k) ≤ χ k)

/-- Definitional unfolding of `Problem20Feasible`. -/
theorem problem20Feasible_def (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (ε Rreq E χ pP pD : Fin K → ℝ) :
    Problem20Feasible K L effSinr ε Rreq E χ pP pD =
      (EnergyBudgetFeasible K L E pP pD ∧ (∀ k, χ k ≤ effSinr pP pD k) ∧
        (∀ k, reqSinrThreshold K L (ε k) (Rreq k) ≤ χ k)) := by rfl

/-- Equational characterization of `Problem20Feasible`. -/
@[simp] theorem problem20Feasible_iff (K L : ℕ)
    (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ) (ε Rreq E χ pP pD : Fin K → ℝ) :
    Problem20Feasible K L effSinr ε Rreq E χ pP pD ↔
      EnergyBudgetFeasible K L E pP pD ∧ (∀ k, χ k ≤ effSinr pP pD k) ∧
        (∀ k, reqSinrThreshold K L (ε k) (Rreq k) ≤ χ k) := by rfl

/-- Global optimality predicate for Problem `(26)` (`eq. (26)`). -/
def IsProblem20Opt (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (w ε Rreq E χ pP pD : Fin K → ℝ) : Prop :=
  Problem20Feasible K L effSinr ε Rreq E χ pP pD ∧
    ∀ χ' pP' pD', Problem20Feasible K L effSinr ε Rreq E χ' pP' pD' →
      weightedSumAuxObj K L w ε χ' ≤ weightedSumAuxObj K L w ε χ

/-- Definitional unfolding of `IsProblem20Opt`. -/
theorem isProblem20Opt_def (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (w ε Rreq E χ pP pD : Fin K → ℝ) :
    IsProblem20Opt K L effSinr w ε Rreq E χ pP pD =
      (Problem20Feasible K L effSinr ε Rreq E χ pP pD ∧
        ∀ χ' pP' pD', Problem20Feasible K L effSinr ε Rreq E χ' pP' pD' →
          weightedSumAuxObj K L w ε χ' ≤ weightedSumAuxObj K L w ε χ) := by rfl

/-- Equational characterization of `IsProblem20Opt`. -/
@[simp] theorem isProblem20Opt_iff (K L : ℕ)
    (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ) (w ε Rreq E χ pP pD : Fin K → ℝ) :
    IsProblem20Opt K L effSinr w ε Rreq E χ pP pD ↔
      Problem20Feasible K L effSinr ε Rreq E χ pP pD ∧
        ∀ χ' pP' pD', Problem20Feasible K L effSinr ε Rreq E χ' pP' pD' →
          weightedSumAuxObj K L w ε χ' ≤ weightedSumAuxObj K L w ε χ := by rfl

/-- Strict positivity of `χ k` at any `Problem20Feasible` point. -/
theorem problem20Feasible_chi_pos {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {ε Rreq E χ pP pD : Fin K → ℝ}
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (hfeas : Problem20Feasible K L effSinr ε Rreq E χ pP pD) : ∀ k, 0 < χ k := fun k ↦
  lt_of_lt_of_le (reqSinrThreshold_pos hKL (hε0 k) (hεHalf k) (hR k).le) (hfeas.2.2 k)

/-- Strict positivity of `effSinr pP pD k` at any `Problem20Feasible` point. -/
theorem problem20Feasible_effSinr_pos {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {ε Rreq E χ pP pD : Fin K → ℝ}
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (hfeas : Problem20Feasible K L effSinr ε Rreq E χ pP pD) : ∀ k, 0 < effSinr pP pD k :=
  fun k ↦ lt_of_lt_of_le (problem20Feasible_chi_pos hKL hε0 hεHalf hR hfeas k) (hfeas.2.1 k)

/-- Strict positivity `(0 < χ k) ∧ (0 < pP k) ∧ (0 < pD k)` at any MRC `Problem20Feasible` point.
-/
theorem problem20Feasible_mrc_pos {K L M : ℕ} (hKL : K < L)
    {α ε Rreq E χ pP pD : Fin K → ℝ} (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hR : ∀ k, 0 < Rreq k) (hfeas : Problem20Feasible K L (mrcEffSinr K M α) ε Rreq E χ pP pD) :
    (∀ k, 0 < χ k) ∧ (∀ k, 0 < pP k) ∧ (∀ k, 0 < pD k) := by
  obtain ⟨hpP, hpD, _⟩ := (energyBudgetFeasible_iff K L E pP pD).mp hfeas.1
  have hsinr := problem20Feasible_effSinr_pos hKL hε0 hεHalf hR hfeas
  exact ⟨problem20Feasible_chi_pos hKL hε0 hεHalf hR hfeas,
    fun k ↦ (powers_pos_of_mrcEffSinr_pos (hpP k) (hpD k) (hsinr k)).1,
    fun k ↦ (powers_pos_of_mrcEffSinr_pos (hpP k) (hpD k) (hsinr k)).2⟩

/-- Strict positivity `(0 < χ k) ∧ (0 < pP k) ∧ (0 < pD k)` at any ZF `Problem20Feasible` point.
-/
theorem problem20Feasible_zf_pos {K L M : ℕ} (hKL : K < L)
    {α ε Rreq E χ pP pD : Fin K → ℝ} (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hR : ∀ k, 0 < Rreq k) (hfeas : Problem20Feasible K L (zfEffSinr K M α) ε Rreq E χ pP pD) :
    (∀ k, 0 < χ k) ∧ (∀ k, 0 < pP k) ∧ (∀ k, 0 < pD k) := by
  obtain ⟨hpP, hpD, _⟩ := (energyBudgetFeasible_iff K L E pP pD).mp hfeas.1
  have hsinr := problem20Feasible_effSinr_pos hKL hε0 hεHalf hR hfeas
  exact ⟨problem20Feasible_chi_pos hKL hε0 hεHalf hR hfeas,
    fun k ↦ (powers_pos_of_zfEffSinr_pos (hpP k) (hpD k) (hsinr k)).1,
    fun k ↦ (powers_pos_of_zfEffSinr_pos (hpP k) (hpD k) (hsinr k)).2⟩

/-- Any `Problem20Feasible` point induces a `Problem17Feasible` power allocation. -/
theorem problem17Feasible_of_problem20Feasible {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {ε Rreq E χ pP pD : Fin K → ℝ}
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (hfeas : Problem20Feasible K L effSinr ε Rreq E χ pP pD) :
    Problem17Feasible K L effSinr ε Rreq E pP pD :=
  ⟨hfeas.1, problem20Feasible_effSinr_pos hKL hε0 hεHalf hR hfeas, fun k ↦
    (effRateFromSinr_ge_iff hKL (hε0 k) (hεHalf k) (hR k).le
      (problem20Feasible_effSinr_pos hKL hε0 hεHalf hR hfeas k)).mpr
      ((hfeas.2.2 k).trans (hfeas.2.1 k))⟩

/-- Any `Problem17Feasible` allocation lifts to `Problem20Feasible` with `χ = effSinr pP pD`. -/
theorem problem20Feasible_self_of_problem17Feasible {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {ε Rreq E pP pD : Fin K → ℝ}
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k)
    (hfeas : Problem17Feasible K L effSinr ε Rreq E pP pD) :
    Problem20Feasible K L effSinr ε Rreq E (effSinr pP pD) pP pD := by
  have h17 := (problem17Feasible_iff_reqSinrThreshold hKL hε0 hεHalf hR).mp hfeas
  exact ⟨h17.1, fun _ ↦ le_rfl, h17.2⟩

/-- For any `Problem20Feasible` point, `weightedSumAuxObj K L w ε χ ≤ weightedSumRate ...`. -/
theorem weightedSumAuxObj_le_weightedSumRate_of_problem20Feasible {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {w ε Rreq E χ pP pD : Fin K → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hR : ∀ k, 0 < Rreq k) (hfeas : Problem20Feasible K L effSinr ε Rreq E χ pP pD) :
    weightedSumAuxObj K L w ε χ ≤ weightedSumRate K L w ε (effSinr pP pD) := by
  rw [weightedSumRate_eq_weightedSumAuxObj K L w ε (effSinr pP pD)
    (problem20Feasible_effSinr_pos hKL hε0 hεHalf hR hfeas),
    weightedSumAuxObj_eq_sum_effRateAlt, weightedSumAuxObj_eq_sum_effRateAlt]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hχMem : χ k ∈ Set.Ici (rateThresholdInv (penaltyCoeff K L (ε k)))⁻¹ :=
    (reqSinrThreshold_ge_inv_rateThresholdInv hKL (hε0 k) (hεHalf k) (hR k).le).trans
      (hfeas.2.2 k)
  exact mul_le_mul_of_nonneg_left
    ((strictMonoOn_effRateAlt hKL (hε0 k) (hεHalf k)).monotoneOn hχMem
      (hχMem.trans (hfeas.2.1 k)) (hfeas.2.1 k)) (hw k)

/-- Contradiction proof (`Massive_MIMO_URLLC.tex:338`): at any `IsProblem20Opt` with positive
weights `w_k > 0`, every auxiliary variable saturates at `χ k = effSinr pP pD k`. -/
theorem eq_effSinr_of_isProblem20Opt {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {w ε Rreq E χ pP pD : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hR : ∀ k, 0 < Rreq k) (hopt : IsProblem20Opt K L effSinr w ε Rreq E χ pP pD) :
    ∀ k, χ k = effSinr pP pD k := by
  intro k; by_contra hne
  have hlt : χ k < effSinr pP pD k := lt_of_le_of_ne (hopt.1.2.1 k) hne
  let χ' : Fin K → ℝ := Function.update χ k (effSinr pP pD k)
  have hfeas' : Problem20Feasible K L effSinr ε Rreq E χ' pP pD := by
    refine ⟨hopt.1.1, fun j ↦ ?_, fun j ↦ ?_⟩
    · rcases eq_or_ne j k with rfl | hjk
      · simp only [χ', Function.update_self, le_rfl]
      · simp only [χ', Function.update_of_ne hjk]; exact hopt.1.2.1 j
    · rcases eq_or_ne j k with rfl | hjk
      · simp only [χ', Function.update_self]; exact (hopt.1.2.2 j).trans (hopt.1.2.1 j)
      · simp only [χ', Function.update_of_ne hjk]; exact hopt.1.2.2 j
  have hχMem : χ k ∈ Set.Ici (rateThresholdInv (penaltyCoeff K L (ε k)))⁻¹ :=
    (reqSinrThreshold_ge_inv_rateThresholdInv hKL (hε0 k) (hεHalf k) (hR k).le).trans
      (hopt.1.2.2 k)
  have hstrict : w k * effRateAlt K L (ε k) (χ k) < w k * effRateAlt K L (ε k) (χ' k) := by
    simpa [χ'] using mul_lt_mul_of_pos_left
      (strictMonoOn_effRateAlt hKL (hε0 k) (hεHalf k) hχMem (hχMem.trans hlt.le) hlt) (hw k)
  have hsum_lt : weightedSumAuxObj K L w ε χ < weightedSumAuxObj K L w ε χ' := by
    rw [weightedSumAuxObj_eq_sum_effRateAlt, weightedSumAuxObj_eq_sum_effRateAlt]
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨k, Finset.mem_univ k, hstrict⟩
    rcases eq_or_ne j k with rfl | hjk
    · exact hstrict.le
    · simp only [χ', Function.update_of_ne hjk, le_rfl]
  exact hsum_lt.not_ge (hopt.2 χ' pP pD hfeas')

/-- Every `IsProblem17Opt` allocation lifts to `IsProblem20Opt` at `χ = effSinr pP pD` with
matching objective value. -/
theorem isProblem20Opt_of_isProblem17Opt {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {w ε Rreq E pP pD : Fin K → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hR : ∀ k, 0 < Rreq k)
    (hopt : IsProblem17Opt K L effSinr w ε Rreq E pP pD) :
    IsProblem20Opt K L effSinr w ε Rreq E (effSinr pP pD) pP pD ∧
      weightedSumAuxObj K L w ε (effSinr pP pD) = weightedSumRate K L w ε (effSinr pP pD) := by
  have hfeas20 := problem20Feasible_self_of_problem17Feasible hKL hε0 hεHalf hR hopt.1
  have heq : weightedSumAuxObj K L w ε (effSinr pP pD) =
      weightedSumRate K L w ε (effSinr pP pD) :=
    (weightedSumRate_eq_weightedSumAuxObj K L w ε (effSinr pP pD)
      (problem20Feasible_effSinr_pos hKL hε0 hεHalf hR hfeas20)).symm
  refine ⟨⟨hfeas20, fun χ' pP' pD' hfeas' ↦ ?_⟩, heq⟩
  exact ((weightedSumAuxObj_le_weightedSumRate_of_problem20Feasible hKL hw hε0 hεHalf hR
    hfeas').trans (hopt.2 pP' pD'
      (problem17Feasible_of_problem20Feasible hKL hε0 hεHalf hR hfeas'))).trans_eq heq.symm

/-- Every `IsProblem20Opt` with positive weights `w_k > 0` projects to `IsProblem17Opt`, with
`χ = effSinr pP pD` and equal objective values. -/
theorem isProblem17Opt_of_isProblem20Opt {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {w ε Rreq E χ pP pD : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hR : ∀ k, 0 < Rreq k)
    (hopt : IsProblem20Opt K L effSinr w ε Rreq E χ pP pD) :
    IsProblem17Opt K L effSinr w ε Rreq E pP pD ∧ (∀ k, χ k = effSinr pP pD k) ∧
      weightedSumRate K L w ε (effSinr pP pD) = weightedSumAuxObj K L w ε χ := by
  have hsat := eq_effSinr_of_isProblem20Opt hKL hw hε0 hεHalf hR hopt
  have heq : weightedSumRate K L w ε (effSinr pP pD) = weightedSumAuxObj K L w ε χ := by
    rw [funext hsat]
    exact weightedSumRate_eq_weightedSumAuxObj K L w ε (effSinr pP pD)
      (problem20Feasible_effSinr_pos hKL hε0 hεHalf hR hopt.1)
  refine ⟨⟨problem17Feasible_of_problem20Feasible hKL hε0 hεHalf hR hopt.1,
    fun pP' pD' hfeas' ↦ ?_⟩, hsat, heq⟩
  have hfeas20' := problem20Feasible_self_of_problem17Feasible hKL hε0 hεHalf hR hfeas'
  rw [weightedSumRate_eq_weightedSumAuxObj K L w ε (effSinr pP' pD')
    (problem20Feasible_effSinr_pos hKL hε0 hεHalf hR hfeas20'), heq]
  exact hopt.2 (effSinr pP' pD') pP' pD' hfeas20'

/-- Equivalence of global optima between Problem `(26)` and Problem `(24)`. -/
theorem problem20Opt_iff_problem17Opt {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {w ε Rreq E χ pP pD : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hR : ∀ k, 0 < Rreq k) :
    IsProblem20Opt K L effSinr w ε Rreq E χ pP pD ↔
      IsProblem17Opt K L effSinr w ε Rreq E pP pD ∧ ∀ k, χ k = effSinr pP pD k := by
  refine ⟨fun hopt ↦ ?_, fun ⟨hopt17, hsat⟩ ↦ ?_⟩
  · obtain ⟨h17, hsat, _⟩ := isProblem17Opt_of_isProblem20Opt hKL hw hε0 hεHalf hR hopt
    exact ⟨h17, hsat⟩
  · rw [funext hsat]
    exact (isProblem20Opt_of_isProblem17Opt hKL (fun k ↦ (hw k).le) hε0 hεHalf hR hopt17).1

/-- Power-allocation projection equivalence: `(pP, pD)` extends to a `(26)`-optimum iff `(pP, pD)`
is a `(24)`-optimum. -/
theorem exists_isProblem20Opt_iff_isProblem17Opt {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {w ε Rreq E pP pD : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hR : ∀ k, 0 < Rreq k) :
    (∃ χ, IsProblem20Opt K L effSinr w ε Rreq E χ pP pD) ↔
      IsProblem17Opt K L effSinr w ε Rreq E pP pD :=
  ⟨fun ⟨_, hopt⟩ ↦ ((problem20Opt_iff_problem17Opt hKL hw hε0 hεHalf hR).mp hopt).1,
    fun hopt17 ↦ ⟨effSinr pP pD,
      (problem20Opt_iff_problem17Opt hKL hw hε0 hεHalf hR).mpr ⟨hopt17, fun _ ↦ rfl⟩⟩⟩

/-- Feasible objective value set for Problem `(24)`. -/
def problem17ValueSet (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (w ε Rreq E : Fin K → ℝ) : Set ℝ :=
  {v | ∃ pP pD, Problem17Feasible K L effSinr ε Rreq E pP pD ∧
    v = weightedSumRate K L w ε (effSinr pP pD)}

/-- Definitional unfolding of `problem17ValueSet`. -/
theorem problem17ValueSet_def (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (w ε Rreq E : Fin K → ℝ) :
    problem17ValueSet K L effSinr w ε Rreq E =
      {v | ∃ pP pD, Problem17Feasible K L effSinr ε Rreq E pP pD ∧
        v = weightedSumRate K L w ε (effSinr pP pD)} := by rfl

/-- Membership characterization for `problem17ValueSet`. -/
@[simp] theorem mem_problem17ValueSet_iff (K L : ℕ)
    (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ) (w ε Rreq E : Fin K → ℝ) (v : ℝ) :
    v ∈ problem17ValueSet K L effSinr w ε Rreq E ↔
      ∃ pP pD, Problem17Feasible K L effSinr ε Rreq E pP pD ∧
        v = weightedSumRate K L w ε (effSinr pP pD) := by rfl

/-- Feasible objective value set for Problem `(26)`. -/
def problem20ValueSet (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (w ε Rreq E : Fin K → ℝ) : Set ℝ :=
  {v | ∃ χ pP pD, Problem20Feasible K L effSinr ε Rreq E χ pP pD ∧
    v = weightedSumAuxObj K L w ε χ}

/-- Definitional unfolding of `problem20ValueSet`. -/
theorem problem20ValueSet_def (K L : ℕ) (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ)
    (w ε Rreq E : Fin K → ℝ) :
    problem20ValueSet K L effSinr w ε Rreq E =
      {v | ∃ χ pP pD, Problem20Feasible K L effSinr ε Rreq E χ pP pD ∧
        v = weightedSumAuxObj K L w ε χ} := by rfl

/-- Membership characterization for `problem20ValueSet`. -/
@[simp] theorem mem_problem20ValueSet_iff (K L : ℕ)
    (effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ) (w ε Rreq E : Fin K → ℝ) (v : ℝ) :
    v ∈ problem20ValueSet K L effSinr w ε Rreq E ↔
      ∃ χ pP pD, Problem20Feasible K L effSinr ε Rreq E χ pP pD ∧
        v = weightedSumAuxObj K L w ε χ := by rfl

/-- Equality of supremum optimal objective values between Problem `(26)` and Problem `(24)`. -/
theorem sSup_problem20ValueSet_eq_sSup_problem17ValueSet {K L : ℕ} (hKL : K < L)
    {effSinr : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ} {w ε Rreq E : Fin K → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hR : ∀ k, 0 < Rreq k) :
    sSup (problem20ValueSet K L effSinr w ε Rreq E) =
      sSup (problem17ValueSet K L effSinr w ε Rreq E) := by
  set S₁ := problem17ValueSet K L effSinr w ε Rreq E
  set S₂ := problem20ValueSet K L effSinr w ε Rreq E
  have hsub : S₁ ⊆ S₂ := by
    rintro v ⟨pP, pD, h17, rfl⟩
    have h20 := problem20Feasible_self_of_problem17Feasible hKL hε0 hεHalf hR h17
    exact ⟨effSinr pP pD, pP, pD, h20, weightedSumRate_eq_weightedSumAuxObj K L w ε _
      (problem20Feasible_effSinr_pos hKL hε0 hεHalf hR h20)⟩
  have hdom : ∀ v ∈ S₂, ∃ u ∈ S₁, v ≤ u := fun v ⟨_, pP, pD, h20, hv⟩ ↦
    ⟨weightedSumRate K L w ε (effSinr pP pD),
      ⟨pP, pD, problem17Feasible_of_problem20Feasible hKL hε0 hεHalf hR h20, rfl⟩,
      hv ▸ weightedSumAuxObj_le_weightedSumRate_of_problem20Feasible hKL hw hε0 hεHalf hR h20⟩
  by_cases hne1 : S₁.Nonempty
  · have hne2 : S₂.Nonempty := hne1.mono hsub
    by_cases hbdd1 : BddAbove S₁
    · have hbdd2 : BddAbove S₂ := let ⟨B, hB⟩ := hbdd1
        ⟨B, fun v hv ↦ let ⟨u, hu, hvu⟩ := hdom v hv; hvu.trans (hB hu)⟩
      exact le_antisymm
        (csSup_le hne2 fun v hv ↦ let ⟨u, hu, hvu⟩ := hdom v hv; hvu.trans (le_csSup hbdd1 hu))
        (csSup_le_csSup hbdd2 hne1 hsub)
    · rw [Real.sSup_of_not_bddAbove fun h ↦ hbdd1 (h.mono hsub), Real.sSup_of_not_bddAbove hbdd1]
  · have hnot2 : ¬ S₂.Nonempty := fun ⟨v, hv⟩ ↦ let ⟨u, hu, _⟩ := hdom v hv; hne1 ⟨u, hu⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hnot2, Set.not_nonempty_iff_eq_empty.mp hne1]

/-- Boundedness above of `problem17ValueSet` for MRC (`1 ≤ M`). -/
theorem bddAbove_problem17ValueSet_mrc {K L M : ℕ} (hKL : K < L) (hM : 1 ≤ M)
    {α w ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hw : ∀ k, 0 ≤ w k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) :
    BddAbove (problem17ValueSet K L (mrcEffSinr K M α) w ε Rreq E) :=
  ⟨_, fun _ ⟨_, _, h17, hv⟩ ↦ hv ▸
    weightedSumRate_le_of_energyBudgetFeasible_mrc hKL hM hα hw hε0 hεHalf h17.1 h17.2.1⟩

/-- Boundedness above of `problem20ValueSet` for MRC (`1 ≤ M`). -/
theorem bddAbove_problem20ValueSet_mrc {K L M : ℕ} (hKL : K < L) (hM : 1 ≤ M)
    {α w ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hw : ∀ k, 0 ≤ w k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    BddAbove (problem20ValueSet K L (mrcEffSinr K M α) w ε Rreq E) :=
  ⟨_, fun _ ⟨_, _, _, h20, hv⟩ ↦ hv ▸ weightedSumAuxObj_le_of_energyBudgetFeasible_mrc hKL hM hα
    hw hε0 hεHalf h20.1 (fun k ↦ (problem20Feasible_chi_pos hKL hε0 hεHalf hR h20 k).le) h20.2.1⟩

/-- Boundedness above of `problem17ValueSet` for ZF (`K ≤ M`). -/
theorem bddAbove_problem17ValueSet_zf {K L M : ℕ} (hKL : K < L) (hKM : K ≤ M)
    {α w ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hw : ∀ k, 0 ≤ w k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) :
    BddAbove (problem17ValueSet K L (zfEffSinr K M α) w ε Rreq E) :=
  ⟨_, fun _ ⟨_, _, h17, hv⟩ ↦ hv ▸
    weightedSumRate_le_of_energyBudgetFeasible_zf hKL hKM hα hw hε0 hεHalf h17.1 h17.2.1⟩

/-- Boundedness above of `problem20ValueSet` for ZF (`K ≤ M`). -/
theorem bddAbove_problem20ValueSet_zf {K L M : ℕ} (hKL : K < L) (hKM : K ≤ M)
    {α w ε Rreq E : Fin K → ℝ} (hα : ∀ k, 0 < α k) (hw : ∀ k, 0 ≤ w k)
    (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2) (hR : ∀ k, 0 < Rreq k) :
    BddAbove (problem20ValueSet K L (zfEffSinr K M α) w ε Rreq E) :=
  ⟨_, fun _ ⟨_, _, _, h20, hv⟩ ↦ hv ▸ weightedSumAuxObj_le_of_energyBudgetFeasible_zf hKL hKM hα
    hw hε0 hεHalf h20.1 (fun k ↦ (problem20Feasible_chi_pos hKL hε0 hεHalf hR h20 k).le) h20.2.1⟩

/-! ### 4. Non-Vacuity Witness (`K = 2, M = 20, L = 100`) -/

/-- Non-vacuity witness: concrete parameters with `K = 2, M = 20, L = 100` satisfy all standing
hypotheses and inhabit both `Problem17Feasible` and `Problem20Feasible` for MRC and ZF. -/
theorem witness_problem17_problem20_feasible_fin_two :
    ∃ (α w ε Rreq E χMrc χZf pP pD : Fin 2 → ℝ),
      (∀ k, 0 < α k) ∧ (∀ k, 0 < w k) ∧ (∀ k, 0 < ε k ∧ ε k < 1 / 2) ∧
      (∀ k, 0 < Rreq k) ∧ (∀ k, 0 < E k) ∧
      Problem17Feasible 2 100 (mrcEffSinr 2 20 α) ε Rreq E pP pD ∧
      Problem20Feasible 2 100 (mrcEffSinr 2 20 α) ε Rreq E χMrc pP pD ∧
      Problem17Feasible 2 100 (zfEffSinr 2 20 α) ε Rreq E pP pD ∧
      Problem20Feasible 2 100 (zfEffSinr 2 20 α) ε Rreq E χZf pP pD := by
  let α : Fin 2 → ℝ := fun _ ↦ 1; let w : Fin 2 → ℝ := fun _ ↦ 1
  let ε : Fin 2 → ℝ := fun _ ↦ ProbabilityTheory.gaussianQ 1
  let Rreq : Fin 2 → ℝ := fun _ ↦ 1 / 2; let E : Fin 2 → ℝ := fun _ ↦ 100
  let pP : Fin 2 → ℝ := fun _ ↦ 1; let pD : Fin 2 → ℝ := fun _ ↦ 1
  let χMrc := mrcEffSinr 2 20 α pP pD; let χZf := zfEffSinr 2 20 α pP pD
  have hε0 : ∀ k, 0 < ε k := fun _ ↦ ProbabilityTheory.gaussianQ_pos 1
  have hεHalf : ∀ k, ε k < 1 / 2 := fun _ ↦ by
    simpa [ε, ProbabilityTheory.gaussianQ_zero] using
      ProbabilityTheory.strictAnti_gaussianQ zero_lt_one
  have hR : ∀ k, 0 < Rreq k := fun _ ↦ by norm_num
  have hE : EnergyBudgetFeasible 2 100 E pP pD :=
    (energyBudgetFeasible_iff 2 100 E pP pD).mpr
      ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num [E, pP, pD]⟩
  have hpen : penaltyCoeff 2 100 (ProbabilityTheory.gaussianQ 1) < 1 / 9 := by
    have hfrac : 1 - pilotFraction 2 100 = 49 / 50 := by rw [pilotFraction_def]; norm_num
    rw [penaltyCoeff_def, ProbabilityTheory.stdNormalUpperQuantile_gaussianQ 1, hfrac]
    norm_num [show (100 : ℝ) * (49 / 50) = 98 by norm_num]
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (9 : ℝ) ^ 2 < 98)]
  have hln2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp_lt : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hrate_ge : ∀ {γ : ℝ}, 4 ≤ γ →
      1 / 2 ≤ effRateFromSinr 2 100 (ProbabilityTheory.gaussianQ 1) γ := by
    intro γ hγ; have hγpos : 0 < γ := by linarith
    rw [effRateFromSinr_eq_effRateAlt 2 100 _ hγpos, effRateAlt_def]
    have h1b : 1 - pilotFraction 2 100 = 49 / 50 := by rw [pilotFraction_def]; norm_num
    have hlogγ : 1 < Real.log (1 + γ) := by rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
    have hpen_pos := penaltyCoeff_pos (K := 2) (L := 100) (by norm_num) (hε0 0) (hεHalf 0)
    have hmul : penaltyCoeff 2 100 (ProbabilityTheory.gaussianQ 1) * sqrtDispersion γ < 1 / 9 :=
      (mul_le_mul_of_nonneg_left (sqrtDispersion_lt_one hγpos.le).le hpen_pos.le).trans_lt
        (by simpa using hpen)
    have hinner : 8 / 9 < Real.log (1 + γ) -
        penaltyCoeff 2 100 (ProbabilityTheory.gaussianQ 1) * sqrtDispersion γ := by linarith
    have hfac : (49 / 50 : ℝ) < (1 - pilotFraction 2 100) / Real.log 2 := by
      rw [h1b]; exact (lt_div_iff₀ hln2_pos).mpr (by linarith)
    nlinarith
  have hmrc_val : ∀ k : Fin 2, χMrc k = 38 / 7 := fun k ↦ by
    fin_cases k <;>
      · simp only [χMrc, mrcEffSinr_def, pilotEstVar_def, pilotErrVar_def, α, pP, pD]
        norm_num [Fin.sum_univ_two]
  have hzf_val : ∀ k : Fin 2, χZf k = 36 / 5 := fun k ↦ by
    simp only [χZf, zfEffSinr_def, pilotEstVar_def, pilotErrVar_def, α, pP, pD]
    norm_num [Fin.sum_univ_two]
  have h17Mrc : Problem17Feasible 2 100 (mrcEffSinr 2 20 α) ε Rreq E pP pD := by
    refine ⟨hE, fun k ↦ by change 0 < χMrc k; rw [hmrc_val k]; norm_num, fun k ↦ ?_⟩
    change Rreq k ≤ effRateFromSinr 2 100 (ε k) (χMrc k)
    rw [hmrc_val k]; exact hrate_ge (by norm_num)
  have h17Zf : Problem17Feasible 2 100 (zfEffSinr 2 20 α) ε Rreq E pP pD := by
    refine ⟨hE, fun k ↦ by change 0 < χZf k; rw [hzf_val k]; norm_num, fun k ↦ ?_⟩
    change Rreq k ≤ effRateFromSinr 2 100 (ε k) (χZf k)
    rw [hzf_val k]; exact hrate_ge (by norm_num)
  have h20Mrc := problem20Feasible_self_of_problem17Feasible (by norm_num) hε0 hεHalf hR h17Mrc
  have h20Zf := problem20Feasible_self_of_problem17Feasible (by norm_num) hε0 hεHalf hR h17Zf
  exact ⟨α, w, ε, Rreq, E, χMrc, χZf, pP, pD, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun k ↦ ⟨hε0 k, hεHalf k⟩, hR, fun _ ↦ by norm_num, h17Mrc, h20Mrc, h17Zf, h20Zf⟩

end Papers.arxiv_1912_12438

end
