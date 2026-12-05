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

public import PaperLib.Optimization.GeometricProgramming.Basic
public import PaperLib.Optimization.GeometricProgramming.Defs
public import PaperLib.Probability.GaussianTail.InverseTail
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Erase

/-!
# Core Definitions for Massive-MIMO URLLC Power Allocation

Core mathematical definitions and elementary bounds for *Joint Pilot and Payload Power Allocation
for Massive-MIMO-enabled URLLC IIoT Networks* (`arXiv:1912.12438v1`):

1. **Pilot overhead and MMSE variance expressions**: `pilotFraction` ($\beta = K/L$),
   `pilotEstVar` ($\sigma_k$), and `pilotErrVar` ($\delta_k$).
2. **Finite-blocklength rate and dispersion functions**: `channelDispersion` ($V(\gamma)$),
   `sqrtDispersion` ($G(x) = \sqrt{1 - (1 + x)^{-2}}$), `instRate` ($R_k$), `penaltyCoeff` ($a_k$),
   `rateCoreFun` ($f(x)$), `rateThresholdFun` ($g(x)$), and `scaledWeight` ($\tilde{w}_k$).
3. **Effective SINRs, ergodic rate lower bounds, and energy feasibility**: `mrcEffSinr`
   ($\hat{\gamma}_k^{\mathrm{MRC}}$), `zfEffSinr` ($\hat{\gamma}_k^{\mathrm{ZF}}$),
   `effRateFromSinr` ($\hat{R}_k$), `effRateAlt`, `weightedSumRate`, `weightedSumAuxObj`, and
   `EnergyBudgetFeasible`.

## Main declarations

- `Papers.arxiv_1912_12438.pilotFraction`, `Papers.arxiv_1912_12438.pilotEstVar`,
  `Papers.arxiv_1912_12438.pilotErrVar`.
- `Papers.arxiv_1912_12438.channelDispersion`, `Papers.arxiv_1912_12438.sqrtDispersion`,
  `Papers.arxiv_1912_12438.instRate`, `Papers.arxiv_1912_12438.penaltyCoeff`,
  `Papers.arxiv_1912_12438.rateCoreFun`, `Papers.arxiv_1912_12438.rateThresholdFun`,
  `Papers.arxiv_1912_12438.scaledWeight`.
- `Papers.arxiv_1912_12438.mrcEffSinr`, `Papers.arxiv_1912_12438.zfEffSinr`,
  `Papers.arxiv_1912_12438.effRateFromSinr`, `Papers.arxiv_1912_12438.effRateAlt`,
  `Papers.arxiv_1912_12438.weightedSumRate`, `Papers.arxiv_1912_12438.weightedSumAuxObj`,
  `Papers.arxiv_1912_12438.EnergyBudgetFeasible`.

## Source correspondence

Compiled `Massive_MIMO_URLLC.tex` (`arXiv:1912.12438v1`):
- Equations `(5)` and `(6)`: `pilotEstVar`, `pilotErrVar`.
- Equations `(7)`, `(13)`, `(14)`, `(17)`, and `(18)`: `instRate`, `rateCoreFun`,
  `rateThresholdFun`, `penaltyCoeff`, `pilotFraction`.
- Theorems 1–2 (eqs. `(20)`–`(23)`): `mrcEffSinr`, `zfEffSinr`, `effRateFromSinr`.
- Problem `(24)` (`:304-311`, eq. `(24c)`) and Problem `(26)` (`:330-336`):
  `weightedSumRate`, `weightedSumAuxObj`, `sqrtDispersion`, `scaledWeight`,
  `EnergyBudgetFeasible`.
-/

public section

noncomputable section

namespace Papers.arxiv_1912_12438

open Finset Real
open scoped BigOperators

/-! ### 1. Pilot Overhead and MMSE Channel Estimation Variances -/

/-- Pilot overhead fraction $\beta = K / L$. -/
def pilotFraction (K L : ℕ) : ℝ :=
  (K : ℝ) / (L : ℝ)

/-- Definitional unfolding of `pilotFraction`. -/
theorem pilotFraction_def (K L : ℕ) :
    pilotFraction K L = (K : ℝ) / (L : ℝ) := by rfl

/-- Positivity of `pilotFraction K L` when `0 < K` and `0 < L`. -/
theorem pilotFraction_pos {K L : ℕ} (hK : 0 < K) (hL : 0 < L) :
    0 < pilotFraction K L := by
  rw [pilotFraction_def]
  exact div_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hL)

/-- Strict upper bound `pilotFraction K L < 1` when `K < L`. -/
theorem pilotFraction_lt_one {K L : ℕ} (hKL : K < L) :
    pilotFraction K L < 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le K) hKL)
  rw [pilotFraction_def, div_lt_one hLpos]
  exact Nat.cast_lt.mpr hKL

/-- Data-transmission fraction `1 - pilotFraction K L` equals `(L - K) / L` when `0 < L`. -/
theorem one_sub_pilotFraction_eq {K L : ℕ} (hL : 0 < L) :
    1 - pilotFraction K L = ((L : ℝ) - (K : ℝ)) / (L : ℝ) := by
  have hL0 : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  rw [pilotFraction_def, one_sub_div hL0]

/-- Strict positivity of `1 - pilotFraction K L` when `K < L`. -/
theorem one_sub_pilotFraction_pos {K L : ℕ} (hKL : K < L) :
    0 < 1 - pilotFraction K L :=
  sub_pos.mpr (pilotFraction_lt_one hKL)

/-- MMSE channel-estimate variance per antenna
$\sigma_k = \frac{\alpha_k^2 K p_k^p}{\alpha_k K p_k^p + 1}$. -/
def pilotEstVar (α : ℝ) (K : ℕ) (pP : ℝ) : ℝ :=
  α ^ 2 * (K : ℝ) * pP / (α * (K : ℝ) * pP + 1)

/-- Definitional unfolding of `pilotEstVar`. -/
theorem pilotEstVar_def (α : ℝ) (K : ℕ) (pP : ℝ) :
    pilotEstVar α K pP = α ^ 2 * (K : ℝ) * pP / (α * (K : ℝ) * pP + 1) := by rfl

/-- Strict positivity of `pilotEstVar α K pP` when `0 < α`, `0 < K`, and `0 < pP`. -/
theorem pilotEstVar_pos {α : ℝ} (hα : 0 < α) {K : ℕ} (hK : 0 < K) {pP : ℝ} (hp : 0 < pP) :
    0 < pilotEstVar α K pP := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [pilotEstVar_def]
  positivity

/-- Nonnegativity of `pilotEstVar α K pP` when `0 ≤ α` and `0 ≤ pP`. -/
theorem pilotEstVar_nonneg {α : ℝ} (hα : 0 ≤ α) (K : ℕ) {pP : ℝ} (hp : 0 ≤ pP) :
    0 ≤ pilotEstVar α K pP := by
  rw [pilotEstVar_def]
  positivity

/-- MMSE estimation-error variance per antenna
$\delta_k = \frac{\alpha_k}{\alpha_k K p_k^p + 1}$. -/
def pilotErrVar (α : ℝ) (K : ℕ) (pP : ℝ) : ℝ :=
  α / (α * (K : ℝ) * pP + 1)

/-- Definitional unfolding of `pilotErrVar`. -/
theorem pilotErrVar_def (α : ℝ) (K : ℕ) (pP : ℝ) :
    pilotErrVar α K pP = α / (α * (K : ℝ) * pP + 1) := by rfl

/-- Strict positivity of `pilotErrVar α K pP` when `0 < α` and `0 ≤ pP`. -/
theorem pilotErrVar_pos {α : ℝ} (hα : 0 < α) (K : ℕ) {pP : ℝ} (hp : 0 ≤ pP) :
    0 < pilotErrVar α K pP := by
  rw [pilotErrVar_def]
  positivity

/-- Variance conservation identity $\sigma_k + \delta_k = \alpha_k$ for `0 ≤ α` and `0 ≤ pP`. -/
theorem pilotEstVar_add_pilotErrVar {α : ℝ} (hα : 0 ≤ α) (K : ℕ) {pP : ℝ} (hp : 0 ≤ pP) :
    pilotEstVar α K pP + pilotErrVar α K pP = α := by
  have hden : α * (K : ℝ) * pP + 1 ≠ 0 := by positivity
  rw [pilotEstVar_def, pilotErrVar_def, ← add_div, div_eq_iff hden]
  ring

/-- Upper bound `pilotEstVar α K pP < α` when `0 < α` and `0 ≤ pP`. -/
theorem pilotEstVar_lt_alpha {α : ℝ} (hα : 0 < α) (K : ℕ) {pP : ℝ} (hp : 0 ≤ pP) :
    pilotEstVar α K pP < α := by
  have hsum := pilotEstVar_add_pilotErrVar hα.le K hp
  have herr := pilotErrVar_pos hα K hp
  linarith

/-- Upper bound `pilotEstVar α K pP ≤ α ^ 2 * K * pP` when `0 ≤ α` and `0 ≤ pP`. -/
theorem pilotEstVar_le_mul {α : ℝ} (hα : 0 ≤ α) (K : ℕ) {pP : ℝ} (hp : 0 ≤ pP) :
    pilotEstVar α K pP ≤ α ^ 2 * (K : ℝ) * pP := by
  rw [pilotEstVar_def]
  have h1 : 1 ≤ α * (K : ℝ) * pP + 1 := by
    have : 0 ≤ α * (K : ℝ) * pP := by positivity
    linarith
  exact div_le_self (by positivity) h1

/-- Upper bound `pilotErrVar α K pP ≤ α` when `0 ≤ α` and `0 ≤ pP`. -/
theorem pilotErrVar_le_alpha {α : ℝ} (hα : 0 ≤ α) (K : ℕ) {pP : ℝ} (hp : 0 ≤ pP) :
    pilotErrVar α K pP ≤ α := by
  rw [pilotErrVar_def]
  have h1 : 1 ≤ α * (K : ℝ) * pP + 1 := by
    have : 0 ≤ α * (K : ℝ) * pP := by positivity
    linarith
  exact div_le_self hα h1

/-! ### 2. Channel Dispersion, Finite-Blocklength Rate, and Penalty Threshold Functions -/

/-- Channel dispersion $V(\gamma) = 1 - (1 + \gamma)^{-2}$. -/
def channelDispersion (γ : ℝ) : ℝ :=
  1 - ((1 + γ) ^ 2)⁻¹

/-- Definitional unfolding of `channelDispersion`. -/
theorem channelDispersion_def (γ : ℝ) :
    channelDispersion γ = 1 - ((1 + γ) ^ 2)⁻¹ := by rfl

/-- Rational representation `channelDispersion x = (x ^ 2 + 2 * x) / (1 + x) ^ 2` for `x ≠ -1`.
-/
theorem channelDispersion_eq_div {x : ℝ} (hx : x ≠ -1) :
    channelDispersion x = (x ^ 2 + 2 * x) / (1 + x) ^ 2 := by
  have hx1 : 1 + x ≠ 0 := by intro h; apply hx; linarith
  rw [channelDispersion_def]
  field_simp [hx1]
  ring

/-- Nonnegativity of `channelDispersion x` for `0 ≤ x`. -/
theorem channelDispersion_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ channelDispersion x := by
  rw [channelDispersion_eq_div (by linarith)]
  positivity

/-- Strict upper bound `channelDispersion x < 1` for `0 ≤ x`. -/
theorem channelDispersion_lt_one {x : ℝ} (hx : 0 ≤ x) :
    channelDispersion x < 1 := by
  rw [channelDispersion_def]
  have hpos : 0 < ((1 + x) ^ 2)⁻¹ := by positivity
  linarith

/-- Square-root dispersion $G(x) = \sqrt{1 - (1 + x)^{-2}}$. -/
def sqrtDispersion (x : ℝ) : ℝ :=
  Real.sqrt (channelDispersion x)

/-- Definitional unfolding of `sqrtDispersion`. -/
theorem sqrtDispersion_def (x : ℝ) :
    sqrtDispersion x = Real.sqrt (channelDispersion x) := by rfl

/-- Closed form `sqrtDispersion x = √(x ^ 2 + 2 * x) / (x + 1)` for `0 ≤ x`. -/
theorem sqrtDispersion_eq_div {x : ℝ} (hx : 0 ≤ x) :
    sqrtDispersion x = Real.sqrt (x ^ 2 + 2 * x) / (x + 1) := by
  rw [sqrtDispersion_def, channelDispersion_eq_div (by linarith),
    Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith)]
  ring

/-- `sqrtDispersion 0 = 0`. -/
@[simp]
theorem sqrtDispersion_zero : sqrtDispersion 0 = 0 := by
  simp [sqrtDispersion_def, channelDispersion_def]

/-- Nonnegativity `0 ≤ sqrtDispersion x`. -/
theorem sqrtDispersion_nonneg (x : ℝ) : 0 ≤ sqrtDispersion x := by
  rw [sqrtDispersion_def]
  exact Real.sqrt_nonneg _

/-- Strict upper bound `sqrtDispersion x < 1` for `0 ≤ x`. -/
theorem sqrtDispersion_lt_one {x : ℝ} (hx : 0 ≤ x) :
    sqrtDispersion x < 1 := by
  rw [sqrtDispersion_def]
  calc
    Real.sqrt (channelDispersion x) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (channelDispersion_nonneg hx) (channelDispersion_lt_one hx)
    _ = 1 := Real.sqrt_one

/-- Normalized short-packet penalty coefficient
$a(\varepsilon) = Q^{-1}(\varepsilon) / \sqrt{L (1 - \beta)}$. -/
def penaltyCoeff (K L : ℕ) (ε : ℝ) : ℝ :=
  ProbabilityTheory.stdNormalUpperQuantile ε /
    Real.sqrt ((L : ℝ) * (1 - pilotFraction K L))

/-- Definitional unfolding of `penaltyCoeff`. -/
theorem penaltyCoeff_def (K L : ℕ) (ε : ℝ) :
    penaltyCoeff K L ε =
      ProbabilityTheory.stdNormalUpperQuantile ε /
        Real.sqrt ((L : ℝ) * (1 - pilotFraction K L)) := by rfl

/-- Positivity of `penaltyCoeff K L ε` when `K < L` and `ε ∈ (0, 1 / 2)`. -/
theorem penaltyCoeff_pos {K L : ℕ} (hKL : K < L) {ε : ℝ} (hε0 : 0 < ε) (hεHalf : ε < 1 / 2) :
    0 < penaltyCoeff K L ε := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le K) hKL)
  have h1b : 0 < 1 - pilotFraction K L := one_sub_pilotFraction_pos hKL
  have hε01 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, lt_trans hεHalf (by norm_num)⟩
  have hhalf01 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hQpos : 0 < ProbabilityTheory.stdNormalUpperQuantile ε := by
    rw [← ProbabilityTheory.stdNormalUpperQuantile_inv_two]
    exact ProbabilityTheory.strictAntiOn_stdNormalUpperQuantile hε01 hhalf01 hεHalf
  rw [penaltyCoeff_def]
  exact div_pos hQpos (Real.sqrt_pos.mpr (mul_pos hLpos h1b))

/-- Instantaneous finite-blocklength achievable data rate
$R_k = (1 - \beta)\log_2(1 + \gamma) - \sqrt{\frac{(1 - \beta) V(\gamma)}{L}}
\frac{Q^{-1}(\varepsilon)}{\ln 2}$. -/
def instRate (K L : ℕ) (ε γ : ℝ) : ℝ :=
  (1 - pilotFraction K L) * (Real.log (1 + γ) / Real.log 2) -
    Real.sqrt ((1 - pilotFraction K L) * channelDispersion γ / (L : ℝ)) *
      (ProbabilityTheory.stdNormalUpperQuantile ε / Real.log 2)

/-- Definitional unfolding of `instRate`. -/
theorem instRate_def (K L : ℕ) (ε γ : ℝ) :
    instRate K L ε γ =
      (1 - pilotFraction K L) * (Real.log (1 + γ) / Real.log 2) -
        Real.sqrt ((1 - pilotFraction K L) * channelDispersion γ / (L : ℝ)) *
          (ProbabilityTheory.stdNormalUpperQuantile ε / Real.log 2) := by rfl

/-- Core normalized inverse-SINR rate function
$f(x) = \ln(1 + 1/x) - a \frac{\sqrt{2x + 1}}{x + 1}$. -/
def rateCoreFun (a x : ℝ) : ℝ :=
  Real.log (1 + 1 / x) - a * (Real.sqrt (2 * x + 1) / (x + 1))

/-- Definitional unfolding of `rateCoreFun`. -/
theorem rateCoreFun_def (a x : ℝ) :
    rateCoreFun a x = Real.log (1 + 1 / x) - a * (Real.sqrt (2 * x + 1) / (x + 1)) := by rfl

/-- For `x > 0`, `Real.sqrt (2 * x + 1) / (x + 1) = sqrtDispersion x⁻¹`. -/
theorem sqrt_two_mul_add_one_div_eq_sqrtDispersion_inv {x : ℝ} (hx : 0 < x) :
    Real.sqrt (2 * x + 1) / (x + 1) = sqrtDispersion x⁻¹ := by
  rw [sqrtDispersion_eq_div (inv_pos.mpr hx).le]
  have hx1 : x + 1 ≠ 0 := by linarith
  have hinv1 : x⁻¹ + 1 ≠ 0 := by positivity
  have hid : Real.sqrt (x⁻¹ ^ 2 + 2 * x⁻¹) = Real.sqrt (2 * x + 1) / x := by
    have heq : x⁻¹ ^ 2 + 2 * x⁻¹ = (2 * x + 1) / x ^ 2 := by
      field_simp [hx.ne']
      ring
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
  rw [hid]
  field_simp [hx.ne', hx1, hinv1]
  ring

/-- For `γ > 0`, `rateCoreFun a γ⁻¹ = Real.log (1 + γ) - a * sqrtDispersion γ`. -/
theorem rateCoreFun_inv {a γ : ℝ} (hγ : 0 < γ) :
    rateCoreFun a γ⁻¹ = Real.log (1 + γ) - a * sqrtDispersion γ := by
  rw [rateCoreFun_def, one_div, inv_inv,
    sqrt_two_mul_add_one_div_eq_sqrtDispersion_inv (inv_pos.mpr hγ), inv_inv]

/-- Equivalence between `instRate K L ε γ` and
`((1 - β) / ln 2) * rateCoreFun (penaltyCoeff K L ε) γ⁻¹` for `K < L` and `0 < γ`. -/
theorem instRate_eq_mul_rateCoreFun {K L : ℕ} (hKL : K < L) (ε : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    instRate K L ε γ =
      (1 - pilotFraction K L) / Real.log 2 * rateCoreFun (penaltyCoeff K L ε) γ⁻¹ := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le K) hKL)
  have h1b : 0 < 1 - pilotFraction K L := one_sub_pilotFraction_pos hKL
  have hV : 0 ≤ channelDispersion γ := channelDispersion_nonneg hγ.le
  have hsqrt_factor :
      Real.sqrt ((1 - pilotFraction K L) * channelDispersion γ / (L : ℝ)) =
        (1 - pilotFraction K L) * Real.sqrt (channelDispersion γ) /
          Real.sqrt ((L : ℝ) * (1 - pilotFraction K L)) := by
    have heq :
        (1 - pilotFraction K L) * channelDispersion γ / (L : ℝ) =
          (1 - pilotFraction K L) ^ 2 * channelDispersion γ /
            ((L : ℝ) * (1 - pilotFraction K L)) := by
      field_simp [hLpos.ne', h1b.ne']
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1b.le]
  rw [instRate_def, rateCoreFun_inv hγ, penaltyCoeff_def, sqrtDispersion_def, hsqrt_factor]
  ring

/-- Nonnegativity threshold boundary function
$g(x) = \frac{(x + 1)\ln(1 + 1/x)}{\sqrt{2x + 1}}$. -/
def rateThresholdFun (x : ℝ) : ℝ :=
  (x + 1) * Real.log (1 + 1 / x) / Real.sqrt (2 * x + 1)

/-- Definitional unfolding of `rateThresholdFun`. -/
theorem rateThresholdFun_def (x : ℝ) :
    rateThresholdFun x = (x + 1) * Real.log (1 + 1 / x) / Real.sqrt (2 * x + 1) := by rfl

/-- Characterization `0 ≤ rateCoreFun a x ↔ a ≤ rateThresholdFun x` for `0 < x`. -/
theorem rateCoreFun_nonneg_iff {a x : ℝ} (hx : 0 < x) :
    0 ≤ rateCoreFun a x ↔ a ≤ rateThresholdFun x := by
  have hden : 0 < Real.sqrt (2 * x + 1) / (x + 1) := by positivity
  rw [rateCoreFun_def, sub_nonneg, ← le_div_iff₀ hden, rateThresholdFun_def]
  have heq :
      Real.log (1 + 1 / x) / (Real.sqrt (2 * x + 1) / (x + 1)) =
        (x + 1) * Real.log (1 + 1 / x) / Real.sqrt (2 * x + 1) := by
    rw [div_div_eq_mul_div, mul_comm (Real.log _)]
  rw [heq]

/-- Scaled weight $\tilde{w}_k = \frac{(1 - \beta) w_k}{\ln 2}$. -/
def scaledWeight (K L : ℕ) (w : ℝ) : ℝ :=
  (1 - pilotFraction K L) * w / Real.log 2

/-- Definitional unfolding of `scaledWeight`. -/
theorem scaledWeight_def (K L : ℕ) (w : ℝ) :
    scaledWeight K L w = (1 - pilotFraction K L) * w / Real.log 2 := by rfl

/-- Positivity of `scaledWeight K L w` when `K < L` and `0 < w`. -/
theorem scaledWeight_pos {K L : ℕ} (hKL : K < L) {w : ℝ} (hw : 0 < w) :
    0 < scaledWeight K L w := by
  have h1b := one_sub_pilotFraction_pos hKL
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [scaledWeight_def]
  positivity

/-! ### 3. MRC/ZF Effective SINRs, Rate Lower Bounds, and Feasibility Constraints -/

/-- Effective SINR lower-bound parameter for MRC (`eq. (21)`):
$\hat{\gamma}_k = \frac{p_k^d (M - 1) \sigma_k}
{\sum_{i \neq k} p_i^d \sigma_i + \sum_i p_i^d \delta_i + 1}$. -/
def mrcEffSinr (K M : ℕ) (α pP pD : Fin K → ℝ) (k : Fin K) : ℝ :=
  pD k * ((M : ℝ) - 1) * pilotEstVar (α k) K (pP k) /
    ((∑ i ∈ Finset.univ.erase k, pD i * pilotEstVar (α i) K (pP i)) +
      (∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i)) + 1)

/-- Definitional unfolding of `mrcEffSinr`. -/
theorem mrcEffSinr_def (K M : ℕ) (α pP pD : Fin K → ℝ) (k : Fin K) :
    mrcEffSinr K M α pP pD k =
      pD k * ((M : ℝ) - 1) * pilotEstVar (α k) K (pP k) /
        ((∑ i ∈ Finset.univ.erase k, pD i * pilotEstVar (α i) K (pP i)) +
          (∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i)) + 1) := by rfl

/-- Effective SINR lower-bound parameter for ZF (`eq. (23)`):
$\hat{\gamma}_k = \frac{(M - K) \sigma_k p_k^d}{\sum_i p_i^d \delta_i + 1}$. -/
def zfEffSinr (K M : ℕ) (α pP pD : Fin K → ℝ) (k : Fin K) : ℝ :=
  ((M : ℝ) - (K : ℝ)) * pilotEstVar (α k) K (pP k) * pD k /
    ((∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i)) + 1)

/-- Definitional unfolding of `zfEffSinr`. -/
theorem zfEffSinr_def (K M : ℕ) (α pP pD : Fin K → ℝ) (k : Fin K) :
    zfEffSinr K M α pP pD k =
      ((M : ℝ) - (K : ℝ)) * pilotEstVar (α k) K (pP k) * pD k /
        ((∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i)) + 1) := by rfl

/-- Lower-bound achievable data rate $\hat{R}_k$ expressed as
$\frac{1 - \beta}{\ln 2} f_k(1 / \hat{\gamma}_k)$. -/
def effRateFromSinr (K L : ℕ) (ε γHat : ℝ) : ℝ :=
  (1 - pilotFraction K L) / Real.log 2 * rateCoreFun (penaltyCoeff K L ε) γHat⁻¹

/-- Definitional unfolding of `effRateFromSinr`. -/
theorem effRateFromSinr_def (K L : ℕ) (ε γHat : ℝ) :
    effRateFromSinr K L ε γHat =
      (1 - pilotFraction K L) / Real.log 2 * rateCoreFun (penaltyCoeff K L ε) γHat⁻¹ := by rfl

/-- Auxiliary-variable form $\frac{1 - \beta}{\ln 2}(\ln(1 + \chi) - a G(\chi))$ appearing in
Problem `(26)`. -/
def effRateAlt (K L : ℕ) (ε χ : ℝ) : ℝ :=
  (1 - pilotFraction K L) / Real.log 2 *
    (Real.log (1 + χ) - penaltyCoeff K L ε * sqrtDispersion χ)

/-- Definitional unfolding of `effRateAlt`. -/
theorem effRateAlt_def (K L : ℕ) (ε χ : ℝ) :
    effRateAlt K L ε χ =
      (1 - pilotFraction K L) / Real.log 2 *
        (Real.log (1 + χ) - penaltyCoeff K L ε * sqrtDispersion χ) := by rfl

/-- Equality `effRateFromSinr K L ε χ = effRateAlt K L ε χ` whenever `0 < χ`. -/
theorem effRateFromSinr_eq_effRateAlt (K L : ℕ) (ε : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    effRateFromSinr K L ε χ = effRateAlt K L ε χ := by
  rw [effRateFromSinr_def, effRateAlt_def, rateCoreFun_inv hχ]

/-- Weighted sum achievable rate lower bound $\sum_k w_k \hat{R}_k$. -/
def weightedSumRate (K L : ℕ) (w ε γHat : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, w k * effRateFromSinr K L (ε k) (γHat k)

/-- Definitional unfolding of `weightedSumRate`. -/
theorem weightedSumRate_def (K L : ℕ) (w ε γHat : Fin K → ℝ) :
    weightedSumRate K L w ε γHat =
      ∑ k : Fin K, w k * effRateFromSinr K L (ε k) (γHat k) := by rfl

/-- Auxiliary-variable weighted sum objective
$\sum_k \tilde{w}_k (\ln(1 + \chi_k) - a_k G(\chi_k))$ of Problem `(26)` (`eq. (26a)`). -/
def weightedSumAuxObj (K L : ℕ) (w ε χ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, scaledWeight K L (w k) *
    (Real.log (1 + χ k) - penaltyCoeff K L (ε k) * sqrtDispersion (χ k))

/-- Definitional unfolding of `weightedSumAuxObj`. -/
theorem weightedSumAuxObj_def (K L : ℕ) (w ε χ : Fin K → ℝ) :
    weightedSumAuxObj K L w ε χ =
      ∑ k : Fin K, scaledWeight K L (w k) *
        (Real.log (1 + χ k) - penaltyCoeff K L (ε k) * sqrtDispersion (χ k)) := by rfl

/-- Equality `weightedSumRate K L w ε χ = weightedSumAuxObj K L w ε χ` when `∀ k, 0 < χ k`. -/
theorem weightedSumRate_eq_weightedSumAuxObj (K L : ℕ) (w ε χ : Fin K → ℝ)
    (hχ : ∀ k, 0 < χ k) :
    weightedSumRate K L w ε χ = weightedSumAuxObj K L w ε χ := by
  rw [weightedSumRate_def, weightedSumAuxObj_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [effRateFromSinr_eq_effRateAlt K L (ε k) (hχ k), effRateAlt_def, scaledWeight_def]
  ring

/-- Per-device nonnegative power and energy constraint (`eq. (24c)`):
$0 \le p_k^p$, $0 \le p_k^d$, and $K p_k^p + (L - K) p_k^d \le E_k$ for every device $k$. -/
def EnergyBudgetFeasible (K L : ℕ) (E pP pD : Fin K → ℝ) : Prop :=
  (∀ k, 0 ≤ pP k) ∧ (∀ k, 0 ≤ pD k) ∧
    ∀ k, (K : ℝ) * pP k + ((L : ℝ) - (K : ℝ)) * pD k ≤ E k

/-- Definitional unfolding of `EnergyBudgetFeasible`. -/
theorem energyBudgetFeasible_def (K L : ℕ) (E pP pD : Fin K → ℝ) :
    EnergyBudgetFeasible K L E pP pD =
      ((∀ k, 0 ≤ pP k) ∧ (∀ k, 0 ≤ pD k) ∧
        ∀ k, (K : ℝ) * pP k + ((L : ℝ) - (K : ℝ)) * pD k ≤ E k) := by rfl

/-- Equational characterization of `EnergyBudgetFeasible`. -/
@[simp]
theorem energyBudgetFeasible_iff (K L : ℕ) (E pP pD : Fin K → ℝ) :
    EnergyBudgetFeasible K L E pP pD ↔
      (∀ k, 0 ≤ pP k) ∧ (∀ k, 0 ≤ pD k) ∧
        ∀ k, (K : ℝ) * pP k + ((L : ℝ) - (K : ℝ)) * pD k ≤ E k := by rfl

/-- Zero power allocation satisfies `EnergyBudgetFeasible` whenever `∀ k, 0 ≤ E k`. -/
theorem energyBudgetFeasible_zero (K L : ℕ) {E : Fin K → ℝ} (hE : ∀ k, 0 ≤ E k) :
    EnergyBudgetFeasible K L E 0 0 := by
  simp [EnergyBudgetFeasible, hE]

/-- MRC denominator is strictly positive (`≥ 1`) whenever `∀ i, 0 < α i` and
`0 ≤ pP i, 0 ≤ pD i`. -/
theorem mrcEffSinr_denom_ge_one {K : ℕ} {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 ≤ pP i) (hpD : ∀ i, 0 ≤ pD i) (k : Fin K) :
    1 ≤ (∑ i ∈ Finset.univ.erase k, pD i * pilotEstVar (α i) K (pP i)) +
      (∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i)) + 1 := by
  have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase k, pD i * pilotEstVar (α i) K (pP i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpD i) (pilotEstVar_nonneg (hα i).le K (hpP i))
  have h2 : 0 ≤ ∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpD i) (pilotErrVar_pos (hα i) K (hpP i)).le
  linarith

/-- Positivity of `mrcEffSinr` when `2 ≤ M`, `0 < K`, `0 < α i`, `0 < pP k`, `0 < pD k`, and
`0 ≤ pP i, 0 ≤ pD i`. -/
theorem mrcEffSinr_pos {K M : ℕ} (hK : 0 < K) (hM : 2 ≤ M) {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 ≤ pP i) (hpD : ∀ i, 0 ≤ pD i)
    {k : Fin K} (hpkP : 0 < pP k) (hpkD : 0 < pD k) :
    0 < mrcEffSinr K M α pP pD k := by
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hden := lt_of_lt_of_le zero_lt_one (mrcEffSinr_denom_ge_one hα hpP hpD k)
  rw [mrcEffSinr_def]
  exact div_pos (mul_pos (mul_pos hpkD hM1) (pilotEstVar_pos (hα k) hK hpkP)) hden

/-- Nonnegativity of `mrcEffSinr` when `1 ≤ M`, `0 < α i`, `0 ≤ pP i`, `0 ≤ pD i`. -/
theorem mrcEffSinr_nonneg {K M : ℕ} (hM : 1 ≤ M) {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 ≤ pP i) (hpD : ∀ i, 0 ≤ pD i) (k : Fin K) :
    0 ≤ mrcEffSinr K M α pP pD k := by
  have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hden := lt_of_lt_of_le zero_lt_one (mrcEffSinr_denom_ge_one hα hpP hpD k)
  rw [mrcEffSinr_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (hpD k) hM1)
    (pilotEstVar_nonneg (hα k).le K (hpP k))) hden.le

/-- ZF denominator is strictly positive (`≥ 1`) whenever `∀ i, 0 < α i` and
`0 ≤ pP i, 0 ≤ pD i`. -/
theorem zfEffSinr_denom_ge_one {K : ℕ} {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 ≤ pP i) (hpD : ∀ i, 0 ≤ pD i) :
    1 ≤ (∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i)) + 1 := by
  have h2 : 0 ≤ ∑ i : Fin K, pD i * pilotErrVar (α i) K (pP i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpD i) (pilotErrVar_pos (hα i) K (hpP i)).le
  linarith

/-- Positivity of `zfEffSinr` when `K < M`, `0 < K`, `0 < α i`, `0 < pP k`, `0 < pD k`, and
`0 ≤ pP i, 0 ≤ pD i`. -/
theorem zfEffSinr_pos {K M : ℕ} (hK : 0 < K) (hKM : K < M) {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 ≤ pP i) (hpD : ∀ i, 0 ≤ pD i)
    {k : Fin K} (hpkP : 0 < pP k) (hpkD : 0 < pD k) :
    0 < zfEffSinr K M α pP pD k := by
  have hMK : (0 : ℝ) < (M : ℝ) - (K : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hKM)
  have hden := lt_of_lt_of_le zero_lt_one (zfEffSinr_denom_ge_one hα hpP hpD)
  rw [zfEffSinr_def]
  exact div_pos (mul_pos (mul_pos hMK (pilotEstVar_pos (hα k) hK hpkP)) hpkD) hden

/-- Nonnegativity of `zfEffSinr` when `K ≤ M`, `0 < α i`, `0 ≤ pP i`, `0 ≤ pD i`. -/
theorem zfEffSinr_nonneg {K M : ℕ} (hKM : K ≤ M) {α pP pD : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hpP : ∀ i, 0 ≤ pP i) (hpD : ∀ i, 0 ≤ pD i) (k : Fin K) :
    0 ≤ zfEffSinr K M α pP pD k := by
  have hMK : (0 : ℝ) ≤ (M : ℝ) - (K : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hKM)
  have hden := lt_of_lt_of_le zero_lt_one (zfEffSinr_denom_ge_one hα hpP hpD)
  rw [zfEffSinr_def]
  exact div_nonneg (mul_nonneg (mul_nonneg hMK
    (pilotEstVar_nonneg (hα k).le K (hpP k))) (hpD k)) hden.le

end Papers.arxiv_1912_12438

end
