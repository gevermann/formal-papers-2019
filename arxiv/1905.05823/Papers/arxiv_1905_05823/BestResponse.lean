module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elahe Sorouri, Madjid Eshaghi Gordji, Reza.
   Memarbashi, "An Analysis of a Fishing Model with Nonlinear Harvesting Function",
   arXiv:1905.05823, https://arxiv.org/abs/1905.05823. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1905_05823.StaticGame
public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.Optimization.GameTheory.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical Cubic Equation, First-Derivative Test, and Cardano Best Responses

Formalizes the first-order stationarity cubic (Equation `(2.5)`), strict monotonicity,
first-derivative test around the unique positive critical effort `E₁°`, and closed-form Cardano
best-response functions `B₁`, `B₂` (Equation `(2.6)`) from Section 2 of `arXiv:1905.05823`.

## Main declarations

- `Papers.arxiv_1905_05823.criticalCubicLHS`, `Papers.arxiv_1905_05823.criticalCubicRHS`:
  left- and right-hand sides of Equation `(2.5)`.
- `Papers.arxiv_1905_05823.interiorBestResponse`, `Papers.arxiv_1905_05823.bestResponse1`,
  `Papers.arxiv_1905_05823.bestResponse2`: Cardano root `E₁°` and piecewise best-response
  functions `B₁`, `B₂` (Equation `(2.6)`).
- `Papers.arxiv_1905_05823.isBestResponseOn_bestResponse1`,
  `Papers.arxiv_1905_05823.isBestResponseOn_bestResponse2`: global best-response optimality on
  `[0, ∞)` in the sense of `GameTheory.IsBestResponseOn`.
- `Papers.arxiv_1905_05823.errata_line194_rightDerivativeNumerator_counterexample`: counterexample
  showing the omitted square on `θ₁` in `-3 * q * K * C * θ₁ * ε` on line 194 of `main.tex`.

## Source correspondence

- `main.tex` (arXiv:1905.05823), Section 2 (,
  , and surrounding prose, lines 163–257).

## Formalization Notes

In `main.tex` (line 194), the expansion of
`d U_{A₁}(E₁° + ε, \overline{E₂}) / dE₁` writes `-3 q K C \theta₁ \epsilon` in place of
`-3 q K C \theta₁^2 \epsilon`; the strict inequality `< 0` and relative/global maximum conclusion
remain valid, and `errata_line194_rightDerivativeNumerator_counterexample` exhibits an explicit
counterexample to the printed intermediate equality.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1905_05823

/-! ### 1. Critical cubic equation (2.5) and first-order stationarity -/

/-- Left-hand side `f₁(E₁) = E₁^3 + 3 E₁^2 β + (3 β^2 + r^2 P / (q C)) E₁` of Equation `(2.5)`. -/
@[expose] def criticalCubicLHS (r K q P C E₂ E₁ : ℝ) : ℝ :=
  E₁ ^ 3 + 3 * E₁ ^ 2 * effortBeta r K q E₂ +
    (3 * effortBeta r K q E₂ ^ 2 + profitabilityRatio r q P C) * E₁

/-- Definitional expansion of `criticalCubicLHS`. -/
theorem criticalCubicLHS_def (r K q P C E₂ : ℝ) :
    criticalCubicLHS r K q P C E₂ = fun E₁ ↦
      E₁ ^ 3 + 3 * E₁ ^ 2 * effortBeta r K q E₂ +
        (3 * effortBeta r K q E₂ ^ 2 + profitabilityRatio r q P C) * E₁ := rfl

/-- Pointwise evaluation of `criticalCubicLHS`. -/
@[simp, grind =]
theorem criticalCubicLHS_apply (r K q P C E₂ E₁ : ℝ) :
    criticalCubicLHS r K q P C E₂ E₁ =
      E₁ ^ 3 + 3 * E₁ ^ 2 * effortBeta r K q E₂ +
        (3 * effortBeta r K q E₂ ^ 2 + profitabilityRatio r q P C) * E₁ := rfl

/-- Right-hand side `f₂ = (r^2 P / (q C)) β - β^3` of Equation `(2.5)`. -/
@[expose] def criticalCubicRHS (r K q P C E₂ : ℝ) : ℝ :=
  profitabilityRatio r q P C * effortBeta r K q E₂ - effortBeta r K q E₂ ^ 3

/-- Definitional expansion of `criticalCubicRHS`. -/
theorem criticalCubicRHS_def (r K q P C : ℝ) :
    criticalCubicRHS r K q P C = fun E₂ ↦
      profitabilityRatio r q P C * effortBeta r K q E₂ - effortBeta r K q E₂ ^ 3 := rfl

/-- Pointwise evaluation of `criticalCubicRHS`. -/
@[simp, grind =]
theorem criticalCubicRHS_apply (r K q P C E₂ : ℝ) :
    criticalCubicRHS r K q P C E₂ =
      profitabilityRatio r q P C * effortBeta r K q E₂ - effortBeta r K q E₂ ^ 3 := rfl

private lemma scaled_criticalCubic_identities {r K q P C : ℝ}
    (hq : q ≠ 0) (hK : K ≠ 0) (hC : C ≠ 0) (E₁ E₂ : ℝ) :
    q ^ 3 * K ^ 3 * C * criticalCubicLHS r K q P C E₂ E₁ =
        C * (q * K * (E₁ + effortBeta r K q E₂)) ^ 3 -
          C * q ^ 3 * K ^ 3 * effortBeta r K q E₂ ^ 3 +
          q ^ 2 * K ^ 3 * r ^ 2 * P * E₁ ∧
      q ^ 3 * K ^ 3 * C * criticalCubicRHS r K q P C E₂ =
        q * r ^ 2 * P * K ^ 2 * (r + q * K * E₂) -
          C * q ^ 3 * K ^ 3 * effortBeta r K q E₂ ^ 3 := by
  rw [criticalCubicLHS_apply, criticalCubicRHS_apply, profitabilityRatio_apply]
  refine ⟨?_, ?_⟩
  · field_simp [hq, hC]
    ring
  · rw [effortBeta_apply]
    field_simp [hq, hK, hC]

/-- Exact partial derivative `∂U_{A₁}/∂E₁(E₁, E₂)` when `r + q * (E₁ + E₂) * K ≠ 0`. -/
theorem hasDerivAt_player1Payoff {r K q P C E₁ E₂ : ℝ}
    (hden : r + q * (E₁ + E₂) * K ≠ 0) :
    HasDerivAt (fun x ↦ player1Payoff r K q P C x E₂)
      ((q * r ^ 2 * P * K ^ 2 * (r + q * (E₁ + E₂) * K) -
        2 * r ^ 2 * q ^ 2 * P * K ^ 3 * E₁) / (r + q * (E₁ + E₂) * K) ^ 3 - C) E₁ := by
  have hfun : (fun x ↦ player1Payoff r K q P C x E₂) =
      fun x ↦ (q * P * r ^ 2 * K ^ 2 * x) /
        ((r + q * (x + E₂) * K) * (r + q * (x + E₂) * K)) - C * x := by
    funext x
    rw [player1Payoff_eq_rational]
    ring
  rw [hfun]
  have hnum : HasDerivAt (fun x : ℝ ↦ q * P * r ^ 2 * K ^ 2 * x) (q * P * r ^ 2 * K ^ 2) E₁ := by
    simpa using (hasDerivAt_id E₁).const_mul (q * P * r ^ 2 * K ^ 2)
  have hlin : HasDerivAt (fun x : ℝ ↦ r + q * (x + E₂) * K) (q * K) E₁ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x + E₂) 1 E₁ := (hasDerivAt_id E₁).add_const E₂
    have h2 : HasDerivAt (fun x : ℝ ↦ q * (x + E₂) * K) (q * 1 * K) E₁ :=
      (h1.const_mul q).mul_const K
    simpa using h2.const_add r
  have hden2 : HasDerivAt (fun x : ℝ ↦ (r + q * (x + E₂) * K) * (r + q * (x + E₂) * K))
      ((q * K) * (r + q * (E₁ + E₂) * K) + (r + q * (E₁ + E₂) * K) * (q * K)) E₁ :=
    hlin.mul hlin
  have hquot := hnum.div hden2 (mul_ne_zero hden hden)
  have hcost : HasDerivAt (fun x : ℝ ↦ C * x) C E₁ := by
    simpa using (hasDerivAt_id E₁).const_mul C
  refine (hquot.sub hcost).congr_deriv ?_
  field_simp [hden]
  ring

/-- Stationarity `∂U_{A₁}/∂E₁(E₁, E₂) = 0` is equivalent to Equation `(2.5)`. -/
theorem deriv_player1Payoff_eq_zero_iff {r K q P C E₁ E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hC : 0 < C)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) :
    deriv (fun x ↦ player1Payoff r K q P C x E₂) E₁ = 0 ↔
      criticalCubicLHS r K q P C E₂ E₁ = criticalCubicRHS r K q P C E₂ := by
  have hden_eq : r + q * (E₁ + E₂) * K = q * K * (E₁ + effortBeta r K q E₂) :=
    denom_eq_mul_add_effortBeta hq.ne' hK.ne' E₁ E₂
  have hβ : 0 < effortBeta r K q E₂ := effortBeta_pos hr hK hq hE₂
  have hden : r + q * (E₁ + E₂) * K ≠ 0 := by rw [hden_eq]; positivity
  have ⟨hL, hR⟩ := scaled_criticalCubic_identities (r := r) (P := P) hq.ne' hK.ne' hC.ne' E₁ E₂
  have hshift : q * K * (E₁ + effortBeta r K q E₂) - q * K * E₁ = r + q * K * E₂ := by
    rw [effortBeta_apply]
    field_simp [hq.ne', hK.ne']
    ring
  rw [(hasDerivAt_player1Payoff (P := P) (C := C) hden).deriv, sub_eq_zero,
    div_eq_iff (pow_ne_zero 3 hden), hden_eq]
  have hqKC : q ^ 3 * K ^ 3 * C ≠ 0 := by positivity
  constructor
  · intro heq
    apply mul_left_cancel₀ hqKC
    rw [hL, hR, ← hshift]
    linarith [show q * r ^ 2 * P * K ^ 2 * (q * K * (E₁ + effortBeta r K q E₂) - q * K * E₁) -
        C * q ^ 3 * K ^ 3 * effortBeta r K q E₂ ^ 3 =
        (q * r ^ 2 * P * K ^ 2 * (q * K * (E₁ + effortBeta r K q E₂)) -
          2 * r ^ 2 * q ^ 2 * P * K ^ 3 * E₁) -
          C * q ^ 3 * K ^ 3 * effortBeta r K q E₂ ^ 3 +
          q ^ 2 * K ^ 3 * r ^ 2 * P * E₁ by ring]
  · intro hcub
    have hmul : q ^ 3 * K ^ 3 * C * criticalCubicLHS r K q P C E₂ E₁ =
        q ^ 3 * K ^ 3 * C * criticalCubicRHS r K q P C E₂ :=
      congrArg (fun z ↦ q ^ 3 * K ^ 3 * C * z) hcub
    rw [hL, hR, ← hshift] at hmul
    linarith [show q * r ^ 2 * P * K ^ 2 * (q * K * (E₁ + effortBeta r K q E₂) - q * K * E₁) -
        C * q ^ 3 * K ^ 3 * effortBeta r K q E₂ ^ 3 =
        (q * r ^ 2 * P * K ^ 2 * (q * K * (E₁ + effortBeta r K q E₂)) -
          2 * r ^ 2 * q ^ 2 * P * K ^ 3 * E₁) -
          C * q ^ 3 * K ^ 3 * effortBeta r K q E₂ ^ 3 +
          q ^ 2 * K ^ 3 * r ^ 2 * P * E₁ by ring]

/-! ### 2. Sign, monotonicity, and Cardano closed-form root `E₁°` -/

/-- Positivity of `criticalCubicRHS` when `0 ≤ E₂ < zeroProfitThreshold r K q P C`. -/
theorem criticalCubicRHS_pos_of_lt_threshold {r K q P C E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hE₂ : 0 ≤ E₂)
    (hE₂_lt : E₂ < zeroProfitThreshold r K q P C) :
    0 < criticalCubicRHS r K q P C E₂ := by
  set β := effortBeta r K q E₂
  have hβ : 0 < β := effortBeta_pos hr hK hq hE₂
  have hβ_lt : β < Real.sqrt (profitabilityRatio r q P C) :=
    (effortBeta_lt_sqrt_profitabilityRatio_iff hr hK hq).mpr hE₂_lt
  have hβ_sq_lt : β ^ 2 < profitabilityRatio r q P C := by
    have h1 : β ^ 2 < Real.sqrt (profitabilityRatio r q P C) ^ 2 := by nlinarith
    rcases le_total 0 (profitabilityRatio r q P C) with hM | hM
    · rwa [Real.sq_sqrt hM] at h1
    · rw [Real.sqrt_eq_zero_of_nonpos hM] at h1
      nlinarith [sq_nonneg β]
  rw [criticalCubicRHS_apply]
  have hfac :
      profitabilityRatio r q P C * β - β ^ 3 = β * (profitabilityRatio r q P C - β ^ 2) := by
    ring
  rw [hfac]
  exact mul_pos hβ (sub_pos.mpr hβ_sq_lt)

/-- The only real root of `criticalCubicLHS` is `E₁ = 0`. -/
theorem criticalCubicLHS_eq_zero_iff {r K q P C E₂ E₁ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C) (hE₂ : 0 ≤ E₂) :
    criticalCubicLHS r K q P C E₂ E₁ = 0 ↔ E₁ = 0 := by
  have hM : 0 < profitabilityRatio r q P C := by rw [profitabilityRatio_apply]; positivity
  set β := effortBeta r K q E₂
  set M := profitabilityRatio r q P C
  have hβ : 0 < β := effortBeta_pos hr hK hq hE₂
  rw [criticalCubicLHS_apply]
  have hfac : E₁ ^ 3 + 3 * E₁ ^ 2 * β + (3 * β ^ 2 + M) * E₁ =
      E₁ * ((E₁ + 3 / 2 * β) ^ 2 + (3 / 4 * β ^ 2 + M)) := by ring
  rw [hfac, mul_eq_zero]
  have hquad_pos : 0 < (E₁ + 3 / 2 * β) ^ 2 + (3 / 4 * β ^ 2 + M) := by positivity
  exact or_iff_left hquad_pos.ne'

/-- `criticalCubicLHS` is strictly increasing on all of `ℝ` (in particular on `(0, ∞)`). -/
theorem strictMono_criticalCubicLHS {r q P C : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C) (K E₂ : ℝ) :
    StrictMono (criticalCubicLHS r K q P C E₂) := by
  intro x y hxy
  have hM : 0 < profitabilityRatio r q P C := by rw [profitabilityRatio_apply]; positivity
  set β := effortBeta r K q E₂
  set M := profitabilityRatio r q P C
  rw [criticalCubicLHS_apply, criticalCubicLHS_apply]
  have hdiff :
      (y ^ 3 + 3 * y ^ 2 * β + (3 * β ^ 2 + M) * y) -
        (x ^ 3 + 3 * x ^ 2 * β + (3 * β ^ 2 + M) * x) =
      (y - x) * (((x + β) + (y + β) / 2) ^ 2 + 3 / 4 * (y + β) ^ 2 + M) := by ring
  have hpos : 0 < (y - x) * (((x + β) + (y + β) / 2) ^ 2 + 3 / 4 * (y + β) ^ 2 + M) := by
    have h1 : 0 < y - x := sub_pos.mpr hxy
    have h2 : 0 < ((x + β) + (y + β) / 2) ^ 2 + 3 / 4 * (y + β) ^ 2 + M := by positivity
    exact mul_pos h1 h2
  linarith

/-- Cardano closed-form interior candidate `E₁°` solving Equation `(2.5)`. -/
@[expose] def interiorBestResponse (r K q P C E₂ : ℝ) : ℝ :=
  Real.cardanoRoot (profitabilityRatio r q P C)
      (-2 * (profitabilityRatio r q P C * effortBeta r K q E₂)) -
    effortBeta r K q E₂

/-- Definitional expansion of `interiorBestResponse`. -/
theorem interiorBestResponse_def (r K q P C : ℝ) :
    interiorBestResponse r K q P C = fun E₂ ↦
      Real.cardanoRoot (profitabilityRatio r q P C)
          (-2 * (profitabilityRatio r q P C * effortBeta r K q E₂)) -
        effortBeta r K q E₂ := rfl

/-- Pointwise evaluation of `interiorBestResponse`. -/
@[simp, grind =]
theorem interiorBestResponse_apply (r K q P C E₂ : ℝ) :
    interiorBestResponse r K q P C E₂ =
      Real.cardanoRoot (profitabilityRatio r q P C)
          (-2 * (profitabilityRatio r q P C * effortBeta r K q E₂)) -
        effortBeta r K q E₂ := rfl

/-- Explicit signed-cube-root representation of `interiorBestResponse` matching line 229 of
`main.tex`. -/
theorem interiorBestResponse_eq_signedCbrt (r K q P C E₂ : ℝ) :
    interiorBestResponse r K q P C E₂ =
      Real.signedCbrt
          (profitabilityRatio r q P C *
            (effortBeta r K q E₂ +
              Real.sqrt (effortBeta r K q E₂ ^ 2 + profitabilityRatio r q P C / 27))) +
        Real.signedCbrt
          (profitabilityRatio r q P C *
            (effortBeta r K q E₂ -
              Real.sqrt (effortBeta r K q E₂ ^ 2 + profitabilityRatio r q P C / 27))) -
        effortBeta r K q E₂ := by
  set M := profitabilityRatio r q P C
  set β := effortBeta r K q E₂
  rw [interiorBestResponse_apply, Real.cardanoRoot_def, Real.depressedCubicRadicand_def]
  have hrad : (-2 * (M * β)) ^ 2 / 4 + M ^ 3 / 27 = M ^ 2 * (β ^ 2 + M / 27) := by ring
  rw [hrad, Real.sqrt_mul (sq_nonneg M)]
  by_cases hM : 0 ≤ M
  · rw [Real.sqrt_sq hM]
    dsimp [M, β]
    congr 2 <;> ring
  · push Not at hM
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hM]
    dsimp [M, β]
    have h1 :
        -(-2 * (profitabilityRatio r q P C * effortBeta r K q E₂)) / 2 +
          -profitabilityRatio r q P C *
            Real.sqrt (effortBeta r K q E₂ ^ 2 + profitabilityRatio r q P C / 27) =
        profitabilityRatio r q P C *
          (effortBeta r K q E₂ -
            Real.sqrt (effortBeta r K q E₂ ^ 2 + profitabilityRatio r q P C / 27)) := by ring
    have h2 :
        -(-2 * (profitabilityRatio r q P C * effortBeta r K q E₂)) / 2 -
          -profitabilityRatio r q P C *
            Real.sqrt (effortBeta r K q E₂ ^ 2 + profitabilityRatio r q P C / 27) =
        profitabilityRatio r q P C *
          (effortBeta r K q E₂ +
            Real.sqrt (effortBeta r K q E₂ ^ 2 + profitabilityRatio r q P C / 27)) := by ring
    dsimp [M, β] at h1 h2 ⊢
    rw [h1, h2]
    ring

/-- Unique real solution of the critical cubic `(2.5)` via `Real.cardanoRoot`. -/
theorem criticalCubic_eq_iff_eq_interiorBestResponse {r K q P C E₂ E₁ : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C) :
    criticalCubicLHS r K q P C E₂ E₁ = criticalCubicRHS r K q P C E₂ ↔
      E₁ = interiorBestResponse r K q P C E₂ := by
  have hM : 0 < profitabilityRatio r q P C := by rw [profitabilityRatio_apply]; positivity
  set M := profitabilityRatio r q P C
  set β := effortBeta r K q E₂
  rw [criticalCubicLHS_apply, criticalCubicRHS_apply, interiorBestResponse_apply]
  have hdep :
      (E₁ ^ 3 + 3 * E₁ ^ 2 * β + (3 * β ^ 2 + M) * E₁ = M * β - β ^ 3) ↔
        Real.depressedCubic M (-2 * (M * β)) (E₁ + β) = 0 := by
    rw [Real.depressedCubic_def]
    constructor <;> intro h <;> linarith [show
      (E₁ + β) ^ 3 + M * (E₁ + β) + -2 * (M * β) =
        (E₁ ^ 3 + 3 * E₁ ^ 2 * β + (3 * β ^ 2 + M) * E₁) - (M * β - β ^ 3) by ring]
  rw [hdep, Real.depressedCubic_eq_zero_iff_eq_cardanoRoot hM.le]
  constructor <;> intro h <;> linarith

/-- `interiorBestResponse r K q P C E₂` solves the critical cubic `(2.5)`. -/
theorem criticalCubicLHS_interiorBestResponse {r K q P C E₂ : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C) :
    criticalCubicLHS r K q P C E₂ (interiorBestResponse r K q P C E₂) =
      criticalCubicRHS r K q P C E₂ :=
  (criticalCubic_eq_iff_eq_interiorBestResponse hr hq hP hC).mpr rfl

/-- `interiorBestResponse` is strictly positive if and only if
`E₂ < zeroProfitThreshold r K q P C`. -/
theorem interiorBestResponse_pos_iff {r K q P C E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C) (hE₂ : 0 ≤ E₂) :
    0 < interiorBestResponse r K q P C E₂ ↔ E₂ < zeroProfitThreshold r K q P C := by
  have hmono := strictMono_criticalCubicLHS (K := K) (E₂ := E₂) hr hq hP hC
  have h0 : criticalCubicLHS r K q P C E₂ 0 = 0 := by simp
  have heq := criticalCubicLHS_interiorBestResponse (K := K) (E₂ := E₂) hr hq hP hC
  constructor
  · intro hpos
    have hRHS_pos : 0 < criticalCubicRHS r K q P C E₂ := by
      rw [← heq, ← h0]
      exact hmono hpos
    set β := effortBeta r K q E₂
    set M := profitabilityRatio r q P C
    have hβ : 0 < β := effortBeta_pos hr hK hq hE₂
    rw [criticalCubicRHS_apply] at hRHS_pos
    have hfac : 0 < β * (M - β ^ 2) := by
      linarith [show M * β - β ^ 3 = β * (M - β ^ 2) by ring]
    have hβ_sq_lt : β ^ 2 < M := sub_pos.mp ((mul_pos_iff_of_pos_left hβ).mp hfac)
    have hβ_lt : β < Real.sqrt M := by
      rw [← Real.sqrt_sq hβ.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg β) hβ_sq_lt
    exact (effortBeta_lt_sqrt_profitabilityRatio_iff hr hK hq).mp hβ_lt
  · intro hlt
    have hRHS_pos : 0 < criticalCubicRHS r K q P C E₂ :=
      criticalCubicRHS_pos_of_lt_threshold hr hK hq hE₂ hlt
    by_contra hle
    push Not at hle
    have hLHS_le : criticalCubicLHS r K q P C E₂ (interiorBestResponse r K q P C E₂) ≤ 0 := by
      rw [← h0]
      exact hmono.monotone hle
    linarith

/-- Whenever `0 ≤ E₂ < zeroProfitThreshold`, `interiorBestResponse r K q P C E₂` also stays
strictly below `zeroProfitThreshold r K q P C`. -/
theorem interiorBestResponse_lt_zeroProfitThreshold {r K q P C E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    (hE₂ : 0 ≤ E₂) (hE₂_lt : E₂ < zeroProfitThreshold r K q P C) :
    interiorBestResponse r K q P C E₂ < zeroProfitThreshold r K q P C := by
  have hM : 0 < profitabilityRatio r q P C := by rw [profitabilityRatio_apply]; positivity
  set M := profitabilityRatio r q P C
  set β := effortBeta r K q E₂
  set y := Real.cardanoRoot M (-2 * (M * β))
  have hβ : 0 < β := effortBeta_pos hr hK hq hE₂
  have hβ_lt : β < Real.sqrt M := (effortBeta_lt_sqrt_profitabilityRatio_iff hr hK hq).mpr hE₂_lt
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hy_eq : y ^ 3 + M * y = 2 * M * β := by
    have hdisc : Real.depressedCubicDiscriminant M (-2 * (M * β)) ≤ 0 := by
      rw [Real.depressedCubicDiscriminant_def]
      exact neg_nonpos.mpr (by positivity)
    have h0 := Real.depressedCubic_cardanoRoot hdisc
    rw [Real.depressedCubic_def] at h0
    linarith
  have hy_lt_sqrt : y < Real.sqrt M := by
    by_contra hge
    push Not at hge
    have hy_pos : 0 < y := hsqrt_pos.trans_le hge
    have hpow : Real.sqrt M ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hsqrt_pos.le hge 3
    have h1 : Real.sqrt M ^ 3 + M * Real.sqrt M ≤ y ^ 3 + M * y := by nlinarith
    have h2 : Real.sqrt M ^ 3 + M * Real.sqrt M = 2 * M * Real.sqrt M := by
      have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
      calc
        Real.sqrt M ^ 3 + M * Real.sqrt M = Real.sqrt M ^ 2 * Real.sqrt M + M * Real.sqrt M := by
          ring
        _ = M * Real.sqrt M + M * Real.sqrt M := by rw [hsq]
        _ = 2 * M * Real.sqrt M := by ring
    nlinarith
  have hy_sum : interiorBestResponse r K q P C E₂ + effortBeta r K q E₂ = y := by
    dsimp [y, β, M]
    exact sub_add_cancel _ _
  rw [← effortBeta_lt_sqrt_profitabilityRatio_iff hr hK hq, effortBeta_apply]
  have hβ_exp : effortBeta r K q E₂ = r / (q * K) + E₂ := effortBeta_apply r K q E₂
  linarith

/-! ### 3. First-derivative test, line 194 erratum, and global best responses (2.6) -/

private lemma stationary_theta_cube {r K q P C E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C) :
    let E₁ := interiorBestResponse r K q P C E₂
    let θ₁ := q * K * E₁ + (r + q * K * E₂)
    C * θ₁ ^ 3 = q * r ^ 2 * P * K ^ 2 * (r + q * K * E₂) -
      q ^ 2 * r ^ 2 * P * K ^ 3 * E₁ := by
  intro E₁ θ₁
  have hθ₁_eq : θ₁ = q * K * (E₁ + effortBeta r K q E₂) := by
    dsimp [θ₁]
    field_simp [hq.ne', hK.ne']
  have hcub := criticalCubicLHS_interiorBestResponse (K := K) (E₂ := E₂) hr hq hP hC
  have ⟨hL, hR⟩ := scaled_criticalCubic_identities (r := r) (P := P) hq.ne' hK.ne' hC.ne' E₁ E₂
  have hmul : q ^ 3 * K ^ 3 * C * criticalCubicLHS r K q P C E₂ E₁ =
      q ^ 3 * K ^ 3 * C * criticalCubicRHS r K q P C E₂ :=
    congrArg (fun z ↦ q ^ 3 * K ^ 3 * C * z) hcub
  rw [hL, hR, ← hθ₁_eq] at hmul
  linarith

/-- Exact derivative identity at `E₁° + ε` (correcting the missing exponent on `θ₁` in line 194
of `main.tex`) and strict negativity for all `ε > 0`. -/
theorem deriv_player1Payoff_add_pos {r K q P C E₂ ε : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    (hE₂ : 0 ≤ E₂) (hε : 0 < ε) :
    let E₁ := interiorBestResponse r K q P C E₂
    let θ₁ := q * K * E₁ + (r + q * K * E₂)
    deriv (fun x ↦ player1Payoff r K q P C x E₂) (E₁ + ε) =
        (-C * q ^ 3 * K ^ 3 * ε ^ 3 - 3 * q * K * C * θ₁ ^ 2 * ε -
            3 * q ^ 2 * K ^ 2 * C * θ₁ * ε ^ 2 - q ^ 2 * r ^ 2 * K ^ 3 * P * ε) /
          (q * K * (E₁ + ε) + (r + q * K * E₂)) ^ 3 ∧
      deriv (fun x ↦ player1Payoff r K q P C x E₂) (E₁ + ε) < 0 := by
  intro E₁ θ₁
  have hβ : 0 < effortBeta r K q E₂ := effortBeta_pos hr hK hq hE₂
  have hstat := stationary_theta_cube (E₂ := E₂) hr hK hq hP hC
  dsimp only at hstat
  have hy_pos : 0 < E₁ + effortBeta r K q E₂ := by
    have hM : 0 < profitabilityRatio r q P C := by rw [profitabilityRatio_apply]; positivity
    have hdisc : Real.depressedCubicDiscriminant (profitabilityRatio r q P C)
        (-2 * (profitabilityRatio r q P C * effortBeta r K q E₂)) ≤ 0 := by
      rw [Real.depressedCubicDiscriminant_def]
      exact neg_nonpos.mpr (by positivity)
    have h0 := Real.depressedCubic_cardanoRoot hdisc
    rw [Real.depressedCubic_def] at h0
    set y := Real.cardanoRoot (profitabilityRatio r q P C)
      (-2 * (profitabilityRatio r q P C * effortBeta r K q E₂))
    have hy_gt : 0 < y := by
      by_contra hy_le
      push Not at hy_le
      have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
      have hy3 : y ^ 3 ≤ 0 := by nlinarith
      have hMy : profitabilityRatio r q P C * y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hM.le hy_le
      have hpos : 0 < profitabilityRatio r q P C * effortBeta r K q E₂ := by positivity
      linarith
    have hsum : E₁ + effortBeta r K q E₂ = y := by
      dsimp [E₁, y]
      exact sub_add_cancel _ _
    linarith
  have hθ₁_eq : θ₁ = q * K * (E₁ + effortBeta r K q E₂) := by
    dsimp [θ₁]
    field_simp [hq.ne', hK.ne']
  have hθ₁_pos : 0 < θ₁ := by rw [hθ₁_eq]; positivity
  have hden_eq : r + q * ((E₁ + ε) + E₂) * K = q * K * (E₁ + ε) + (r + q * K * E₂) := by ring
  have hshift : q * K * (E₁ + ε) + (r + q * K * E₂) = θ₁ + q * K * ε := by dsimp [θ₁]; ring
  have hden_pos : 0 < r + q * ((E₁ + ε) + E₂) * K := by
    rw [hden_eq, hshift]
    positivity
  have hderiv : deriv (fun x ↦ player1Payoff r K q P C x E₂) (E₁ + ε) =
      (-C * q ^ 3 * K ^ 3 * ε ^ 3 - 3 * q * K * C * θ₁ ^ 2 * ε -
          3 * q ^ 2 * K ^ 2 * C * θ₁ * ε ^ 2 - q ^ 2 * r ^ 2 * K ^ 3 * P * ε) /
        (q * K * (E₁ + ε) + (r + q * K * E₂)) ^ 3 := by
    rw [(hasDerivAt_player1Payoff (P := P) (C := C) hden_pos.ne').deriv, hden_eq, hshift]
    have hcomm : (θ₁ + q * K * ε) ^ 3 * C = C * (θ₁ + q * K * ε) ^ 3 := mul_comm _ _
    have hnum_id :
        q * r ^ 2 * P * K ^ 2 * (θ₁ + q * K * ε) -
          2 * r ^ 2 * q ^ 2 * P * K ^ 3 * (E₁ + ε) - C * (θ₁ + q * K * ε) ^ 3 =
        (-C * q ^ 3 * K ^ 3 * ε ^ 3 - 3 * q * K * C * θ₁ ^ 2 * ε -
            3 * q ^ 2 * K ^ 2 * C * θ₁ * ε ^ 2 - q ^ 2 * r ^ 2 * K ^ 3 * P * ε) +
          (q * r ^ 2 * P * K ^ 2 * (r + q * K * E₂) - q ^ 2 * r ^ 2 * P * K ^ 3 * E₁ -
            C * θ₁ ^ 3) := by
      dsimp [θ₁]
      ring
    have hden_ne : (θ₁ + q * K * ε) ^ 3 ≠ 0 := by positivity
    rw [div_sub' hden_ne, hcomm, hnum_id, hstat, ← hshift]
    ring
  refine ⟨hderiv, ?_⟩
  rw [hderiv, div_neg_iff]
  right
  refine ⟨?_, by rw [← hden_eq]; exact pow_pos hden_pos 3⟩
  have t1 : 0 < C * q ^ 3 * K ^ 3 * ε ^ 3 := by positivity
  have t2 : 0 < 3 * q * K * C * θ₁ ^ 2 * ε := by positivity
  have t3 : 0 < 3 * q ^ 2 * K ^ 2 * C * θ₁ * ε ^ 2 := by positivity
  have t4 : 0 < q ^ 2 * r ^ 2 * K ^ 3 * P * ε := by positivity
  linarith

/-- Exact derivative identity at `E₁° - ε` (matching line 198 of `main.tex`) and strict
positivity whenever `0 < ε` and `q * K * (E₁° - ε) + (r + q * K * E₂) > 0`. -/
theorem deriv_player1Payoff_sub_pos {r K q P C E₂ ε : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    (hE₂ : 0 ≤ E₂) (hε : 0 < ε)
    (hdom : 0 < q * K * (interiorBestResponse r K q P C E₂ - ε) + (r + q * K * E₂)) :
    let E₁ := interiorBestResponse r K q P C E₂
    let θ₁ := q * K * E₁ + (r + q * K * E₂)
    deriv (fun x ↦ player1Payoff r K q P C x E₂) (E₁ - ε) =
        (C * q ^ 3 * K ^ 3 * ε ^ 3 +
            3 * q * K * C * θ₁ * ε * (q * K * (E₁ - ε) + (r + q * K * E₂)) +
            q ^ 2 * r ^ 2 * K ^ 3 * P * ε) /
          (q * K * (E₁ - ε) + (r + q * K * E₂)) ^ 3 ∧
      0 < deriv (fun x ↦ player1Payoff r K q P C x E₂) (E₁ - ε) := by
  intro E₁ θ₁
  have hβ : 0 < effortBeta r K q E₂ := effortBeta_pos hr hK hq hE₂
  have hstat := stationary_theta_cube (E₂ := E₂) hr hK hq hP hC
  dsimp only at hstat
  have hden_eq : r + q * ((E₁ - ε) + E₂) * K = q * K * (E₁ - ε) + (r + q * K * E₂) := by ring
  have hden_pos : 0 < r + q * ((E₁ - ε) + E₂) * K := by rw [hden_eq]; exact hdom
  have hθ₁_pos : 0 < θ₁ := by
    have : θ₁ = (q * K * (E₁ - ε) + (r + q * K * E₂)) + q * K * ε := by dsimp [θ₁]; ring
    linarith [show 0 < q * K * ε by positivity]
  have hshift : q * K * (E₁ - ε) + (r + q * K * E₂) = θ₁ - q * K * ε := by dsimp [θ₁]; ring
  have hderiv : deriv (fun x ↦ player1Payoff r K q P C x E₂) (E₁ - ε) =
      (C * q ^ 3 * K ^ 3 * ε ^ 3 +
          3 * q * K * C * θ₁ * ε * (q * K * (E₁ - ε) + (r + q * K * E₂)) +
          q ^ 2 * r ^ 2 * K ^ 3 * P * ε) /
        (q * K * (E₁ - ε) + (r + q * K * E₂)) ^ 3 := by
    rw [(hasDerivAt_player1Payoff (P := P) (C := C) hden_pos.ne').deriv, hden_eq, hshift]
    have hcomm : (θ₁ - q * K * ε) ^ 3 * C = C * (θ₁ - q * K * ε) ^ 3 := mul_comm _ _
    have hnum_id :
        q * r ^ 2 * P * K ^ 2 * (θ₁ - q * K * ε) -
          2 * r ^ 2 * q ^ 2 * P * K ^ 3 * (E₁ - ε) - C * (θ₁ - q * K * ε) ^ 3 =
        (C * q ^ 3 * K ^ 3 * ε ^ 3 + 3 * q * K * C * θ₁ * ε * (θ₁ - q * K * ε) +
            q ^ 2 * r ^ 2 * K ^ 3 * P * ε) +
          (q * r ^ 2 * P * K ^ 2 * (r + q * K * E₂) - q ^ 2 * r ^ 2 * P * K ^ 3 * E₁ -
            C * θ₁ ^ 3) := by
      dsimp [θ₁]
      ring
    have hden_ne : (θ₁ - q * K * ε) ^ 3 ≠ 0 := by rw [← hshift]; exact pow_ne_zero 3 hdom.ne'
    rw [div_sub' hden_ne, hcomm, hnum_id, hstat, ← hshift]
    ring
  refine ⟨hderiv, ?_⟩
  rw [hderiv]
  apply div_pos _ (pow_pos hdom 3)
  have t1 : 0 < C * q ^ 3 * K ^ 3 * ε ^ 3 := by positivity
  have t2 : 0 < 3 * q * K * C * θ₁ * ε * (q * K * (E₁ - ε) + (r + q * K * E₂)) := by positivity
  have t3 : 0 < q ^ 2 * r ^ 2 * K ^ 3 * P * ε := by positivity
  linarith

/-- Counterexample showing that the printed numerator on line 194 of `main.tex`
(`-3 * q * K * C * θ₁ * ε` instead of `-3 * q * K * C * θ₁^2 * ε`) differs from the true
derivative `deriv (fun x ↦ player1Payoff r K q P C x E₂) (E₁° + ε)` when `θ₁ ≠ 1`. -/
theorem errata_line194_rightDerivativeNumerator_counterexample :
    ∃ (r K q P C E₂ ε : ℝ), 0 < r ∧ 0 < K ∧ 0 < q ∧ 0 < P ∧ 0 < C ∧ 0 ≤ E₂ ∧ 0 < ε ∧
      let E₁ := interiorBestResponse r K q P C E₂
      let θ₁ := q * K * E₁ + (r + q * K * E₂)
      deriv (fun x ↦ player1Payoff r K q P C x E₂) (E₁ + ε) ≠
        (-C * q ^ 3 * K ^ 3 * ε ^ 3 - 3 * q * K * C * θ₁ * ε -
            3 * q ^ 2 * K ^ 2 * C * θ₁ * ε ^ 2 - q ^ 2 * r ^ 2 * K ^ 3 * P * ε) /
          (q * K * (E₁ + ε) + (r + q * K * E₂)) ^ 3 := by
  refine ⟨1, Real.sqrt 27, 1 / Real.sqrt 27, 1, 1 / Real.sqrt 27, 1, 1,
    by norm_num, Real.sqrt_pos.mpr (by norm_num),
    one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num)),
    by norm_num, one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num)),
    by norm_num, by norm_num, ?_⟩
  dsimp only
  have h1 := (deriv_player1Payoff_add_pos (r := 1) (K := Real.sqrt 27) (q := 1 / Real.sqrt 27)
    (P := 1) (C := 1 / Real.sqrt 27) (E₂ := 1) (ε := 1)
    (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    (by norm_num) (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    (by norm_num) (by norm_num)).1
  rw [h1]
  have hsq : Real.sqrt 27 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hM : profitabilityRatio 1 (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27) = 27 := by
    rw [profitabilityRatio_apply]
    field_simp [hsq]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27)]
  have hβ : effortBeta 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 = 2 := by
    rw [effortBeta_apply]
    field_simp [hsq]
    ring
  have hE₁ :
      interiorBestResponse 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27) 1 = 1 := by
    rw [interiorBestResponse_apply, hM, hβ]
    have hcard : Real.cardanoRoot 27 (-2 * (27 * 2)) = 3 :=
      ((Real.depressedCubic_eq_zero_iff_eq_cardanoRoot (by norm_num : (0 : ℝ) ≤ 27)
        (-2 * (27 * 2)) 3).mp (by rw [Real.depressedCubic_def]; norm_num)).symm
    rw [hcard]
    norm_num
  rw [hE₁]
  have hθ₁ :
      1 / Real.sqrt 27 * Real.sqrt 27 * 1 + (1 + 1 / Real.sqrt 27 * Real.sqrt 27 * 1) = 3 := by
    field_simp [hsq]
    ring
  rw [hθ₁]
  intro hcontra
  have hden_ne : (1 / Real.sqrt 27 * Real.sqrt 27 * (1 + 1) +
      (1 + 1 / Real.sqrt 27 * Real.sqrt 27 * 1)) ^ 3 ≠ 0 := by
    have : 1 / Real.sqrt 27 * Real.sqrt 27 * (1 + 1) +
        (1 + 1 / Real.sqrt 27 * Real.sqrt 27 * 1) = 4 := by
      field_simp [hsq]; ring
    rw [this]
    norm_num
  have hnum_eq := mul_right_cancel₀ (inv_ne_zero hden_ne) hcontra
  have hq_ne : (1 / Real.sqrt 27) ≠ 0 := one_div_ne_zero hsq
  have hcancel : (1 / Real.sqrt 27) * (3 ^ 2 - 3) = 0 := by
    have : 3 * (1 / Real.sqrt 27) * Real.sqrt 27 * (1 / Real.sqrt 27) * 3 ^ 2 * 1 =
        3 * (1 / Real.sqrt 27) * Real.sqrt 27 * (1 / Real.sqrt 27) * 3 * 1 := by linarith
    have hsimp : (1 / Real.sqrt 27) * Real.sqrt 27 = 1 := one_div_mul_cancel hsq
    nlinarith
  rcases mul_eq_zero.mp hcancel with h0 | h0
  · exact hq_ne h0
  · norm_num at h0

/-- Best-response function `B₁(E₂)` of company `A₁` (Equation `(2.6)`). -/
@[expose] def bestResponse1 (r K q P C E₂ : ℝ) : ℝ :=
  if E₂ < zeroProfitThreshold r K q P C then interiorBestResponse r K q P C E₂ else 0

/-- Definitional expansion of `bestResponse1`. -/
theorem bestResponse1_def (r K q P C : ℝ) :
    bestResponse1 r K q P C = fun E₂ ↦
      if E₂ < zeroProfitThreshold r K q P C then interiorBestResponse r K q P C E₂ else 0 := rfl

/-- Pointwise evaluation of `bestResponse1`. -/
@[simp, grind =]
theorem bestResponse1_apply (r K q P C E₂ : ℝ) :
    bestResponse1 r K q P C E₂ =
      if E₂ < zeroProfitThreshold r K q P C then interiorBestResponse r K q P C E₂ else 0 := rfl

/-- Best-response function `B₂(E₁)` of company `A₂` (lines 247–251 of `main.tex`). -/
@[expose] def bestResponse2 (r K q P C E₁ : ℝ) : ℝ :=
  if E₁ < zeroProfitThreshold r K q P C then interiorBestResponse r K q P C E₁ else 0

/-- Definitional expansion of `bestResponse2`. -/
theorem bestResponse2_def (r K q P C : ℝ) :
    bestResponse2 r K q P C = fun E₁ ↦
      if E₁ < zeroProfitThreshold r K q P C then interiorBestResponse r K q P C E₁ else 0 := rfl

/-- Pointwise evaluation of `bestResponse2`. -/
@[simp, grind =]
theorem bestResponse2_apply (r K q P C E₁ : ℝ) :
    bestResponse2 r K q P C E₁ =
      if E₁ < zeroProfitThreshold r K q P C then interiorBestResponse r K q P C E₁ else 0 := rfl

/-- `bestResponse1 r K q P C E₂` is always nonnegative (`∈ effortDomain`). -/
theorem bestResponse1_nonneg {r K q P C E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C) (hE₂ : 0 ≤ E₂) :
    0 ≤ bestResponse1 r K q P C E₂ := by
  rw [bestResponse1_apply]
  split_ifs with hlt
  · exact ((interiorBestResponse_pos_iff hr hK hq hP hC hE₂).mpr hlt).le
  · exact le_rfl

/-- `bestResponse2 r K q P C E₁` is always nonnegative (`∈ effortDomain`). -/
theorem bestResponse2_nonneg {r K q P C E₁ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C) (hE₁ : 0 ≤ E₁) :
    0 ≤ bestResponse2 r K q P C E₁ :=
  bestResponse1_nonneg hr hK hq hP hC hE₁

/-- Global optimality of `bestResponse1 r K q P C E₂` over all `E₁ ≥ 0`. -/
theorem player1Payoff_le_bestResponse1 {r K q P C E₁ E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) :
    player1Payoff r K q P C E₁ E₂ ≤
      player1Payoff r K q P C (bestResponse1 r K q P C E₂) E₂ := by
  rw [bestResponse1_apply]
  split_ifs with hlt
  · set E₁' := interiorBestResponse r K q P C E₂
    have hE₁'_pos : 0 < E₁' := (interiorBestResponse_pos_iff hr hK hq hP hC hE₂).mpr hlt
    have hdiff_all : ∀ x : ℝ, 0 ≤ x →
        DifferentiableAt ℝ (fun z ↦ player1Payoff r K q P C z E₂) x := by
      intro x hx
      have hden_eq : r + q * (x + E₂) * K = q * K * (x + effortBeta r K q E₂) :=
        denom_eq_mul_add_effortBeta hq.ne' hK.ne' x E₂
      have hβ : 0 < effortBeta r K q E₂ := effortBeta_pos hr hK hq hE₂
      have hden : r + q * (x + E₂) * K ≠ 0 := by rw [hden_eq]; positivity
      exact (hasDerivAt_player1Payoff (P := P) (C := C) hden).differentiableAt
    rcases lt_trichotomy E₁ E₁' with hlt1 | rfl | hgt1
    · have hmono : MonotoneOn (fun z ↦ player1Payoff r K q P C z E₂) (Icc E₁ E₁') := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc E₁ E₁') ?_ ?_ ?_
        · intro x hx
          exact (hdiff_all x (hE₁.trans hx.1)).continuousAt.continuousWithinAt
        · rw [interior_Icc]
          intro x hx
          exact (hdiff_all x (hE₁.trans hx.1.le)).differentiableWithinAt
        · rw [interior_Icc]
          intro x hx
          set ε := E₁' - x
          have hε : 0 < ε := sub_pos.mpr hx.2
          have hx_eq : x = E₁' - ε := by dsimp [ε]; ring
          have hx_nonneg : 0 ≤ x := hE₁.trans hx.1.le
          have hdom : 0 < q * K * (E₁' - ε) + (r + q * K * E₂) := by
            rw [← hx_eq]
            positivity
          rw [hx_eq]
          exact (deriv_player1Payoff_sub_pos hr hK hq hP hC hE₂ hε hdom).2.le
      exact hmono ⟨le_rfl, hlt1.le⟩ ⟨hlt1.le, le_rfl⟩ hlt1.le
    · exact le_rfl
    · have hanti : AntitoneOn (fun z ↦ player1Payoff r K q P C z E₂) (Icc E₁' E₁) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc E₁' E₁) ?_ ?_ ?_
        · intro x hx
          exact (hdiff_all x (hE₁'_pos.le.trans hx.1)).continuousAt.continuousWithinAt
        · rw [interior_Icc]
          intro x hx
          exact (hdiff_all x (hE₁'_pos.le.trans hx.1.le)).differentiableWithinAt
        · rw [interior_Icc]
          intro x hx
          set ε := x - E₁'
          have hε : 0 < ε := sub_pos.mpr hx.1
          have hx_eq : x = E₁' + ε := by dsimp [ε]; ring
          rw [hx_eq]
          exact (deriv_player1Payoff_add_pos hr hK hq hP hC hE₂ hε).2.le
      exact hanti ⟨le_rfl, hgt1.le⟩ ⟨hgt1.le, le_rfl⟩ hgt1.le
  · push Not at hlt
    rcases eq_or_lt_of_le hE₁ with rfl | hE₁_pos
    · exact le_rfl
    · have hneg := player1Payoff_neg_of_ge_zeroProfitThreshold hr hK hq hP hC hE₁_pos hlt
      have hzero : player1Payoff r K q P C 0 E₂ = 0 := by simp
      linarith

/-- Global optimality of `bestResponse2 r K q P C E₁` over all `E₂ ≥ 0`. -/
theorem player2Payoff_le_bestResponse2 {r K q P C E₁ E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) :
    player2Payoff r K q P C E₁ E₂ ≤
      player2Payoff r K q P C E₁ (bestResponse2 r K q P C E₁) := by
  rw [player2Payoff_eq_swap, player2Payoff_eq_swap]
  exact player1Payoff_le_bestResponse1 hr hK hq hP hC hE₂ hE₁

/-- `bestResponse1 r K q P C (E 1)` is a constrained best response for player 0 on `[0, ∞)`
in the sense of `GameTheory.IsBestResponseOn`. -/
theorem isBestResponseOn_bestResponse1 {r K q P C : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    {E : Fin 2 → ℝ} (hE₁ : 0 ≤ E 1) :
    GameTheory.IsBestResponseOn playerStrategySets (fishingPayoff r K q P C) 0 E
      (bestResponse1 r K q P C (E 1)) := by
  rw [GameTheory.isBestResponseOn_iff]
  refine ⟨bestResponse1_nonneg hr hK hq hP hC hE₁, fun z hz ↦ ?_⟩
  simp only [fishingPayoff_zero, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  exact player1Payoff_le_bestResponse1 hr hK hq hP hC hz hE₁

/-- `bestResponse2 r K q P C (E 0)` is a constrained best response for player 1 on `[0, ∞)`
in the sense of `GameTheory.IsBestResponseOn`. -/
theorem isBestResponseOn_bestResponse2 {r K q P C : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    {E : Fin 2 → ℝ} (hE₀ : 0 ≤ E 0) :
    GameTheory.IsBestResponseOn playerStrategySets (fishingPayoff r K q P C) 1 E
      (bestResponse2 r K q P C (E 0)) := by
  rw [GameTheory.isBestResponseOn_iff]
  refine ⟨bestResponse2_nonneg hr hK hq hP hC hE₀, fun z hz ↦ ?_⟩
  simp only [fishingPayoff_one, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  exact player2Payoff_le_bestResponse2 hr hK hq hP hC hE₀ hz

end Papers.arxiv_1905_05823

end
