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

public import Papers.arxiv_1905_05823.PopulationODE

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Player Static Harvesting Game, Payoffs, and Zero-Profit Threshold

Formalizes the two-company static game at equilibrium, effort-proportional harvest shares, player
payoffs `U_{A₁}`, `U_{A₂}`, and the zero-profit threshold (Equation `(2.4)`) from Section 2 of
`arXiv:1905.05823`.

## Main declarations

- `Papers.arxiv_1905_05823.effortDomain`, `Papers.arxiv_1905_05823.playerStrategySets`:
  nonnegative effort strategy domains `[0, ∞)` for companies `A₁` and `A₂`.
- `Papers.arxiv_1905_05823.player1Harvest`, `Papers.arxiv_1905_05823.player2Harvest`:
  effort-proportional equilibrium harvests `H₁`, `H₂`.
- `Papers.arxiv_1905_05823.player1Payoff`, `Papers.arxiv_1905_05823.player2Payoff`,
  `Papers.arxiv_1905_05823.fishingPayoff`: payoffs `U_{A₁}`, `U_{A₂}` and the two-player game
  payoff profile on `Fin 2 → ℝ`.
- `Papers.arxiv_1905_05823.effortBeta`, `Papers.arxiv_1905_05823.profitabilityRatio`,
  `Papers.arxiv_1905_05823.zeroProfitThreshold`: shifted effort `β = r / (q * K) + E`,
  profitability ratio `M = r^2 * P / (q * C)`, and positive best-response threshold
  `r * (√(P / (q * C)) - 1 / (q * K))` (Equation `(2.4)`).
- `Papers.arxiv_1905_05823.player1Payoff_eq_zero_iff`,
  `Papers.arxiv_1905_05823.player1Payoff_neg_of_ge_zeroProfitThreshold`: zero-profit root
  characterization and strict negativity of positive effort above the threshold.

## Source correspondence

- `main.tex` (arXiv:1905.05823), Section 2 ( and
  surrounding prose, lines 143–163).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_1905_05823

/-! ### 1. Strategy domains, effort shares, and equilibrium harvests -/

/-- Nonnegative effort strategy domain `[0, ∞)` for each fishing company. -/
@[expose] def effortDomain : Set ℝ := Set.Ici 0

/-- Definitional expansion of `effortDomain`. -/
theorem effortDomain_def : effortDomain = Set.Ici 0 := rfl

/-- Membership characterization for `effortDomain`. -/
@[simp, grind =]
theorem mem_effortDomain_iff {E : ℝ} : E ∈ effortDomain ↔ 0 ≤ E := Iff.rfl

/-- Strategy constraint family `S i = [0, ∞)` for the two-player fishery game. -/
@[expose] def playerStrategySets : Fin 2 → Set ℝ := fun _ ↦ effortDomain

/-- Definitional expansion of `playerStrategySets`. -/
theorem playerStrategySets_def : playerStrategySets = fun _ ↦ effortDomain := rfl

/-- Pointwise evaluation of `playerStrategySets`. -/
@[simp, grind =]
theorem playerStrategySets_apply (i : Fin 2) : playerStrategySets i = effortDomain := rfl

/-- Equilibrium harvest `H₁ = q * E₁ * (r * K / (r + q * (E₁ + E₂) * K)) ^ 2` of company `A₁`. -/
@[expose] def player1Harvest (r K q E₁ E₂ : ℝ) : ℝ :=
  q * E₁ * (r * K / (r + q * (E₁ + E₂) * K)) ^ 2

/-- Definitional expansion of `player1Harvest`. -/
theorem player1Harvest_def (r K q : ℝ) :
    player1Harvest r K q = fun E₁ E₂ ↦ q * E₁ * (r * K / (r + q * (E₁ + E₂) * K)) ^ 2 := rfl

/-- Pointwise evaluation of `player1Harvest`. -/
@[simp, grind =]
theorem player1Harvest_apply (r K q E₁ E₂ : ℝ) :
    player1Harvest r K q E₁ E₂ = q * E₁ * (r * K / (r + q * (E₁ + E₂) * K)) ^ 2 := rfl

/-- Equilibrium harvest `H₂ = q * E₂ * (r * K / (r + q * (E₁ + E₂) * K)) ^ 2` of company `A₂`. -/
@[expose] def player2Harvest (r K q E₁ E₂ : ℝ) : ℝ :=
  q * E₂ * (r * K / (r + q * (E₁ + E₂) * K)) ^ 2

/-- Definitional expansion of `player2Harvest`. -/
theorem player2Harvest_def (r K q : ℝ) :
    player2Harvest r K q = fun E₁ E₂ ↦ q * E₂ * (r * K / (r + q * (E₁ + E₂) * K)) ^ 2 := rfl

/-- Pointwise evaluation of `player2Harvest`. -/
@[simp, grind =]
theorem player2Harvest_apply (r K q E₁ E₂ : ℝ) :
    player2Harvest r K q E₁ E₂ = q * E₂ * (r * K / (r + q * (E₁ + E₂) * K)) ^ 2 := rfl

/-- Symmetry of equilibrium harvests under swapping player efforts: `H₂(E₁, E₂) = H₁(E₂, E₁)`. -/
theorem player2Harvest_eq_swap (r K q E₁ E₂ : ℝ) :
    player2Harvest r K q E₁ E₂ = player1Harvest r K q E₂ E₁ := by
  simp only [player2Harvest_apply, player1Harvest_apply, add_comm]

/-- Sum of individual harvests equals total equilibrium harvest `H_T = H₁ + H₂`. -/
theorem player1Harvest_add_player2Harvest (r K q E₁ E₂ : ℝ) :
    player1Harvest r K q E₁ E₂ + player2Harvest r K q E₁ E₂ = eqHarvest r K q (E₁ + E₂) := by
  simp only [player1Harvest_apply, player2Harvest_apply, eqHarvest_apply]
  ring

/-- Company `A₁`'s harvest equals its effort share `(E₁ / E_T) * H_T` when `E₁ + E₂ ≠ 0`. -/
theorem player1Harvest_eq_share {r K q E₁ E₂ : ℝ} (hE : E₁ + E₂ ≠ 0) :
    player1Harvest r K q E₁ E₂ = E₁ / (E₁ + E₂) * eqHarvest r K q (E₁ + E₂) := by
  simp only [player1Harvest_apply, eqHarvest_apply]
  field_simp [hE]

/-- Company `A₂`'s harvest equals its effort share `(E₂ / E_T) * H_T` when `E₁ + E₂ ≠ 0`. -/
theorem player2Harvest_eq_share {r K q E₁ E₂ : ℝ} (hE : E₁ + E₂ ≠ 0) :
    player2Harvest r K q E₁ E₂ = E₂ / (E₁ + E₂) * eqHarvest r K q (E₁ + E₂) := by
  simp only [player2Harvest_apply, eqHarvest_apply]
  field_simp [hE]

/-! ### 2. Player profit payoffs -/

/-- Profit payoff `U_{A₁}(E₁, E₂) = P * H₁ - C * E₁` of company `A₁`. -/
@[expose] def player1Payoff (r K q P C E₁ E₂ : ℝ) : ℝ :=
  P * player1Harvest r K q E₁ E₂ - C * E₁

/-- Definitional expansion of `player1Payoff`. -/
theorem player1Payoff_def (r K q P C : ℝ) :
    player1Payoff r K q P C = fun E₁ E₂ ↦ P * player1Harvest r K q E₁ E₂ - C * E₁ := rfl

/-- Pointwise evaluation of `player1Payoff`. -/
@[simp, grind =]
theorem player1Payoff_apply (r K q P C E₁ E₂ : ℝ) :
    player1Payoff r K q P C E₁ E₂ = P * player1Harvest r K q E₁ E₂ - C * E₁ := rfl

/-- Profit payoff `U_{A₂}(E₁, E₂) = P * H₂ - C * E₂` of company `A₂`. -/
@[expose] def player2Payoff (r K q P C E₁ E₂ : ℝ) : ℝ :=
  P * player2Harvest r K q E₁ E₂ - C * E₂

/-- Definitional expansion of `player2Payoff`. -/
theorem player2Payoff_def (r K q P C : ℝ) :
    player2Payoff r K q P C = fun E₁ E₂ ↦ P * player2Harvest r K q E₁ E₂ - C * E₂ := rfl

/-- Pointwise evaluation of `player2Payoff`. -/
@[simp, grind =]
theorem player2Payoff_apply (r K q P C E₁ E₂ : ℝ) :
    player2Payoff r K q P C E₁ E₂ = P * player2Harvest r K q E₁ E₂ - C * E₂ := rfl

/-- Rational form `U_{A₁}(E₁, E₂) = q * P * E₁ * r^2 * K^2 / (r + q*(E₁ + E₂)*K)^2 - C * E₁`. -/
theorem player1Payoff_eq_rational (r K q P C E₁ E₂ : ℝ) :
    player1Payoff r K q P C E₁ E₂ =
      q * P * E₁ * r ^ 2 * K ^ 2 / (r + q * (E₁ + E₂) * K) ^ 2 - C * E₁ := by
  simp only [player1Payoff_apply, player1Harvest_apply, div_pow]
  ring

/-- Symmetry of player payoffs under swapping efforts: `U_{A₂}(E₁, E₂) = U_{A₁}(E₂, E₁)`. -/
theorem player2Payoff_eq_swap (r K q P C E₁ E₂ : ℝ) :
    player2Payoff r K q P C E₁ E₂ = player1Payoff r K q P C E₂ E₁ := by
  simp only [player2Payoff_apply, player1Payoff_apply, player2Harvest_eq_swap]

/-- Two-player static game payoff function on `Fin 2 → ℝ`. -/
@[expose] def fishingPayoff (r K q P C : ℝ) (i : Fin 2) (E : Fin 2 → ℝ) : ℝ :=
  if i = 0 then player1Payoff r K q P C (E 0) (E 1) else player2Payoff r K q P C (E 0) (E 1)

/-- Definitional expansion of `fishingPayoff`. -/
theorem fishingPayoff_def (r K q P C : ℝ) :
    fishingPayoff r K q P C =
      fun i E ↦ if i = 0 then player1Payoff r K q P C (E 0) (E 1)
        else player2Payoff r K q P C (E 0) (E 1) := rfl

/-- Player 0's payoff in `fishingPayoff`. -/
@[simp, grind =]
theorem fishingPayoff_zero (r K q P C : ℝ) (E : Fin 2 → ℝ) :
    fishingPayoff r K q P C 0 E = player1Payoff r K q P C (E 0) (E 1) := rfl

/-- Player 1's payoff in `fishingPayoff`. -/
@[simp, grind =]
theorem fishingPayoff_one (r K q P C : ℝ) (E : Fin 2 → ℝ) :
    fishingPayoff r K q P C 1 E = player2Payoff r K q P C (E 0) (E 1) := rfl

/-! ### 3. Shifted effort `β`, profitability ratio `M`, and zero-profit threshold (2.4) -/

/-- Shifted effort parameter `β = r / (q * K) + E` used in the best-response cubic. -/
@[expose] def effortBeta (r K q E : ℝ) : ℝ := r / (q * K) + E

/-- Definitional expansion of `effortBeta`. -/
theorem effortBeta_def (r K q : ℝ) : effortBeta r K q = fun E ↦ r / (q * K) + E := rfl

/-- Pointwise evaluation of `effortBeta`. -/
@[simp, grind =]
theorem effortBeta_apply (r K q E : ℝ) : effortBeta r K q E = r / (q * K) + E := rfl

/-- Dimensionless profitability parameter `M = r^2 * P / (q * C)`. -/
@[expose] def profitabilityRatio (r q P C : ℝ) : ℝ := r ^ 2 * P / (q * C)

/-- Definitional expansion of `profitabilityRatio`. -/
theorem profitabilityRatio_def (r q P C : ℝ) :
    profitabilityRatio r q P C = r ^ 2 * P / (q * C) := rfl

/-- Pointwise evaluation of `profitabilityRatio`. -/
@[simp, grind =]
theorem profitabilityRatio_apply (r q P C : ℝ) :
    profitabilityRatio r q P C = r ^ 2 * P / (q * C) := rfl

/-- Threshold effort `r * (√(P / (q * C)) - 1 / (q * K))` below which positive effort yields
positive profit (Equation `(2.4)`). -/
@[expose] def zeroProfitThreshold (r K q P C : ℝ) : ℝ :=
  r * (Real.sqrt (P / (q * C)) - 1 / (q * K))

/-- Definitional expansion of `zeroProfitThreshold`. -/
theorem zeroProfitThreshold_def (r K q P C : ℝ) :
    zeroProfitThreshold r K q P C = r * (Real.sqrt (P / (q * C)) - 1 / (q * K)) := rfl

/-- Pointwise evaluation of `zeroProfitThreshold`. -/
@[simp, grind =]
theorem zeroProfitThreshold_apply (r K q P C : ℝ) :
    zeroProfitThreshold r K q P C = r * (Real.sqrt (P / (q * C)) - 1 / (q * K)) := rfl

/-- Positivity of `effortBeta r K q E` when `r, K, q > 0` and `E ≥ 0`. -/
theorem effortBeta_pos {r K q E : ℝ} (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hE : 0 ≤ E) :
    0 < effortBeta r K q E := by
  rw [effortBeta_apply]
  have h1 : 0 < r / (q * K) := div_pos hr (mul_pos hq hK)
  linarith

/-- Factorization `r + q * (E₁ + E₂) * K = q * K * (E₁ + effortBeta r K q E₂)`. -/
theorem denom_eq_mul_add_effortBeta {r K q : ℝ} (hq : q ≠ 0) (hK : K ≠ 0) (E₁ E₂ : ℝ) :
    r + q * (E₁ + E₂) * K = q * K * (E₁ + effortBeta r K q E₂) := by
  rw [effortBeta_apply]
  field_simp [hq, hK]
  ring

/-- Relation `√(P * r^2 / (q * C)) = r * √(P / (q * C))` for `r ≥ 0`. -/
theorem sqrt_profitabilityRatio_eq {r q P C : ℝ} (hr : 0 ≤ r) :
    Real.sqrt (P * r ^ 2 / (q * C)) = r * Real.sqrt (P / (q * C)) := by
  have heq : P * r ^ 2 / (q * C) = r ^ 2 * (P / (q * C)) := by ring
  rw [heq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- Equivalence between `√(P * r^2 / (q * C)) - β > 0` and `E₂ < zeroProfitThreshold r K q P C`
(Equation `(2.4)`). -/
theorem sqrt_sub_effortBeta_pos_iff {r K q P C E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) :
    0 < Real.sqrt (P * r ^ 2 / (q * C)) - effortBeta r K q E₂ ↔
      E₂ < zeroProfitThreshold r K q P C := by
  rw [sqrt_profitabilityRatio_eq hr.le, effortBeta_apply, zeroProfitThreshold_apply]
  have hK_ne : K ≠ 0 := hK.ne'
  have hq_ne : q ≠ 0 := hq.ne'
  have halg : r * (Real.sqrt (P / (q * C)) - 1 / (q * K)) =
      r * Real.sqrt (P / (q * C)) - r / (q * K) := by
    field_simp [hq_ne, hK_ne]
  rw [halg]
  constructor <;> intro h <;> linarith

/-- Equivalence `β < √(profitabilityRatio r q P C) ↔ E₂ < zeroProfitThreshold r K q P C`. -/
theorem effortBeta_lt_sqrt_profitabilityRatio_iff {r K q P C E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) :
    effortBeta r K q E₂ < Real.sqrt (profitabilityRatio r q P C) ↔
      E₂ < zeroProfitThreshold r K q P C := by
  have hcomm : profitabilityRatio r q P C = P * r ^ 2 / (q * C) := by
    rw [profitabilityRatio_apply]; ring
  rw [hcomm, ← sub_pos]
  exact sqrt_sub_effortBeta_pos_iff hr hK hq

/-- Zero-profit characterization on `[0, ∞)`: for `E₁, E₂ ≥ 0`, `U_{A₁}(E₁, E₂) = 0` if and only
if `E₁ = 0` or `E₁ = √(P * r^2 / (q * C)) - β`. -/
theorem player1Payoff_eq_zero_iff {r K q P C E₁ E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) :
    player1Payoff r K q P C E₁ E₂ = 0 ↔
      E₁ = 0 ∨ E₁ = Real.sqrt (P * r ^ 2 / (q * C)) - effortBeta r K q E₂ := by
  set β := effortBeta r K q E₂
  have hβ : 0 < β := effortBeta_pos hr hK hq hE₂
  have hsum_pos : 0 < E₁ + β := by linarith
  have hden_eq : r + q * (E₁ + E₂) * K = q * K * (E₁ + β) :=
    denom_eq_mul_add_effortBeta hq.ne' hK.ne' E₁ E₂
  have hden_pos : 0 < r + q * (E₁ + E₂) * K := by
    rw [hden_eq]; positivity
  rw [player1Payoff_eq_rational, sub_eq_zero, div_eq_iff (pow_ne_zero 2 hden_pos.ne')]
  have hM_nonneg : 0 ≤ P * r ^ 2 / (q * C) := by positivity
  constructor
  · intro heq
    rcases eq_or_lt_of_le hE₁ with rfl | hE₁_pos
    · exact Or.inl rfl
    · right
      have hsq : (E₁ + β) ^ 2 = P * r ^ 2 / (q * C) := by
        rw [hden_eq] at heq
        have hqKC : q ^ 2 * K ^ 2 * C ≠ 0 := by positivity
        apply mul_left_cancel₀ hqKC
        have hE₁_ne : E₁ ≠ 0 := hE₁_pos.ne'
        apply mul_left_cancel₀ hE₁_ne
        calc
          E₁ * (q ^ 2 * K ^ 2 * C * (E₁ + β) ^ 2) =
              C * E₁ * (q * K * (E₁ + β)) ^ 2 := by ring
          _ = q * P * E₁ * r ^ 2 * K ^ 2 := heq.symm
          _ = E₁ * (q ^ 2 * K ^ 2 * C * (P * r ^ 2 / (q * C))) := by
              field_simp [hq.ne', hC.ne']
      have hsqrt : E₁ + β = Real.sqrt (P * r ^ 2 / (q * C)) := by
        rw [← hsq, Real.sqrt_sq hsum_pos.le]
      linarith
  · rintro (rfl | hE₁_eq)
    · simp
    · have hsum_eq : E₁ + β = Real.sqrt (P * r ^ 2 / (q * C)) := by linarith
      have hsq : (E₁ + β) ^ 2 = P * r ^ 2 / (q * C) := by
        rw [hsum_eq, Real.sq_sqrt hM_nonneg]
      rw [hden_eq]
      calc
        q * P * E₁ * r ^ 2 * K ^ 2 =
            q ^ 2 * K ^ 2 * C * E₁ * (P * r ^ 2 / (q * C)) := by
          field_simp [hq.ne', hC.ne']
        _ = q ^ 2 * K ^ 2 * C * E₁ * (E₁ + β) ^ 2 := by rw [hsq]
        _ = C * E₁ * (q * K * (E₁ + β)) ^ 2 := by ring

/-- When `E₂ ≥ zeroProfitThreshold r K q P C`, every positive effort `E₁ > 0` yields strictly
negative payoff `U_{A₁}(E₁, E₂) < 0`. -/
theorem player1Payoff_neg_of_ge_zeroProfitThreshold {r K q P C E₁ E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    (hE₁ : 0 < E₁) (hE₂_ge : zeroProfitThreshold r K q P C ≤ E₂) :
    player1Payoff r K q P C E₁ E₂ < 0 := by
  set β := effortBeta r K q E₂
  have hnot_lt : ¬ E₂ < zeroProfitThreshold r K q P C := not_lt.mpr hE₂_ge
  have hsqrt_le_β : Real.sqrt (profitabilityRatio r q P C) ≤ β :=
    not_lt.mp ((effortBeta_lt_sqrt_profitabilityRatio_iff hr hK hq).not.mpr hnot_lt)
  have hβ_nonneg : 0 ≤ β := (Real.sqrt_nonneg _).trans hsqrt_le_β
  have hsum_pos : 0 < E₁ + β := by linarith
  have hsqrt_lt_sum : Real.sqrt (profitabilityRatio r q P C) < E₁ + β := by linarith
  have hM_lt_sq : profitabilityRatio r q P C < (E₁ + β) ^ 2 := by
    calc
      profitabilityRatio r q P C = Real.sqrt (profitabilityRatio r q P C) ^ 2 :=
        (Real.sq_sqrt (by rw [profitabilityRatio_apply]; positivity)).symm
      _ < (E₁ + β) ^ 2 := by nlinarith [Real.sqrt_nonneg (profitabilityRatio r q P C)]
  have hden_eq : r + q * (E₁ + E₂) * K = q * K * (E₁ + β) :=
    denom_eq_mul_add_effortBeta hq.ne' hK.ne' E₁ E₂
  have hden_pos : 0 < r + q * (E₁ + E₂) * K := by rw [hden_eq]; positivity
  rw [player1Payoff_eq_rational, sub_lt_zero, div_lt_iff₀ (pow_pos hden_pos 2), hden_eq]
  have h1 : r ^ 2 * P < q * C * (E₁ + β) ^ 2 := by
    rw [profitabilityRatio_apply, div_lt_iff₀ (mul_pos hq hC)] at hM_lt_sq
    linarith
  have h2 : 0 < E₁ * K ^ 2 * q := by positivity
  calc
    q * P * E₁ * r ^ 2 * K ^ 2 = (r ^ 2 * P) * (E₁ * K ^ 2 * q) := by ring
    _ < (q * C * (E₁ + β) ^ 2) * (E₁ * K ^ 2 * q) := mul_lt_mul_of_pos_right h1 h2
    _ = C * E₁ * (q * K * (E₁ + β)) ^ 2 := by ring

end Papers.arxiv_1905_05823

end
