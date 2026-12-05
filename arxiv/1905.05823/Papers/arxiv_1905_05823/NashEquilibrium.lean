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

public import Papers.arxiv_1905_05823.BestResponse
public import PaperLib.Optimization.GameTheory.Bargaining

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nash Equilibrium System, Parameter Specialization, Effort Waste, and Cooperation

Formalizes the coupled best-response Nash equilibrium system (Equation `(2.7)`), its exact
closed-form symmetric solution and uniqueness, the parameter specialization `r = P = 1`,
`q = C = 1 / √27`, `K = √27` (Equation `(2.8)`), the exact and numerical Nash equilibrium
`(E₁*, E₂*) = (1, 1)`, the equal-harvest effort comparison and effort-waste analysis, and the
cooperative Pareto improvement showing non-Pareto optimality of the static Nash equilibrium
(Section 2 of `arXiv:1905.05823`).

## Main declarations

- `Papers.arxiv_1905_05823.nashFixedPointSystem`,
  `Papers.arxiv_1905_05823.interiorNashSystem`: coupled best-response fixed-point system
  `E₁ = B₁(E₂), E₂ = B₂(E₁)` and interior system (Equation `(2.7)`).
- `Papers.arxiv_1905_05823.isNashEquilibriumOn_iff_nashFixedPointSystem`: characterization of
  `GameTheory.IsNashEquilibriumOn` on `[0, ∞) × [0, ∞)` by `nashFixedPointSystem`.
- `Papers.arxiv_1905_05823.symmetricNashEffort`,
  `Papers.arxiv_1905_05823.existsUnique_isNashEquilibriumOn_of_zeroProfitThreshold_pos`: exact
  closed-form symmetric Nash equilibrium `E*` and global uniqueness for `(2.7)`.
- `Papers.arxiv_1905_05823.benchmark_interiorBestResponse_eq`,
  `Papers.arxiv_1905_05823.existsUnique_isNashEquilibriumOn_benchmark`: specialized system
  `(2.8)` and unique Nash equilibrium `(E₁*, E₂*) = (1, 1)`.
- `Papers.arxiv_1905_05823.benchmark_equalHarvest_quadratic_iff`,
  `Papers.arxiv_1905_05823.benchmark_rounded_quadratic_roots`,
  `Papers.arxiv_1905_05823.benchmark_cooperative_pareto_improvement`: exact and rounded
  equal-harvest quadratics, effort waste `E_{T₂} - E_{T₁}`, cooperative improvement at
  `(1/4, 1/4)`, and failure of `GameTheory.IsParetoOptimalOn` at the Nash equilibrium.

## Source correspondence

- `main.tex` (arXiv:1905.05823), Section 2 (,
  , and lines 258–303).

## Formalization Notes

None in this module (see `PopulationODE.lean` and `BestResponse.lean` for lines 126 and 194).
-/

public section

noncomputable section

open Filter Set

namespace Papers.arxiv_1905_05823

/-! ### 1. Coupled best-response system (2.7) and uniqueness of best responses -/

/-- Coupled best-response fixed-point system `E₁ = B₁(E₂) ∧ E₂ = B₂(E₁)`. -/
@[expose] def nashFixedPointSystem (r K q P C E₁ E₂ : ℝ) : Prop :=
  E₁ = bestResponse1 r K q P C E₂ ∧ E₂ = bestResponse2 r K q P C E₁

/-- Definitional expansion of `nashFixedPointSystem`. -/
theorem nashFixedPointSystem_def (r K q P C E₁ E₂ : ℝ) :
    nashFixedPointSystem r K q P C E₁ E₂ =
      (E₁ = bestResponse1 r K q P C E₂ ∧ E₂ = bestResponse2 r K q P C E₁) := rfl

/-- Logical characterization of `nashFixedPointSystem`. -/
@[simp, grind =]
theorem nashFixedPointSystem_iff (r K q P C E₁ E₂ : ℝ) :
    nashFixedPointSystem r K q P C E₁ E₂ ↔
      E₁ = bestResponse1 r K q P C E₂ ∧ E₂ = bestResponse2 r K q P C E₁ := Iff.rfl

/-- Interior coupled best-response system (Equation `(2.7)`). -/
@[expose] def interiorNashSystem (r K q P C E₁ E₂ : ℝ) : Prop :=
  E₁ = interiorBestResponse r K q P C E₂ ∧ E₂ = interiorBestResponse r K q P C E₁

/-- Definitional expansion of `interiorNashSystem`. -/
theorem interiorNashSystem_def (r K q P C E₁ E₂ : ℝ) :
    interiorNashSystem r K q P C E₁ E₂ =
      (E₁ = interiorBestResponse r K q P C E₂ ∧ E₂ = interiorBestResponse r K q P C E₁) := rfl

/-- Logical characterization of `interiorNashSystem`. -/
@[simp, grind =]
theorem interiorNashSystem_iff (r K q P C E₁ E₂ : ℝ) :
    interiorNashSystem r K q P C E₁ E₂ ↔
      E₁ = interiorBestResponse r K q P C E₂ ∧ E₂ = interiorBestResponse r K q P C E₁ := Iff.rfl

/-- Strict uniqueness of `bestResponse1`: any alternative effort `E₁ ≥ 0` with `E₁ ≠ B₁(E₂)`
yields strictly lower payoff for company `A₁`. -/
theorem player1Payoff_lt_bestResponse1_of_ne {r K q P C E₁ E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hne : E₁ ≠ bestResponse1 r K q P C E₂) :
    player1Payoff r K q P C E₁ E₂ <
      player1Payoff r K q P C (bestResponse1 r K q P C E₂) E₂ := by
  rw [bestResponse1_apply] at hne ⊢
  split_ifs with hlt
  · simp only [hlt, ↓reduceIte] at hne
    set E₁' := interiorBestResponse r K q P C E₂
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
    · have hmono : StrictMonoOn (fun z ↦ player1Payoff r K q P C z E₂) (Icc E₁ E₁') := by
        refine strictMonoOn_of_deriv_pos (convex_Icc E₁ E₁') ?_ ?_
        · intro x hx
          exact (hdiff_all x (hE₁.trans hx.1)).continuousAt.continuousWithinAt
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
          exact (deriv_player1Payoff_sub_pos hr hK hq hP hC hE₂ hε hdom).2
      exact hmono ⟨le_rfl, hlt1.le⟩ ⟨hlt1.le, le_rfl⟩ hlt1
    · exact False.elim (hne rfl)
    · have hanti : StrictAntiOn (fun z ↦ player1Payoff r K q P C z E₂) (Icc E₁' E₁) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc E₁' E₁) ?_ ?_
        · intro x hx
          exact (hdiff_all x (hE₁'_pos.le.trans hx.1)).continuousAt.continuousWithinAt
        · rw [interior_Icc]
          intro x hx
          set ε := x - E₁'
          have hε : 0 < ε := sub_pos.mpr hx.1
          have hx_eq : x = E₁' + ε := by dsimp [ε]; ring
          rw [hx_eq]
          exact (deriv_player1Payoff_add_pos hr hK hq hP hC hE₂ hε).2
      exact hanti ⟨le_rfl, hgt1.le⟩ ⟨hgt1.le, le_rfl⟩ hgt1
  · simp only [hlt, ↓reduceIte] at hne
    push Not at hlt
    have hE₁_pos : 0 < E₁ := lt_of_le_of_ne hE₁ (Ne.symm hne)
    have hneg := player1Payoff_neg_of_ge_zeroProfitThreshold hr hK hq hP hC hE₁_pos hlt
    have hzero : player1Payoff r K q P C 0 E₂ = 0 := by simp
    linarith

/-- Strict uniqueness of `bestResponse2`: any alternative effort `E₂ ≥ 0` with `E₂ ≠ B₂(E₁)`
yields strictly lower payoff for company `A₂`. -/
theorem player2Payoff_lt_bestResponse2_of_ne {r K q P C E₁ E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hne : E₂ ≠ bestResponse2 r K q P C E₁) :
    player2Payoff r K q P C E₁ E₂ <
      player2Payoff r K q P C E₁ (bestResponse2 r K q P C E₁) := by
  rw [player2Payoff_eq_swap, player2Payoff_eq_swap]
  exact player1Payoff_lt_bestResponse1_of_ne hr hK hq hP hC hE₂ hE₁ hne

/-- Characterization of pure Nash equilibria of the static fishery game on `[0, ∞) × [0, ∞)`
in the sense of `GameTheory.IsNashEquilibriumOn`. -/
theorem isNashEquilibriumOn_iff_nashFixedPointSystem {r K q P C : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    (E : Fin 2 → ℝ) :
    GameTheory.IsNashEquilibriumOn playerStrategySets (fishingPayoff r K q P C) E ↔
      0 ≤ E 0 ∧ 0 ≤ E 1 ∧ nashFixedPointSystem r K q P C (E 0) (E 1) := by
  rw [GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn]
  constructor
  · intro hbr
    have h0 := hbr 0
    have h1 := hbr 1
    rw [GameTheory.isBestResponseOn_iff] at h0 h1
    have hE₀ : 0 ≤ E 0 := h0.1
    have hE₁ : 0 ≤ E 1 := h1.1
    refine ⟨hE₀, hE₁, ?_, ?_⟩
    · by_contra hne
      have hlt := player1Payoff_lt_bestResponse1_of_ne hr hK hq hP hC hE₀ hE₁ hne
      have hle := h0.2 (bestResponse1 r K q P C (E 1))
        (bestResponse1_nonneg hr hK hq hP hC hE₁)
      simp only [fishingPayoff_zero, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hle
      linarith
    · by_contra hne
      have hlt := player2Payoff_lt_bestResponse2_of_ne hr hK hq hP hC hE₀ hE₁ hne
      have hle := h1.2 (bestResponse2 r K q P C (E 0))
        (bestResponse2_nonneg hr hK hq hP hC hE₀)
      simp only [fishingPayoff_one, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hle
      linarith
  · rintro ⟨hE₀, hE₁, hfp1, hfp2⟩ i
    fin_cases i
    · change GameTheory.IsBestResponseOn playerStrategySets (fishingPayoff r K q P C) 0 E (E 0)
      rw [hfp1]
      exact isBestResponseOn_bestResponse1 hr hK hq hP hC hE₁
    · change GameTheory.IsBestResponseOn playerStrategySets (fishingPayoff r K q P C) 1 E (E 1)
      rw [hfp2]
      exact isBestResponseOn_bestResponse2 hr hK hq hP hC hE₀

/-! ### 2. Exact closed-form symmetric Nash equilibrium for Equation (2.7) -/

/-- Closed-form symmetric interior Nash equilibrium effort
`E* = (((r^2 P / (q C)) * (r / (q K)))^(1/3) - r / (q K)) / 2`. -/
@[expose] def symmetricNashEffort (r K q P C : ℝ) : ℝ :=
  (Real.signedCbrt (profitabilityRatio r q P C * (r / (q * K))) - r / (q * K)) / 2

/-- Definitional expansion of `symmetricNashEffort`. -/
theorem symmetricNashEffort_def (r K q P C : ℝ) :
    symmetricNashEffort r K q P C =
      (Real.signedCbrt (profitabilityRatio r q P C * (r / (q * K))) - r / (q * K)) / 2 := rfl

/-- Pointwise evaluation of `symmetricNashEffort`. -/
@[simp, grind =]
theorem symmetricNashEffort_apply (r K q P C : ℝ) :
    symmetricNashEffort r K q P C =
      (Real.signedCbrt (profitabilityRatio r q P C * (r / (q * K))) - r / (q * K)) / 2 := rfl

private lemma criticalCubic_sub_eq_cube_add_linear (r K q P C E₁ E₂ : ℝ) :
    criticalCubicLHS r K q P C E₂ E₁ - criticalCubicRHS r K q P C E₂ =
      (E₁ + E₂ + r / (q * K)) ^ 3 +
        profitabilityRatio r q P C * (E₁ - E₂ - r / (q * K)) := by
  rw [criticalCubicLHS_apply, criticalCubicRHS_apply, effortBeta_apply]
  ring

/-- The interior coupled system `(2.7)` has a unique real solution, namely the symmetric profile
`E₁ = E₂ = symmetricNashEffort r K q P C`. -/
theorem interiorNashSystem_iff_eq_symmetricNashEffort {r K q P C E₁ E₂ : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C) :
    interiorNashSystem r K q P C E₁ E₂ ↔
      E₁ = symmetricNashEffort r K q P C ∧ E₂ = symmetricNashEffort r K q P C := by
  have hM : 0 < profitabilityRatio r q P C := by rw [profitabilityRatio_apply]; positivity
  rw [interiorNashSystem_iff,
    ← criticalCubic_eq_iff_eq_interiorBestResponse hr hq hP hC,
    ← criticalCubic_eq_iff_eq_interiorBestResponse hr hq hP hC]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← sub_eq_zero, criticalCubic_sub_eq_cube_add_linear] at h1 h2
    have hdiff : 2 * profitabilityRatio r q P C * (E₁ - E₂) = 0 := by
      linarith [show
        ((E₁ + E₂ + r / (q * K)) ^ 3 + profitabilityRatio r q P C * (E₁ - E₂ - r / (q * K))) -
          ((E₂ + E₁ + r / (q * K)) ^ 3 + profitabilityRatio r q P C * (E₂ - E₁ - r / (q * K))) =
        2 * profitabilityRatio r q P C * (E₁ - E₂) by ring]
    have hE_eq : E₁ = E₂ := by
      have h2M : 2 * profitabilityRatio r q P C ≠ 0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2M)
    subst hE_eq
    have hcube : (2 * E₁ + r / (q * K)) ^ 3 = profitabilityRatio r q P C * (r / (q * K)) := by
      linarith [show
        (E₁ + E₁ + r / (q * K)) ^ 3 + profitabilityRatio r q P C * (E₁ - E₁ - r / (q * K)) =
          (2 * E₁ + r / (q * K)) ^ 3 - profitabilityRatio r q P C * (r / (q * K)) by ring]
    have hcbrt : 2 * E₁ + r / (q * K) =
        Real.signedCbrt (profitabilityRatio r q P C * (r / (q * K))) := by
      rw [← hcube, Real.signedCbrt_cube]
    have hsol : E₁ = symmetricNashEffort r K q P C := by
      rw [symmetricNashEffort_apply]
      linarith
    exact ⟨hsol, hsol⟩
  · rintro ⟨rfl, rfl⟩
    set E := symmetricNashEffort r K q P C
    have hcube : (2 * E + r / (q * K)) ^ 3 = profitabilityRatio r q P C * (r / (q * K)) := by
      have h2E : 2 * E + r / (q * K) =
          Real.signedCbrt (profitabilityRatio r q P C * (r / (q * K))) := by
        dsimp [E]
        ring
      rw [h2E, Real.signedCbrt_pow_three]
    refine ⟨?_, ?_⟩ <;> {
      rw [← sub_eq_zero, criticalCubic_sub_eq_cube_add_linear]
      linarith [show
        (E + E + r / (q * K)) ^ 3 + profitabilityRatio r q P C * (E - E - r / (q * K)) =
          (2 * E + r / (q * K)) ^ 3 - profitabilityRatio r q P C * (r / (q * K)) by ring]
    }

/-- Positivity of `symmetricNashEffort` is equivalent to `0 < zeroProfitThreshold r K q P C`. -/
theorem symmetricNashEffort_pos_iff {r K q P C : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C) :
    0 < symmetricNashEffort r K q P C ↔ 0 < zeroProfitThreshold r K q P C := by
  have hM : 0 < profitabilityRatio r q P C := by rw [profitabilityRatio_apply]; positivity
  have hrqK : 0 < r / (q * K) := by positivity
  rw [← effortBeta_lt_sqrt_profitabilityRatio_iff hr hK hq, effortBeta_apply, add_zero,
    symmetricNashEffort_apply]
  have hlt1 :
      0 < (Real.signedCbrt (profitabilityRatio r q P C * (r / (q * K))) - r / (q * K)) / 2 ↔
        r / (q * K) < Real.signedCbrt (profitabilityRatio r q P C * (r / (q * K))) := by
    constructor <;> intro h <;> linarith
  have hcube_lt :
      r / (q * K) < Real.signedCbrt (profitabilityRatio r q P C * (r / (q * K))) ↔
        (r / (q * K)) ^ 3 < profitabilityRatio r q P C * (r / (q * K)) := by
    conv_lhs => arg 1; rw [← Real.signedCbrt_cube (r / (q * K))]
    exact Real.signedCbrt_lt_signedCbrt_iff
  rw [hlt1, hcube_lt]
  have hpow : (r / (q * K)) ^ 3 < profitabilityRatio r q P C * (r / (q * K)) ↔
      (r / (q * K)) ^ 2 < profitabilityRatio r q P C := by
    have hfac : profitabilityRatio r q P C * (r / (q * K)) - (r / (q * K)) ^ 3 =
        (r / (q * K)) * (profitabilityRatio r q P C - (r / (q * K)) ^ 2) := by ring
    constructor
    · intro h
      have hprod : 0 < (r / (q * K)) * (profitabilityRatio r q P C - (r / (q * K)) ^ 2) := by
        linarith
      linarith [sub_pos.mp ((mul_pos_iff_of_pos_left hrqK).mp hprod)]
    · intro h
      have hprod : 0 < (r / (q * K)) * (profitabilityRatio r q P C - (r / (q * K)) ^ 2) :=
        mul_pos hrqK (sub_pos.mpr h)
      linarith
  rw [hpow]
  constructor
  · intro h
    rw [← Real.sqrt_sq hrqK.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h
  · intro h
    have h1 : (r / (q * K)) ^ 2 < Real.sqrt (profitabilityRatio r q P C) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt hM.le] at h1

/-- Whenever `0 < zeroProfitThreshold r K q P C`, `symmetricNashEffort r K q P C` lies strictly
below `zeroProfitThreshold r K q P C`. -/
theorem symmetricNashEffort_lt_zeroProfitThreshold {r K q P C : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    (hτ : 0 < zeroProfitThreshold r K q P C) :
    symmetricNashEffort r K q P C < zeroProfitThreshold r K q P C := by
  have hE_pos : 0 < symmetricNashEffort r K q P C :=
    (symmetricNashEffort_pos_iff hr hK hq hP hC).mpr hτ
  have hM : 0 < profitabilityRatio r q P C := by rw [profitabilityRatio_apply]; positivity
  have hrqK_lt : r / (q * K) < Real.sqrt (profitabilityRatio r q P C) := by
    have h := (effortBeta_lt_sqrt_profitabilityRatio_iff hr hK hq (E₂ := 0)).mpr hτ
    simpa [effortBeta_apply] using h
  have hsqrt_pos : 0 < Real.sqrt (profitabilityRatio r q P C) := Real.sqrt_pos.mpr hM
  have hcube_lt :
      (2 * symmetricNashEffort r K q P C + r / (q * K)) ^ 3 <
        Real.sqrt (profitabilityRatio r q P C) ^ 3 := by
    have h2E : 2 * symmetricNashEffort r K q P C + r / (q * K) =
        Real.signedCbrt (profitabilityRatio r q P C * (r / (q * K))) := by
      rw [symmetricNashEffort_apply]
      ring
    rw [h2E, Real.signedCbrt_pow_three]
    have hsq : Real.sqrt (profitabilityRatio r q P C) ^ 2 = profitabilityRatio r q P C :=
      Real.sq_sqrt hM.le
    calc
      profitabilityRatio r q P C * (r / (q * K)) <
          profitabilityRatio r q P C * Real.sqrt (profitabilityRatio r q P C) :=
        mul_lt_mul_of_pos_left hrqK_lt hM
      _ = Real.sqrt (profitabilityRatio r q P C) ^ 2 * Real.sqrt (profitabilityRatio r q P C) := by
        rw [hsq]
      _ = Real.sqrt (profitabilityRatio r q P C) ^ 3 := by ring
  have h2E_lt : 2 * symmetricNashEffort r K q P C + r / (q * K) <
      Real.sqrt (profitabilityRatio r q P C) := by
    by_contra hge
    push Not at hge
    have hpow := pow_le_pow_left₀ hsqrt_pos.le hge 3
    linarith
  rw [← effortBeta_lt_sqrt_profitabilityRatio_iff hr hK hq, effortBeta_apply]
  linarith

/-- Whenever `0 < zeroProfitThreshold r K q P C`, `(symmetricNashEffort, symmetricNashEffort)` is
the unique solution of the coupled best-response system on `[0, ∞) × [0, ∞)`. -/
theorem nashFixedPointSystem_iff_of_zeroProfitThreshold_pos {r K q P C E₁ E₂ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hτ : 0 < zeroProfitThreshold r K q P C) :
    nashFixedPointSystem r K q P C E₁ E₂ ↔
      E₁ = symmetricNashEffort r K q P C ∧ E₂ = symmetricNashEffort r K q P C := by
  constructor
  · rintro ⟨h1, h2⟩
    have hE₂_lt : E₂ < zeroProfitThreshold r K q P C := by
      by_contra hge
      have hE₁_zero : E₁ = 0 := by
        rw [bestResponse1_apply] at h1
        split_ifs at h1
        exact h1
      have hE₂_int : E₂ = interiorBestResponse r K q P C 0 := by
        rw [hE₁_zero, bestResponse2_apply] at h2
        split_ifs at h2
        exact h2
      have hlt := interiorBestResponse_lt_zeroProfitThreshold hr hK hq hP hC le_rfl hτ
      linarith
    have hE₁_lt : E₁ < zeroProfitThreshold r K q P C := by
      by_contra hge
      have hE₂_zero : E₂ = 0 := by
        rw [bestResponse2_apply] at h2
        split_ifs at h2
        exact h2
      have hE₁_int : E₁ = interiorBestResponse r K q P C 0 := by
        rw [hE₂_zero, bestResponse1_apply] at h1
        split_ifs at h1
        exact h1
      have hlt := interiorBestResponse_lt_zeroProfitThreshold hr hK hq hP hC le_rfl hτ
      linarith
    have hint : interiorNashSystem r K q P C E₁ E₂ := by
      refine ⟨?_, ?_⟩
      · rw [bestResponse1_apply] at h1
        split_ifs at h1
        exact h1
      · rw [bestResponse2_apply] at h2
        split_ifs at h2
        exact h2
    exact (interiorNashSystem_iff_eq_symmetricNashEffort hr hq hP hC).mp hint
  · rintro ⟨rfl, rfl⟩
    have hlt := symmetricNashEffort_lt_zeroProfitThreshold hr hK hq hP hC hτ
    have hint :=
      (interiorNashSystem_iff_eq_symmetricNashEffort (K := K) hr hq hP hC).mpr ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [bestResponse1_apply, hlt, ↓reduceIte]
      exact hint.1
    · simp only [bestResponse2_apply, hlt, ↓reduceIte]
      exact hint.2

/-- Existence and uniqueness of the pure Nash equilibrium
`![symmetricNashEffort, symmetricNashEffort]` on `[0, ∞) × [0, ∞)` whenever
`0 < zeroProfitThreshold r K q P C`. -/
theorem existsUnique_isNashEquilibriumOn_of_zeroProfitThreshold_pos {r K q P C : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hq : 0 < q) (hP : 0 < P) (hC : 0 < C)
    (hτ : 0 < zeroProfitThreshold r K q P C) :
    ∃! E : Fin 2 → ℝ,
      GameTheory.IsNashEquilibriumOn playerStrategySets (fishingPayoff r K q P C) E := by
  set E_star := symmetricNashEffort r K q P C
  have hE_nonneg : 0 ≤ E_star := ((symmetricNashEffort_pos_iff hr hK hq hP hC).mpr hτ).le
  refine ⟨![E_star, E_star], ?_, ?_⟩
  · dsimp only
    rw [isNashEquilibriumOn_iff_nashFixedPointSystem hr hK hq hP hC]
    refine ⟨hE_nonneg, hE_nonneg, ?_⟩
    exact (nashFixedPointSystem_iff_of_zeroProfitThreshold_pos
      hr hK hq hP hC hE_nonneg hE_nonneg hτ).mpr ⟨rfl, rfl⟩
  · intro E hE
    rw [isNashEquilibriumOn_iff_nashFixedPointSystem hr hK hq hP hC] at hE
    rcases hE with ⟨h0, h1, hfp⟩
    have hcoords := (nashFixedPointSystem_iff_of_zeroProfitThreshold_pos
      hr hK hq hP hC h0 h1 hτ).mp hfp
    ext i
    fin_cases i
    · exact hcoords.1
    · exact hcoords.2

/-! ### 3. Parameter specialization (2.8), effort waste, and cooperative Pareto improvement -/

/-- Under the benchmark parameters `r = P = 1`, `q = C = 1 / √27`, `K = √27` (line 270 of
`main.tex`), `interiorBestResponse` simplifies to the exact expression in Equation `(2.8)`. -/
theorem benchmark_interiorBestResponse_eq (E₂ : ℝ) :
    interiorBestResponse 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27) E₂ =
      3 * (Real.signedCbrt ((1 + E₂) + Real.sqrt ((1 + E₂) ^ 2 + 1)) +
        Real.signedCbrt ((1 + E₂) - Real.sqrt ((1 + E₂) ^ 2 + 1))) - 1 - E₂ := by
  have hsq : Real.sqrt 27 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hM : profitabilityRatio 1 (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27) = 27 := by
    rw [profitabilityRatio_apply]
    field_simp [hsq]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27)]
  have hβ : effortBeta 1 (Real.sqrt 27) (1 / Real.sqrt 27) E₂ = 1 + E₂ := by
    rw [effortBeta_apply]
    field_simp [hsq]
  rw [interiorBestResponse_eq_signedCbrt, hM, hβ]
  have hdiv : (27 : ℝ) / 27 = 1 := by norm_num
  rw [hdiv]
  have h1 : Real.signedCbrt (27 * ((1 + E₂) + Real.sqrt ((1 + E₂) ^ 2 + 1))) =
      3 * Real.signedCbrt ((1 + E₂) + Real.sqrt ((1 + E₂) ^ 2 + 1)) := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.signedCbrt_mul, Real.signedCbrt_cube]
  have h2 : Real.signedCbrt (27 * ((1 + E₂) - Real.sqrt ((1 + E₂) ^ 2 + 1))) =
      3 * Real.signedCbrt ((1 + E₂) - Real.sqrt ((1 + E₂) ^ 2 + 1)) := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.signedCbrt_mul, Real.signedCbrt_cube]
  rw [h1, h2]
  ring

/-- The unique symmetric Nash equilibrium effort for the specialized model `(2.8)` is `E* = 1`. -/
theorem benchmark_symmetricNashEffort_eq_one :
    symmetricNashEffort 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27) = 1 := by
  have hsq : Real.sqrt 27 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hM : profitabilityRatio 1 (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27) = 27 := by
    rw [profitabilityRatio_apply]
    field_simp [hsq]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27)]
  have hrqK : (1 : ℝ) / ((1 / Real.sqrt 27) * Real.sqrt 27) = 1 := by
    field_simp [hsq]
  rw [symmetricNashEffort_apply, hM, hrqK]
  have h27 : (27 : ℝ) * 1 = 3 ^ 3 := by norm_num
  rw [h27, Real.signedCbrt_cube]
  norm_num

/-- `![1, 1]` is the unique pure Nash equilibrium of the specialized two-company fishery game
(lines 281–282 of `main.tex`). -/
theorem existsUnique_isNashEquilibriumOn_benchmark :
    (∃! E : Fin 2 → ℝ,
      GameTheory.IsNashEquilibriumOn playerStrategySets
        (fishingPayoff 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27)) E) ∧
    GameTheory.IsNashEquilibriumOn playerStrategySets
      (fishingPayoff 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27)) ![1, 1] := by
  have hsq_pos : 0 < Real.sqrt 27 := Real.sqrt_pos.mpr (by norm_num)
  have hτ : 0 < zeroProfitThreshold 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27) := by
    rw [zeroProfitThreshold_apply]
    have h1 : 1 / ((1 / Real.sqrt 27) * (1 / Real.sqrt 27)) = 27 := by
      field_simp [hsq_pos.ne']
      norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27)]
    have h2 : 1 / ((1 / Real.sqrt 27) * Real.sqrt 27) = 1 := by
      field_simp [hsq_pos.ne']
    rw [h1, h2]
    have hgt : (1 : ℝ) < Real.sqrt 27 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hu := existsUnique_isNashEquilibriumOn_of_zeroProfitThreshold_pos
    zero_lt_one hsq_pos (one_div_pos.mpr hsq_pos) zero_lt_one (one_div_pos.mpr hsq_pos) hτ
  have hne11 : GameTheory.IsNashEquilibriumOn playerStrategySets
      (fishingPayoff 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27)) ![1, 1] := by
    rw [isNashEquilibriumOn_iff_nashFixedPointSystem
      zero_lt_one hsq_pos (one_div_pos.mpr hsq_pos) zero_lt_one (one_div_pos.mpr hsq_pos)]
    refine ⟨zero_le_one, zero_le_one, ?_⟩
    have hfp := (nashFixedPointSystem_iff_of_zeroProfitThreshold_pos
      zero_lt_one hsq_pos (one_div_pos.mpr hsq_pos) zero_lt_one (one_div_pos.mpr hsq_pos)
      zero_le_one zero_le_one hτ).mpr
      ⟨benchmark_symmetricNashEffort_eq_one.symm, benchmark_symmetricNashEffort_eq_one.symm⟩
    simpa using hfp
  exact ⟨hu, hne11⟩

/-- Exact and numerical individual and total harvests at the Nash equilibrium `(1, 1)`
(lines 285–289 of `main.tex`). -/
theorem benchmark_nash_harvests :
    player1Harvest 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 1 = Real.sqrt 27 / 9 ∧
    player2Harvest 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 1 = Real.sqrt 27 / 9 ∧
    eqHarvest 1 (Real.sqrt 27) (1 / Real.sqrt 27) (1 + 1) = 2 * Real.sqrt 27 / 9 ∧
    (577 / 1000 < Real.sqrt 27 / 9 ∧ Real.sqrt 27 / 9 < 578 / 1000) ∧
    (115 / 100 < 2 * Real.sqrt 27 / 9 ∧ 2 * Real.sqrt 27 / 9 < 116 / 100) := by
  have hsq : Real.sqrt 27 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1 : player1Harvest 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 1 = Real.sqrt 27 / 9 := by
    rw [player1Harvest_apply]
    field_simp [hsq]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27)]
  have h2 : player2Harvest 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 1 = Real.sqrt 27 / 9 := by
    rw [player2Harvest_eq_swap, h1]
  have hT : eqHarvest 1 (Real.sqrt 27) (1 / Real.sqrt 27) (1 + 1) = 2 * Real.sqrt 27 / 9 := by
    rw [← player1Harvest_add_player2Harvest, h1, h2]
    ring
  have hlow : (5193 / 1000 : ℝ) < Real.sqrt 27 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5193 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhigh : Real.sqrt 27 < (5202 / 1000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5202 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨h1, h2, hT, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact equal-harvest quadratic `2 E_T^2 - 5 E_T + 2 = 0` for `H_T(E_T) = 2 √27 / 9` and its
two roots `E_{T₁} = 1 / 2` and `E_{T₂} = 2` (exact effort waste `E_{T₂} - E_{T₁} = 3 / 2`). -/
theorem benchmark_equalHarvest_quadratic_iff {E_T : ℝ} (hE : 0 ≤ E_T) :
    eqHarvest 1 (Real.sqrt 27) (1 / Real.sqrt 27) E_T = 2 * Real.sqrt 27 / 9 ↔
      E_T = 1 / 2 ∨ E_T = 2 := by
  have hsq_pos : 0 < Real.sqrt 27 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 1 + 1 / Real.sqrt 27 * E_T * Real.sqrt 27 ≠ 0 := by
    have : 1 + 1 / Real.sqrt 27 * E_T * Real.sqrt 27 = 1 + E_T := by
      field_simp [hsq_pos.ne']
    linarith
  rw [eqHarvest_apply]
  have hsimp :
      1 / Real.sqrt 27 * E_T *
          (1 * Real.sqrt 27 / (1 + 1 / Real.sqrt 27 * E_T * Real.sqrt 27)) ^ 2 =
        Real.sqrt 27 * E_T / (1 + E_T) ^ 2 := by
    field_simp [hsq_pos.ne']
  rw [hsimp, div_eq_div_iff (by positivity) (by norm_num)]
  have hfac :
      Real.sqrt 27 * E_T * 9 - 2 * Real.sqrt 27 * (1 + E_T) ^ 2 =
        -Real.sqrt 27 * (2 * E_T - 1) * (E_T - 2) := by ring
  constructor
  · intro heq
    have hprod : Real.sqrt 27 * (2 * E_T - 1) * (E_T - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact False.elim (hsq_pos.ne' h1)
      · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> ring

/-- Discriminant `Δ = 3.12` and exact root bounds (`≈ 0.49` and `≈ 2.03`, difference `≈ 1.54`)
for the rounded quadratic `1.15 E_T^2 - 2.9 E_T + 1.15 = 0` (lines 293–298 of `main.tex`). -/
theorem benchmark_rounded_quadratic_roots :
    let a : ℝ := 23 / 20
    let b : ℝ := -29 / 10
    let c : ℝ := 23 / 20
    let disc : ℝ := b ^ 2 - 4 * a * c
    let E_T1 : ℝ := (-b - Real.sqrt disc) / (2 * a)
    let E_T2 : ℝ := (-b + Real.sqrt disc) / (2 * a)
    disc = 78 / 25 ∧
    (1766 / 1000 < Real.sqrt disc ∧ Real.sqrt disc < 1767 / 1000) ∧
    (a * E_T1 ^ 2 + b * E_T1 + c = 0 ∧ a * E_T2 ^ 2 + b * E_T2 + c = 0) ∧
    (49 / 100 < E_T1 ∧ E_T1 < 50 / 100) ∧
    (202 / 100 < E_T2 ∧ E_T2 < 204 / 100) ∧
    (153 / 100 < E_T2 - E_T1 ∧ E_T2 - E_T1 < 155 / 100) := by
  intro a b c disc E_T1 E_T2
  have hdisc : disc = 78 / 25 := by
    dsimp [disc, a, b, c]
    norm_num
  have hsq_disc : Real.sqrt disc ^ 2 = 78 / 25 := by
    rw [hdisc, Real.sq_sqrt (by norm_num)]
  have hlow : (1766 / 1000 : ℝ) < Real.sqrt disc := by
    rw [hdisc, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1766 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhigh : Real.sqrt disc < (1767 / 1000 : ℝ) := by
    rw [hdisc, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1767 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr1 : a * E_T1 ^ 2 + b * E_T1 + c = 0 := by
    dsimp [E_T1, a, b, c] at hsq_disc ⊢
    linear_combination (5 / 23 : ℝ) * hsq_disc
  have hr2 : a * E_T2 ^ 2 + b * E_T2 + c = 0 := by
    dsimp [E_T2, a, b, c] at hsq_disc ⊢
    linear_combination (5 / 23 : ℝ) * hsq_disc
  have hden2a : (2 : ℝ) * a = 23 / 10 := by dsimp [a]; norm_num
  have hb1 : 49 / 100 < E_T1 ∧ E_T1 < 50 / 100 := by
    have hE1 : E_T1 = (29 / 10 - Real.sqrt disc) / (23 / 10) := by
      dsimp [E_T1, b]; rw [hden2a]; ring
    rw [hE1]
    constructor <;> linarith
  have hb2 : 202 / 100 < E_T2 ∧ E_T2 < 204 / 100 := by
    have hE2 : E_T2 = (29 / 10 + Real.sqrt disc) / (23 / 10) := by
      dsimp [E_T2, b]; rw [hden2a]; ring
    rw [hE2]
    constructor <;> linarith
  have hdiff_eq : E_T2 - E_T1 = 2 * Real.sqrt disc / (23 / 10) := by
    dsimp [E_T1, E_T2, b]
    rw [hden2a]
    ring
  have hdiff : 153 / 100 < E_T2 - E_T1 ∧ E_T2 - E_T1 < 155 / 100 := by
    rw [hdiff_eq]
    constructor <;> linarith
  exact ⟨hdisc, ⟨hlow, hhigh⟩, ⟨hr1, hr2⟩, hb1, hb2, hdiff⟩

/-- Cooperative effort profile `![1 / 4, 1 / 4]` yields strictly higher profit for BOTH companies
than the Nash equilibrium `![1, 1]`, so the Nash equilibrium payoff vector is not Pareto optimal
on the feasible payoff set (lines 300–302 of `main.tex`). -/
theorem benchmark_cooperative_pareto_improvement :
    let u := fishingPayoff 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27)
    let E_nash : Fin 2 → ℝ := ![1, 1]
    let E_coop : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    let payoffSet : Set (Fin 2 → ℝ) :=
      {v | ∃ E ∈ Set.pi Set.univ playerStrategySets, v = fun i ↦ u i E}
    (∀ i : Fin 2, u i E_nash < u i E_coop) ∧
      ¬ GameTheory.IsParetoOptimalOn payoffSet (fun i ↦ u i E_nash) := by
  intro u E_nash E_coop payoffSet
  have hsq_pos : 0 < Real.sqrt 27 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 27 ≠ 0 := hsq_pos.ne'
  have h_nash0 : u 0 E_nash = 2 / Real.sqrt 27 := by
    change player1Payoff 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27) 1 1 =
      2 / Real.sqrt 27
    rw [player1Payoff_apply, player1Harvest_apply]
    field_simp [hsq]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27)]
  have h_coop0 : u 0 E_coop = 11 / (4 * Real.sqrt 27) := by
    change player1Payoff 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27) (1 / 4) (1 / 4) =
      11 / (4 * Real.sqrt 27)
    rw [player1Payoff_apply, player1Harvest_apply]
    field_simp [hsq]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27)]
    norm_num
  have h_nash1 : u 1 E_nash = u 0 E_nash := by
    change player2Payoff 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27) 1 1 =
      player1Payoff 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27) 1 1
    rw [player2Payoff_eq_swap]
  have h_coop1 : u 1 E_coop = u 0 E_coop := by
    change player2Payoff 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27) (1 / 4) (1 / 4) =
      player1Payoff 1 (Real.sqrt 27) (1 / Real.sqrt 27) 1 (1 / Real.sqrt 27) (1 / 4) (1 / 4)
    rw [player2Payoff_eq_swap]
  have hstrict : ∀ i : Fin 2, u i E_nash < u i E_coop := by
    intro i
    fin_cases i
    · change u 0 E_nash < u 0 E_coop
      rw [h_nash0, h_coop0, div_lt_div_iff₀ hsq_pos (by positivity)]
      linarith
    · change u 1 E_nash < u 1 E_coop
      rw [h_nash1, h_coop1, h_nash0, h_coop0, div_lt_div_iff₀ hsq_pos (by positivity)]
      linarith
  refine ⟨hstrict, ?_⟩
  intro hpo
  rw [GameTheory.isParetoOptimalOn_iff] at hpo
  have hcoop_mem : (fun i ↦ u i E_coop) ∈ payoffSet := by
    refine ⟨E_coop, fun i _ ↦ ?_, rfl⟩
    fin_cases i <;> norm_num [playerStrategySets_apply, effortDomain_def, E_coop]
  have heq := hpo.2 (fun i ↦ u i E_coop) hcoop_mem (fun i ↦ (hstrict i).le)
  have h0_eq : u 0 E_coop = u 0 E_nash := congrFun heq 0
  linarith [hstrict 0]

end Papers.arxiv_1905_05823

end
