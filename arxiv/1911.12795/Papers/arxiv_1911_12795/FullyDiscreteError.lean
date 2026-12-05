module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Danumjaya, K. Balaje, "Discontinuous
   Galerkin Finite Element Methods for 1D Rosenau Equation", arXiv:1911.12795v1,
   https://arxiv.org/abs/1911.12795v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_12795.FullyDiscreteTruncation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fully Discrete Backward Euler Discrete Gronwall and Theorem 4.2 Error Estimates

This module completes Section 4.2 (Eq. (4.8) and Theorem 4.2) of Danumjaya and Balaje
(`arXiv:1911.12795v1`, `main.tex`, lines 854–919) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Mesh-, step-size-, and solution-independent constants**: `fullyDiscreteStepConst` and
   `fullyDiscreteGronwallConst`, with strict positivity `fullyDiscreteStepConst_pos` and
   `fullyDiscreteGronwallConst_pos`.
2. **Discrete Gronwall projection-error bound (Eq. (4.8))**:
   `fullyDiscrete_error_gronwall_le` sums the single-step recurrence `fullyDiscrete_step_E_le` and
   applies `implicit_discrete_gronwall_exp` under the step-size condition `K_step * Δt ≤ 1 / 2`
   and `(M : ℝ) * Δt ≤ T`.
3. **Repaired Theorem 4.2 (`fullyDiscrete_error_of_three_le` and
   `fullyDiscrete_error_of_five_le`)**:
   - for all `β ≥ 3`: optimal `O(h^{μ - 2} + Δt)` DG-energy error and
     `O(h^{μ + min 0 (β - 5) / 2} + Δt)` `L²` error (`μ = min(k + 1, s)`),
   - for `β ≥ 5`: optimal `O(h^{μ - 2} + Δt)` DG-energy error and optimal `O(h^μ + Δt)` `L²`
     error.

## Main declarations

* `fullyDiscreteStepConst`, `fullyDiscreteStepConst_pos`,
  `fullyDiscreteGronwallConst`, `fullyDiscreteGronwallConst_pos`
* `fullyDiscrete_error_gronwall_le`
* `fullyDiscrete_error_of_three_le`, `fullyDiscrete_error_of_five_le`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`, lines 854–919):
  - Eq. (4.8) (lines 880–908): `fullyDiscreteStepConst`, `fullyDiscreteGronwallConst`,
    `fullyDiscrete_error_gronwall_le`.
  - Theorem 4.2 (lines 854–865, 909–919): `fullyDiscrete_error_of_three_le`,
    `fullyDiscrete_error_of_five_le`.

## Formalization notes

* Eq. (4.8) (`main.tex`, lines 886, 892, 905): line 886 uses the refuted inverse
  inequality Lemma 3.2 to print `h^{2\min(k+1,s)+\beta-3}|||u|||_{H^s}^2` (replaced here
  by `h^{2\mu+\min 0(\beta-5)}`), line 892 prints `\|\sigma^{n+1}\|_{\mathcal{E}}^2` instead of
  `\|\sigma^{n+1}\|_{H^s}^2`, and line 905 omits the square on `\|\theta^{n+1}\|`.
* Theorem 4.2 (`main.tex`, lines 854–865, 911–915): without Lemma 3.2, `L²` optimality
  `O(h^\mu + \Delta t)` holds for `\beta \ge 5` (`fullyDiscrete_error_of_five_le`) and relaxes to
  `O(h^{\mu + (\beta - 5)/2} + \Delta t)` for `3 \le \beta < 5` (`fullyDiscrete_error_of_three_le`),
  under the step-size condition `K_step * \Delta t \le 1 / 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Mesh- and Step-Size-Independent Gronwall Constants -/

private lemma rpow_two_mu_le_min_fd {b a h μ β : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ max (b - a) 1)
    (hβ : 3 ≤ β) :
    h ^ (2 * μ) ≤ (max (b - a) 1) ^ (2 : ℝ) * h ^ (2 * μ + min 0 (β - 5)) := by
  have hmax_ge1 : 1 ≤ max (b - a) 1 := le_max_right _ _
  have hmin_neg : 0 ≤ -min 0 (β - 5) ∧ -min 0 (β - 5) ≤ 2 := by
    rcases le_total (β - 5) 0 with hle | hge
    · rw [min_eq_right hle]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_left hge]; norm_num
  have hs1 : h ^ (2 * μ) = h ^ (-min 0 (β - 5)) * h ^ (2 * μ + min 0 (β - 5)) := by
    rw [← Real.rpow_add hh_pos, add_comm (-min 0 (β - 5)), add_neg_cancel_right]
  rw [hs1]
  have hpow_le : h ^ (-min 0 (β - 5)) ≤ (max (b - a) 1) ^ (2 : ℝ) := calc
    h ^ (-min 0 (β - 5)) ≤ (max (b - a) 1) ^ (-min 0 (β - 5)) :=
      Real.rpow_le_rpow hh_pos.le hh_le hmin_neg.1
    _ ≤ (max (b - a) 1) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hmax_ge1 hmin_neg.2
  exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hh_pos.le _)

private lemma rpow_min_le_two_sub_fd {b a h μ β : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ max (b - a) 1)
    (hβ : 3 ≤ β) :
    h ^ (2 * μ + min 0 (β - 5)) ≤ (max (b - a) 1) ^ (4 : ℝ) * h ^ (2 * (μ - 2)) := by
  have hmax_ge1 : 1 ≤ max (b - a) 1 := le_max_right _ _
  have hgap : 0 ≤ 4 + min 0 (β - 5) ∧ 4 + min 0 (β - 5) ≤ 4 := by
    rcases le_total (β - 5) 0 with hle | hge
    · rw [min_eq_right hle]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_left hge]; norm_num
  have hs1 : h ^ (2 * μ + min 0 (β - 5)) =
      h ^ (4 + min 0 (β - 5)) * h ^ (2 * (μ - 2)) := by
    rw [← Real.rpow_add hh_pos]; congr 1; ring
  rw [hs1]
  have hpow_le : h ^ (4 + min 0 (β - 5)) ≤ (max (b - a) 1) ^ (4 : ℝ) := calc
    h ^ (4 + min 0 (β - 5)) ≤ (max (b - a) 1) ^ (4 + min 0 (β - 5)) :=
      Real.rpow_le_rpow hh_pos.le hh_le hgap.1
    _ ≤ (max (b - a) 1) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hmax_ge1 hgap.2
  exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hh_pos.le _)

/-- Explicit time-step restriction constant `K_step = 4 (1 + C_nl * M_f)` for backward Euler
error convergence, independent of `N`, `x`, `h`, `Δt`, `M`, `f`, `u`, and `U`. -/
def fullyDiscreteStepConst (k : ℕ) (hk : 3 ≤ k)
    {a b γ β σ₀ σ₁ s : ℝ} (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀)
    (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s) (M_f : ℝ) : ℝ :=
  let C_nl := (abs_brokenNonlinDiffPair_error_le k hk hab hγ_pos hβ hσ₀ hσ₁ hs).choose
  4 * (1 + C_nl * M_f)

/-- Positivity of `fullyDiscreteStepConst`. -/
theorem fullyDiscreteStepConst_pos (k : ℕ) (hk : 3 ≤ k) {a b γ β σ₀ σ₁ s M_f : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (hs : 7 / 2 < s) (hMf : 0 ≤ M_f) :
    0 < fullyDiscreteStepConst k hk hab hγ_pos hβ hσ₀ hσ₁ hs M_f := by
  dsimp only [fullyDiscreteStepConst]
  have hCnl := (abs_brokenNonlinDiffPair_error_le k hk hab hγ_pos hβ hσ₀ hσ₁ hs).choose_spec.1
  positivity

/-- Explicit mesh-, step-size-, and solution-independent Gronwall constant for
`fullyDiscrete_error_gronwall_le`. -/
def fullyDiscreteGronwallConst (k : ℕ) (hk : 3 ≤ k)
    {a b γ β σ₀ σ₁ s : ℝ} (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀)
    (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s) (M_f T : ℝ) : ℝ :=
  let K_step := fullyDiscreteStepConst k hk hab hγ_pos hβ hσ₀ hσ₁ hs M_f
  let C_L2 := (exists_wheeler_L2_error_le (a := a) (b := b) hk hs hγ_pos hβ hσ₀ hσ₁).choose
  let C_nl := (abs_brokenNonlinDiffPair_error_le k hk hab hγ_pos hβ hσ₀ hσ₁ hs).choose
  let C_bg := (abs_rosenauBilinear_global_poly_le hab hγ_pos hβ hσ₀ hσ₁ hs).choose
  let K_h2 := (max (b - a) 1) ^ (2 : ℝ)
  let K_h4 := (max (b - a) 1) ^ (4 : ℝ)
  let C_r := max (C_L2 * K_h2 + 2 * C_nl * M_f * (2 + 2 * T ^ 2)) (1 + C_bg ^ 2)
  (4 * Real.exp (2 * K_step * T) * C_r) * K_h4

/-- Positivity of `fullyDiscreteGronwallConst`. -/
theorem fullyDiscreteGronwallConst_pos (k : ℕ) (hk : 3 ≤ k) {a b γ β σ₀ σ₁ s : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (hs : 7 / 2 < s) (M_f T : ℝ) :
    0 < fullyDiscreteGronwallConst k hk hab hγ_pos hβ hσ₀ hσ₁ hs M_f T := by
  dsimp only [fullyDiscreteGronwallConst]
  set C_L2 := (exists_wheeler_L2_error_le (a := a) (b := b) hk hs hγ_pos hβ hσ₀ hσ₁).choose
  set C_nl := (abs_brokenNonlinDiffPair_error_le k hk hab hγ_pos hβ hσ₀ hσ₁ hs).choose
  set C_bg := (abs_rosenauBilinear_global_poly_le hab hγ_pos hβ hσ₀ hσ₁ hs).choose
  have hmax : 0 < max (b - a) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKh4 : 0 < (max (b - a) 1) ^ (4 : ℝ) := Real.rpow_pos_of_pos hmax _
  have hCr :
      0 < max (C_L2 * (max (b - a) 1) ^ (2 : ℝ) + 2 * C_nl * M_f * (2 + 2 * T ^ 2))
        (1 + C_bg ^ 2) :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  positivity

private lemma timeGrid_mem_Icc {T Δt : ℝ} {M : ℕ} (hΔt : 0 < Δt)
    (hT_grid : (M : ℝ) * Δt ≤ T) {t : ℕ → ℝ} (ht0 : t 0 = 0)
    (ht_step : ∀ n < M, t (n + 1) = t n + Δt) :
    ∀ n ≤ M, t n = (n : ℝ) * Δt ∧ t n ∈ Icc 0 T := by
  intro n hn
  have hformula : t n = (n : ℝ) * Δt := by
    induction n with
    | zero => simp [ht0]
    | succ j ih =>
      rw [ht_step j (Nat.lt_of_succ_le hn), ih (Nat.le_of_succ_le hn)]
      push_cast; ring
  refine ⟨hformula, ?_, ?_⟩
  · rw [hformula]; positivity
  · rw [hformula]
    have hn_le : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hn
    exact (mul_le_mul_of_nonneg_right hn_le hΔt.le).trans hT_grid

/-! ### 2. Discrete Gronwall Bound (`eqNo:11`) and Repaired Theorem 4.2 -/

/-- **Fully discrete projection-error Gronwall bound (Eq. (4.8)–Theorem 4.2)**:
for any `γ`-quasi-uniform mesh (`3 ≤ β`, `7 / 2 < s`, `3 ≤ k`), coercive `(σ₀, σ₁)`, `|f'| ≤ M_f`,
`0 < T`, step size `0 < Δt` satisfying `K_step * Δt ≤ 1 / 2` and `(M : ℝ) * Δt ≤ T`, and initial
projection `U 0 = wheelerProj (u 0)`, `θ^n = U^n - wheelerProj (u(t_n))` satisfies
`‖θ^n‖² ≤ C (h^{2μ + min 0 (β - 5)} ∫_0^T (‖u‖_{H^s}² + ‖u_t‖_{H^s}²) + Δt² ∫_0^T ‖u_{tt}‖_{H^s}²)`
and
`‖θ^n‖_ℰ² ≤ C (h^{2(μ - 2)} ∫_0^T (‖u‖_{H^s}² + ‖u_t‖_{H^s}²) + Δt² ∫_0^T ‖u_{tt}‖_{H^s}²)`. -/
theorem fullyDiscrete_error_gronwall_le (k : ℕ) (hk : 3 ≤ k)
    {a b γ β σ₀ σ₁ s M_f T : ℝ} (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀)
    (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s) (hMf : 0 ≤ M_f) (hT : 0 < T)
    {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b)
    (hγ : IsQuasiUniform hx γ)
    (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
      (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤ rosenauBilinear hx β σ₀ σ₁ v.1 v.1)
    {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hf_cd : ContDiff ℝ 1 f)
    (hf'_bd : ∀ y, |f' y| ≤ M_f) {u u_t u_tt : ℝ → IntervalHs a b s}
    (hu_cl : ∀ τ : ℝ, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u τ))
    (hudiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ)) (𝓝[≠] τ) (𝓝 0))
    (hutdiff : ∀ τ ∈ Icc 0 T,
      Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u_t r - u_t τ) - u_tt τ)) (𝓝[≠] τ) (𝓝 0))
    (hu_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u τ)) volume 0 T)
    (hut_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_t τ)) volume 0 T)
    (hutt_int : IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_tt τ)) volume 0 T)
    (hweak : ∀ τ ∈ Icc 0 T, IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_t τ))
      (brokenFluxDeriv hx hf_cd (brokenHsOfGlobal hx s (u τ))))
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hΔt_step : fullyDiscreteStepConst k hk hab hγ_pos hβ hσ₀ hσ₁ hs M_f * Δt ≤ 1 / 2)
    {M : ℕ} (hT_grid : (M : ℝ) * Δt ≤ T) {t : ℕ → ℝ} (ht0 : t 0 = 0)
    (ht_step : ∀ n < M, t (n + 1) = t n + Δt) {U : ℕ → BrokenHsPolySpace hx s k}
    (hbe : IsBackwardEulerSol hx β σ₀ σ₁ f' Δt M U)
    (hinit : U 0 = wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u 0)) {n : ℕ} (hn : n ≤ M) :
    let μ := min ((k : ℝ) + 1) s
    let C := fullyDiscreteGronwallConst k hk hab hγ_pos hβ hσ₀ hσ₁ hs M_f T
    let θ_n := U n - wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u (t n))
    let I_T := ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))
    let I_tt := ∫ τ in (0 : ℝ)..T, intervalHsNormSq (u_tt τ)
    ‖θ_n.1.1‖ ^ 2 ≤ C * ((meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T + Δt ^ 2 * I_tt) ∧
    rosenauEnergyNormSq hx β σ₀ σ₁ θ_n.1 ≤
      C * ((meshSize hx) ^ (2 * (μ - 2)) * I_T + Δt ^ 2 * I_tt) := by
  intro μ C_tot θ_n I_T I_tt
  obtain ⟨hCL2_pos, hL2_all⟩ :=
    (exists_wheeler_L2_error_le (a := a) (b := b) hk hs hγ_pos hβ hσ₀ hσ₁).choose_spec
  obtain ⟨hCnl_pos, hnl_all⟩ :=
    (abs_brokenNonlinDiffPair_error_le k hk hab hγ_pos hβ hσ₀ hσ₁ hs).choose_spec
  obtain ⟨_hCbg_pos, hbg_all⟩ :=
    (abs_rosenauBilinear_global_poly_le hab hγ_pos hβ hσ₀ hσ₁ hs).choose_spec
  set C_L2 := (exists_wheeler_L2_error_le (a := a) (b := b) hk hs hγ_pos hβ hσ₀ hσ₁).choose
  set C_nl := (abs_brokenNonlinDiffPair_error_le k hk hab hγ_pos hβ hσ₀ hσ₁ hs).choose
  set C_bg := (abs_rosenauBilinear_global_poly_le hab hγ_pos hβ hσ₀ hσ₁ hs).choose
  set K_step := fullyDiscreteStepConst k hk hab hγ_pos hβ hσ₀ hσ₁ hs M_f
  have hKstep_eq : K_step = 4 * (1 + C_nl * M_f) := rfl
  have hKstep_pos : 0 < K_step :=
    fullyDiscreteStepConst_pos k hk hab hγ_pos hβ hσ₀ hσ₁ hs hMf
  have hmax_pos : 0 < max (b - a) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set K_h2 := (max (b - a) 1) ^ (2 : ℝ)
  set K_h4 := (max (b - a) 1) ^ (4 : ℝ)
  have h1_le_Kh4 : 1 ≤ K_h4 := Real.one_le_rpow (le_max_right _ _) (by norm_num)
  set C_r := max (C_L2 * K_h2 + 2 * C_nl * M_f * (2 + 2 * T ^ 2)) (1 + C_bg ^ 2)
  have hCr_pos : 0 < C_r := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set C_base : ℝ := 4 * Real.exp (2 * K_step * T) * C_r
  have hC_tot_eq : C_tot = C_base * K_h4 := rfl
  have hCbase_pos : 0 < C_base := by positivity
  have hh_pos := meshSize_pos hx
  have hh_le : meshSize hx ≤ max (b - a) 1 := (meshSize_le_sub hx).trans (le_max_left _ _)
  have hf'_cont : Continuous f' := by
    simpa only [show deriv f = f' from funext fun y ↦ (hf y).deriv] using
      hf_cd.continuous_deriv le_rfl
  let θ : ℕ → BrokenHsPolySpace hx s k := fun m ↦
    U m - wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u (t m))
  let E : ℕ → ℝ := fun m ↦ ‖(θ m).1.1‖ ^ 2 + rosenauBilinear hx β σ₀ σ₁ (θ m).1 (θ m).1
  have hE_lo : ∀ m : ℕ,
      ‖(θ m).1.1‖ ^ 2 + (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ (θ m).1 ≤ E m :=
    fun m ↦ by linarith only [hcoerc (θ m)]
  have hE_nn : ∀ m : ℕ, 0 ≤ E m := fun m ↦ by
    linarith only [hE_lo m, sq_nonneg ‖(θ m).1.1‖,
      rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le (θ m).1]
  have hE0 : E 0 = 0 := by
    have hθ0 : θ 0 = 0 := by dsimp only [θ]; rw [ht0, hinit]; exact sub_self _
    dsimp only [E]; simp [hθ0]
  have hgrid := timeGrid_mem_Icc hΔt hT_grid ht0 ht_step
  have hstep_E : ∀ j < M,
      E (j + 1) - E j ≤
        C_L2 * (meshSize hx) ^ (2 * μ) *
            (∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_t τ)) +
          2 * C_nl * M_f * Δt * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
            intervalHsNormSq (u (t (j + 1))) +
          (1 + C_bg ^ 2) * Δt ^ 2 *
            (∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_tt τ)) +
          K_step * Δt * E (j + 1) := fun j hj ↦ by
    have h := fullyDiscrete_step_E_le k hσ₀ hσ₁ hs hMf hx hcoerc hf hf_cd hu_cl
      hudiff hutdiff hut_int hutt_int hweak hΔt ht_step (fun m hm ↦ (hgrid m hm).2) hbe
      hCL2_pos.le hCnl_pos.le (fun w hw ↦ hL2_all hx hγ hcoerc w hw)
      (fun w hw u_h ↦ hnl_all hx hγ hcoerc hMf hf hf'_cont hf'_bd w hw u_h)
      (fun σ hσ v ↦ hbg_all hx hγ σ hσ v) hj
    rwa [← hKstep_eq] at h
  let R_tot : ℝ := C_r * ((meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T + Δt ^ 2 * I_tt)
  have hI_T_nn : 0 ≤ I_T := intervalIntegral.integral_nonneg hT.le fun _ _ ↦
    add_nonneg (intervalHsNormSq_nonneg _) (intervalHsNormSq_nonneg _)
  have hI_tt_nn : 0 ≤ I_tt := intervalIntegral.integral_nonneg hT.le fun _ _ ↦
    intervalHsNormSq_nonneg _
  have hR_tot_nn : 0 ≤ R_tot := by
    have := Real.rpow_nonneg hh_pos.le (2 * μ + min 0 (β - 5))
    positivity
  have hEn_bd : E n ≤ 2 * Real.exp (2 * K_step * T) * R_tot := by
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [hE0]; positivity
    · have hineq : ∀ m, 1 ≤ m → m ≤ M →
          E m ≤ 1 * R_tot + K_step * Δt * ∑ i ∈ Finset.Icc 1 m, E i := by
        intro m _hm1 hmM
        have htele : E m = ∑ j ∈ Finset.range m, (E (j + 1) - E j) := by
          have := (Finset.sum_range_sub E m).symm
          linarith only [hE0, this]
        have hsum_step : ∑ j ∈ Finset.range m, (E (j + 1) - E j) ≤
            (∑ j ∈ Finset.range m, C_L2 * (meshSize hx) ^ (2 * μ) *
              ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_t τ)) +
            (∑ j ∈ Finset.range m, 2 * C_nl * M_f * Δt *
              (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq (u (t (j + 1)))) +
            (∑ j ∈ Finset.range m, (1 + C_bg ^ 2) * Δt ^ 2 *
              ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_tt τ)) +
            K_step * Δt * ∑ i ∈ Finset.Icc 1 m, E i := by
          have h1 : ∑ j ∈ Finset.range m, (E (j + 1) - E j) ≤
              ∑ j ∈ Finset.range m,
                ((C_L2 * (meshSize hx) ^ (2 * μ) *
                    (∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_t τ)) +
                  2 * C_nl * M_f * Δt * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
                    intervalHsNormSq (u (t (j + 1))) +
                  (1 + C_bg ^ 2) * Δt ^ 2 *
                    (∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_tt τ))) +
                  K_step * Δt * E (j + 1)) :=
            Finset.sum_le_sum fun j hj ↦ hstep_E j ((Finset.mem_range.mp hj).trans_le hmM)
          have hbij : ∑ j ∈ Finset.range m, K_step * Δt * E (j + 1) =
              K_step * Δt * ∑ i ∈ Finset.Icc 1 m, E i := by
            rw [← Finset.mul_sum, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
            simp only [Order.succ_eq_add_one, Nat.add_sub_cancel, add_comm 1]
          simp only [Finset.sum_add_distrib, hbij] at h1
          exact h1
        have htm_mem := (hgrid m hmM).2
        have hsum_ut : ∑ j ∈ Finset.range m,
              ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_t τ) ≤ I_T := by
          have hadj := intervalIntegral.sum_integral_adjacent_intervals (n := m)
            (a := t) (f := fun τ ↦ intervalHsNormSq (u_t τ)) (μ := volume) fun j hj ↦
              hut_int.mono_set (uIcc_subset_uIcc
                (mem_uIcc.mpr (Or.inl (hgrid j (Nat.lt_of_lt_of_le hj hmM).le).2))
                (mem_uIcc.mpr (Or.inl (hgrid (j + 1) (Nat.le_trans hj hmM)).2)))
          rw [hadj, ht0]
          have hmono : ∫ τ in (0 : ℝ)..(t m), intervalHsNormSq (u_t τ) ≤
              ∫ τ in (0 : ℝ)..T, intervalHsNormSq (u_t τ) :=
            intervalIntegral.integral_mono_interval le_rfl htm_mem.1 htm_mem.2
              (ae_of_all _ fun _ ↦ intervalHsNormSq_nonneg _) hut_int
          have hle_sum : ∫ τ in (0 : ℝ)..T, intervalHsNormSq (u_t τ) ≤ I_T := by
            dsimp only [I_T]
            rw [intervalIntegral.integral_add hu_int hut_int]
            have hnn : 0 ≤ ∫ τ in (0 : ℝ)..T, intervalHsNormSq (u τ) :=
              intervalIntegral.integral_nonneg hT.le fun τ _ ↦ intervalHsNormSq_nonneg (u τ)
            linarith only [hnn]
          exact hmono.trans hle_sum
        have hsum_utt : ∑ j ∈ Finset.range m,
              ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_tt τ) ≤ I_tt := by
          have hadj := intervalIntegral.sum_integral_adjacent_intervals (n := m)
            (a := t) (f := fun τ ↦ intervalHsNormSq (u_tt τ)) (μ := volume) fun j hj ↦
              hutt_int.mono_set (uIcc_subset_uIcc
                (mem_uIcc.mpr (Or.inl (hgrid j (Nat.lt_of_lt_of_le hj hmM).le).2))
                (mem_uIcc.mpr (Or.inl (hgrid (j + 1) (Nat.le_trans hj hmM)).2)))
          rw [hadj, ht0]
          exact intervalIntegral.integral_mono_interval le_rfl htm_mem.1 htm_mem.2
            (ae_of_all _ fun _ ↦ intervalHsNormSq_nonneg _) hutt_int
        have hsum_u : ∑ j ∈ Finset.range m, Δt * intervalHsNormSq (u (t (j + 1))) ≤
            (2 + 2 * T ^ 2) * I_T := by
          have hpt_u : ∀ j ∈ Finset.range m,
              Δt * intervalHsNormSq (u (t (j + 1))) ≤ Δt * ((2 / T + 2 * T) * I_T) :=
            fun j hj ↦ mul_le_mul_of_nonneg_left
              (intervalHsNormSq_eval_le_integral hT hudiff hu_int hut_int
                (hgrid (j + 1) ((Finset.mem_range.mp hj).trans_le hmM)).2)
              hΔt.le
          have hcard : (m : ℝ) * Δt ≤ T := by
            have hm_le : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hmM
            exact (mul_le_mul_of_nonneg_right hm_le hΔt.le).trans hT_grid
          have hid : T * (2 / T + 2 * T) = 2 + 2 * T ^ 2 := by
            field_simp [hT.ne']
          calc ∑ j ∈ Finset.range m, Δt * intervalHsNormSq (u (t (j + 1)))
              ≤ ∑ _j ∈ Finset.range m, Δt * ((2 / T + 2 * T) * I_T) :=
                Finset.sum_le_sum hpt_u
            _ = (m : ℝ) * Δt * ((2 / T + 2 * T) * I_T) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            _ ≤ T * ((2 / T + 2 * T) * I_T) :=
                mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) hI_T_nn)
            _ = (2 + 2 * T ^ 2) * I_T := by rw [← mul_assoc, hid]
        have h2mu := rpow_two_mu_le_min_fd hh_pos hh_le hβ (μ := μ)
        have hp1 : ∑ j ∈ Finset.range m, C_L2 * (meshSize hx) ^ (2 * μ) *
              ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_t τ) ≤
            (C_L2 * K_h2) * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T := by
          rw [← Finset.mul_sum]
          calc C_L2 * (meshSize hx) ^ (2 * μ) *
                ∑ j ∈ Finset.range m, ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_t τ)
              ≤ C_L2 * (meshSize hx) ^ (2 * μ) * I_T :=
                mul_le_mul_of_nonneg_left hsum_ut
                  (mul_nonneg hCL2_pos.le (Real.rpow_nonneg hh_pos.le _))
            _ ≤ C_L2 * (K_h2 * (meshSize hx) ^ (2 * μ + min 0 (β - 5))) * I_T :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2mu hCL2_pos.le) hI_T_nn
            _ = (C_L2 * K_h2) * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T := by ring
        have hp2 : ∑ j ∈ Finset.range m, 2 * C_nl * M_f * Δt *
              (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq (u (t (j + 1))) ≤
            (2 * C_nl * M_f * (2 + 2 * T ^ 2)) *
              (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T := by
          have heq_sum : ∑ j ∈ Finset.range m, 2 * C_nl * M_f * Δt *
                (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * intervalHsNormSq (u (t (j + 1))) =
              2 * C_nl * M_f * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) *
                ∑ j ∈ Finset.range m, Δt * intervalHsNormSq (u (t (j + 1))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [heq_sum]
          have hnn : 0 ≤ 2 * C_nl * M_f * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) :=
            mul_nonneg (by positivity) (Real.rpow_nonneg hh_pos.le _)
          exact (mul_le_mul_of_nonneg_left hsum_u hnn).trans_eq (by ring)
        have hp3 : ∑ j ∈ Finset.range m, (1 + C_bg ^ 2) * Δt ^ 2 *
              ∫ τ in (t j)..(t (j + 1)), intervalHsNormSq (u_tt τ) ≤
            (1 + C_bg ^ 2) * Δt ^ 2 * I_tt := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum_utt (by positivity)
        have htot_R : (C_L2 * K_h2 + 2 * C_nl * M_f * (2 + 2 * T ^ 2)) *
              (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T +
              (1 + C_bg ^ 2) * Δt ^ 2 * I_tt ≤ 1 * R_tot := by
          have h1 : C_L2 * K_h2 + 2 * C_nl * M_f * (2 + 2 * T ^ 2) ≤ C_r := le_max_left _ _
          have h2 : 1 + C_bg ^ 2 ≤ C_r := le_max_right _ _
          have hnn1 : 0 ≤ (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T :=
            mul_nonneg (Real.rpow_nonneg hh_pos.le _) hI_T_nn
          have hnn2 : 0 ≤ Δt ^ 2 * I_tt := mul_nonneg (sq_nonneg _) hI_tt_nn
          have h1' := mul_le_mul_of_nonneg_right h1 hnn1
          have h2' := mul_le_mul_of_nonneg_right h2 hnn2
          have hfac : (C_L2 * K_h2 + 2 * C_nl * M_f * (2 + 2 * T ^ 2)) *
                (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T =
              (C_L2 * K_h2 + 2 * C_nl * M_f * (2 + 2 * T ^ 2)) *
                ((meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T) := by ring
          have hfacR : 1 * R_tot =
              C_r * ((meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T) +
                C_r * (Δt ^ 2 * I_tt) := by dsimp [R_tot]; ring
          linarith only [h1', h2', hfac, hfacR]
        have hfac1 : (C_L2 * K_h2) * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T +
              (2 * C_nl * M_f * (2 + 2 * T ^ 2)) *
                (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T =
            (C_L2 * K_h2 + 2 * C_nl * M_f * (2 + 2 * T ^ 2)) *
              (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T := by ring
        linarith only [htele, hsum_step, hp1, hp2, hp3, htot_R, hfac1]
      have hgron := implicit_discrete_gronwall_exp (A := E) (R := fun _ ↦ R_tot) (C₀ := 1)
        (C₁ := K_step) (k := Δt) (m := n) (J := M) hE_nn hR_tot_nn
        (fun _ _ _ _ _ ↦ le_rfl) zero_le_one hKstep_pos.le hΔt.le hΔt_step hineq hn1 hn
      have hexp : Real.exp (2 * K_step * Δt * (M : ℝ)) ≤ Real.exp (2 * K_step * T) :=
        Real.exp_le_exp.mpr (by
          linarith only [mul_le_mul_of_nonneg_left hT_grid (by positivity : 0 ≤ 2 * K_step)])
      have hmul := mul_le_mul_of_nonneg_left hexp (mul_nonneg zero_le_two hR_tot_nn)
      exact (hgron.trans_eq (by ring)).trans (hmul.trans_eq (by ring))
  have hE_base : 2 * E n ≤
      C_base * ((meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T + Δt ^ 2 * I_tt) := by
    calc 2 * E n ≤ 2 * (2 * Real.exp (2 * K_step * T) * R_tot) := by linarith only [hEn_bd]
      _ = C_base * ((meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T + Δt ^ 2 * I_tt) := by
          dsimp [C_base, R_tot]; ring
  have hL2_le : ‖(θ n).1.1‖ ^ 2 ≤ 2 * E n :=
    by linarith only [hE_lo n, rosenauEnergyNormSq_nonneg hx β hσ₀.le hσ₁.le (θ n).1,
      sq_nonneg ‖(θ n).1.1‖]
  have hEn_le : rosenauEnergyNormSq hx β σ₀ σ₁ (θ n).1 ≤ 2 * E n :=
    by linarith only [hE_lo n, sq_nonneg ‖(θ n).1.1‖]
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T + Δt ^ 2 * I_tt :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg hh_pos.le _) hI_T_nn)
        (mul_nonneg (sq_nonneg _) hI_tt_nn)
    calc ‖(θ n).1.1‖ ^ 2 ≤ 2 * E n := hL2_le
      _ ≤ (C_base * 1) * ((meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T + Δt ^ 2 * I_tt) := by
          simpa only [mul_one] using hE_base
      _ ≤ (C_base * K_h4) * ((meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T + Δt ^ 2 * I_tt) := by
          gcongr
      _ = C_tot * ((meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T + Δt ^ 2 * I_tt) := by
          rw [hC_tot_eq]
  · have hmin_to_2sub := rpow_min_le_two_sub_fd hh_pos hh_le hβ (μ := μ)
    have hdt_le : Δt ^ 2 * I_tt ≤ K_h4 * (Δt ^ 2 * I_tt) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right h1_le_Kh4 (mul_nonneg (sq_nonneg _) hI_tt_nn)
    have h2_le : (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T + Δt ^ 2 * I_tt ≤
        K_h4 * ((meshSize hx) ^ (2 * (μ - 2)) * I_T + Δt ^ 2 * I_tt) := by
      have h1 : (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T ≤
          K_h4 * ((meshSize hx) ^ (2 * (μ - 2)) * I_T) :=
        (mul_le_mul_of_nonneg_right hmin_to_2sub hI_T_nn).trans_eq (by ring)
      linarith only [h1, hdt_le]
    calc rosenauEnergyNormSq hx β σ₀ σ₁ (θ n).1 ≤ 2 * E n := hEn_le
      _ ≤ C_base * ((meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T + Δt ^ 2 * I_tt) := hE_base
      _ ≤ C_base * (K_h4 * ((meshSize hx) ^ (2 * (μ - 2)) * I_T + Δt ^ 2 * I_tt)) :=
          mul_le_mul_of_nonneg_left h2_le hCbase_pos.le
      _ = C_tot * ((meshSize hx) ^ (2 * (μ - 2)) * I_T + Δt ^ 2 * I_tt) := by
          rw [hC_tot_eq]; ring

private lemma sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-- **Repaired Theorem 4.2 (fully discrete error estimate for `3 ≤ β`)**: under `3 ≤ k`,
`7 / 2 < s`, `a < b`, `0 < γ`, `3 ≤ β`, `0 < σ₀, σ₁`, `0 ≤ M_f`, and `0 < T`, there exist
mesh- and step-size-independent constants `K_step > 0` and `C > 0` such that for any
`γ`-quasi-uniform mesh `hx`, coercive bilinear form `hcoerc`, flux `f ∈ C¹(ℝ)` with `|f'| ≤ M_f`,
clamped weak solution `(u, u_t, u_tt)`, time step `0 < Δt` with `K_step * Δt ≤ 1 / 2`, uniform
grid `t 0 = 0`, `t (n + 1) = t n + Δt`, `(M : ℝ) * Δt ≤ T`, and backward Euler solution `U`
with `U 0 = wheelerProj (u 0)`, the error `e^n = u(t_n) - U^n` satisfies for all `n ≤ M`:
- `‖e^n‖_ℰ ≤ C (h^{μ - 2} (∫_0^T (‖u‖_{H^s}² + ‖u_t‖_{H^s}²))^{1/2} +`
  `Δt (∫_0^T ‖u_{tt}‖_{H^s}²)^{1/2})`,
- `‖e^n‖_{L²} ≤ C (h^{μ + min 0 (β - 5) / 2} (∫_0^T (‖u‖_{H^s}² + ‖u_t‖_{H^s}²))^{1/2} +`
  `Δt (∫_0^T ‖u_{tt}‖_{H^s}²)^{1/2})`. -/
theorem fullyDiscrete_error_of_three_le (k : ℕ) (hk : 3 ≤ k) {a b γ β σ₀ σ₁ s M_f T : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s)
    (hMf : 0 ≤ M_f) (hT : 0 < T) :
    let μ := min ((k : ℝ) + 1) s
    ∃ K_step > 0, ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
      (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
        (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
          rosenauBilinear hx β σ₀ σ₁ v.1 v.1) →
      ∀ {f f' : ℝ → ℝ} (_hf : ∀ y, HasDerivAt f (f' y) y)
        (_hf_cd : ContDiff ℝ 1 f) (_hf'_bd : ∀ y, |f' y| ≤ M_f)
        {u u_t u_tt : ℝ → IntervalHs a b s},
        (∀ τ : ℝ, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u τ)) →
        (∀ τ ∈ Icc 0 T,
          Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ))
            (𝓝[≠] τ) (𝓝 0)) →
        (∀ τ ∈ Icc 0 T,
          Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u_t r - u_t τ) - u_tt τ))
            (𝓝[≠] τ) (𝓝 0)) →
        IntervalIntegrable (fun τ ↦ intervalHsNormSq (u τ)) volume 0 T →
        IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_t τ)) volume 0 T →
        IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_tt τ)) volume 0 T →
        (∀ τ ∈ Icc 0 T, IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_t τ))
          (brokenFluxDeriv hx _hf_cd (brokenHsOfGlobal hx s (u τ)))) →
        ∀ {Δt : ℝ} (_hΔt : 0 < Δt) (_hΔt_step : K_step * Δt ≤ 1 / 2)
          {M : ℕ} (_hT_grid : (M : ℝ) * Δt ≤ T)
          {t : ℕ → ℝ} (_ht0 : t 0 = 0) (_ht_step : ∀ n < M, t (n + 1) = t n + Δt)
          {U : ℕ → BrokenHsPolySpace hx s k},
          IsBackwardEulerSol hx β σ₀ σ₁ f' Δt M U →
          U 0 = wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u 0) →
          ∀ n ≤ M,
            let e_n := brokenHsOfGlobal hx s (u (t n)) - (U n).1
            rosenauEnergyNorm hx β σ₀ σ₁ e_n ≤
              C * ((meshSize hx) ^ (μ - 2) *
                Real.sqrt (∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))) +
                Δt * Real.sqrt (∫ τ in (0 : ℝ)..T, intervalHsNormSq (u_tt τ))) ∧
            ‖e_n.1‖ ≤
              C * ((meshSize hx) ^ (μ + min 0 (β - 5) / 2) *
                Real.sqrt (∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))) +
                Δt * Real.sqrt (∫ τ in (0 : ℝ)..T, intervalHsNormSq (u_tt τ))) := by
  intro μ
  set K_step := fullyDiscreteStepConst k hk hab hγ_pos hβ hσ₀ hσ₁ hs M_f
  have hKstep_pos : 0 < K_step :=
    fullyDiscreteStepConst_pos k hk hab hγ_pos hβ hσ₀ hσ₁ hs hMf
  set C_G := fullyDiscreteGronwallConst k hk hab hγ_pos hβ hσ₀ hσ₁ hs M_f T
  have hCG_pos : 0 < C_G :=
    fullyDiscreteGronwallConst_pos k hk hab hγ_pos hβ hσ₀ hσ₁ hs M_f T
  obtain ⟨C_en, hCen_pos, hen⟩ := exists_wheeler_energy_error_le hk hs hγ_pos hβ hσ₀ hσ₁
  obtain ⟨C_L2, hCL2_pos, hL2⟩ := exists_wheeler_L2_error_le hk hs hγ_pos hβ hσ₀ hσ₁
  set K_sob : ℝ := 2 / T + 2 * T
  set K_h2 : ℝ := (max (b - a) 1) ^ (2 : ℝ)
  set C_en_tot : ℝ := Real.sqrt (2 * C_en * K_sob + 2 * C_G)
  set C_L2_tot : ℝ := Real.sqrt (C_L2 * K_h2 * K_sob) + Real.sqrt C_G
  set C : ℝ := max C_en_tot C_L2_tot
  have hCen_tot_pos : 0 < C_en_tot := Real.sqrt_pos.mpr (by positivity)
  have hC_pos : 0 < C := lt_of_lt_of_le hCen_tot_pos (le_max_left _ _)
  refine ⟨K_step, hKstep_pos, C, hC_pos, fun {N} _ {x} hx hγ hcoerc {f f'} hf hf_cd hf'_bd
      {u u_t u_tt} hu_cl hudiff hutdiff hu_int hut_int hutt_int hweak {Δt} hΔt hΔt_step
      {M} hT_grid {t} ht0 ht_step {U} hbe hinit n hn ↦ ?_⟩
  intro e_n
  have hh_pos := meshSize_pos hx
  have hh_le : meshSize hx ≤ max (b - a) 1 := (meshSize_le_sub hx).trans (le_max_left _ _)
  have htn_mem := (timeGrid_mem_Icc hΔt hT_grid ht0 ht_step n hn).2
  set u_tilde_n := wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u (t n))
  set η_n : BrokenHs hx s := brokenHsOfGlobal hx s (u (t n)) - u_tilde_n.1
  set θ_n : BrokenHsPolySpace hx s k := U n - u_tilde_n
  have he_eq : e_n = η_n - θ_n.1 := by dsimp [e_n, η_n, θ_n]; abel
  obtain ⟨hθ_L2, hθ_en⟩ := fullyDiscrete_error_gronwall_le k hk hab hγ_pos hβ hσ₀ hσ₁ hs hMf hT
    hx hγ hcoerc hf hf_cd hf'_bd hu_cl hudiff hutdiff hu_int hut_int hutt_int hweak hΔt hΔt_step
    hT_grid ht0 ht_step hbe hinit hn
  have hu_eval := intervalHsNormSq_eval_le_integral hT hudiff hu_int hut_int htn_mem
  set I_T := ∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))
  set I_tt := ∫ τ in (0 : ℝ)..T, intervalHsNormSq (u_tt τ)
  change ‖θ_n.1.1‖ ^ 2 ≤ C_G * ((meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T + Δt ^ 2 * I_tt)
    at hθ_L2
  change rosenauEnergyNormSq hx β σ₀ σ₁ θ_n.1 ≤
    C_G * ((meshSize hx) ^ (2 * (μ - 2)) * I_T + Δt ^ 2 * I_tt) at hθ_en
  have hI_T_nn : 0 ≤ I_T := intervalIntegral.integral_nonneg hT.le fun _ _ ↦
    add_nonneg (intervalHsNormSq_nonneg _) (intervalHsNormSq_nonneg _)
  have hI_tt_nn : 0 ≤ I_tt := intervalIntegral.integral_nonneg hT.le fun _ _ ↦
    intervalHsNormSq_nonneg _
  have hη_en := hen hx hγ hcoerc (u (t n)) (hu_cl (t n))
  have hη_L2 := hL2 hx hγ hcoerc (u (t n)) (hu_cl (t n))
  refine ⟨?_, ?_⟩
  · have hsub := rosenauEnergyNormSq_sub_le hx β hσ₀.le hσ₁.le η_n θ_n.1
    rw [← he_eq] at hsub
    have hpow_nn : 0 ≤ (meshSize hx) ^ (2 * (μ - 2)) := Real.rpow_nonneg hh_pos.le _
    have hη_bd : rosenauEnergyNormSq hx β σ₀ σ₁ η_n ≤
        C_en * (meshSize hx) ^ (2 * (μ - 2)) * (K_sob * I_T) :=
      hη_en.trans (mul_le_mul_of_nonneg_left hu_eval (mul_nonneg hCen_pos.le hpow_nn))
    have hpow_sq : (meshSize hx) ^ (2 * (μ - 2)) = ((meshSize hx) ^ (μ - 2)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hh_pos.le]; congr 1; push_cast; ring
    have he_sq : rosenauEnergyNormSq hx β σ₀ σ₁ e_n ≤
        C_en_tot ^ 2 * ((meshSize hx) ^ (μ - 2) * Real.sqrt I_T) ^ 2 +
          C_en_tot ^ 2 * (Δt * Real.sqrt I_tt) ^ 2 := by
      have hsq1 : ((meshSize hx) ^ (μ - 2) * Real.sqrt I_T) ^ 2 =
          (meshSize hx) ^ (2 * (μ - 2)) * I_T := by
        rw [mul_pow, ← hpow_sq, Real.sq_sqrt hI_T_nn]
      have hsq2 : (Δt * Real.sqrt I_tt) ^ 2 = Δt ^ 2 * I_tt := by
        rw [mul_pow, Real.sq_sqrt hI_tt_nn]
      have hCsq : C_en_tot ^ 2 = 2 * C_en * K_sob + 2 * C_G :=
        Real.sq_sqrt (by positivity)
      have hC2G : 2 * C_G ≤ C_en_tot ^ 2 := by
        linarith only [hCsq, show 0 ≤ 2 * C_en * K_sob by positivity]
      have h2dt : 2 * C_G * (Δt ^ 2 * I_tt) ≤ C_en_tot ^ 2 * (Δt ^ 2 * I_tt) :=
        mul_le_mul_of_nonneg_right hC2G (mul_nonneg (sq_nonneg _) hI_tt_nn)
      have hfact : 2 * (C_en * (meshSize hx) ^ (2 * (μ - 2)) * (K_sob * I_T)) +
            2 * (C_G * ((meshSize hx) ^ (2 * (μ - 2)) * I_T + Δt ^ 2 * I_tt)) =
          C_en_tot ^ 2 * ((meshSize hx) ^ (2 * (μ - 2)) * I_T) +
            2 * C_G * (Δt ^ 2 * I_tt) := by rw [hCsq]; ring
      rw [hsq1, hsq2]
      linarith only [hsub, hη_bd, hθ_en, h2dt, hfact]
    have hrt : rosenauEnergyNorm hx β σ₀ σ₁ e_n ≤
        C_en_tot * ((meshSize hx) ^ (μ - 2) * Real.sqrt I_T + Δt * Real.sqrt I_tt) := by
      rw [rosenauEnergyNorm_def]
      have h1 := Real.sqrt_le_sqrt he_sq
      rw [← mul_pow, ← mul_pow] at h1
      have h2 := sqrt_add_le_sqrt_add_sqrt
        (sq_nonneg (C_en_tot * ((meshSize hx) ^ (μ - 2) * Real.sqrt I_T)))
        (sq_nonneg (C_en_tot * (Δt * Real.sqrt I_tt)))
      rw [Real.sqrt_sq (mul_nonneg hCen_tot_pos.le (mul_nonneg (Real.rpow_nonneg hh_pos.le _)
          (Real.sqrt_nonneg _))),
        Real.sqrt_sq (mul_nonneg hCen_tot_pos.le (mul_nonneg hΔt.le (Real.sqrt_nonneg _)))] at h2
      exact (h1.trans h2).trans_eq (by ring)
    have hnn_rhs : 0 ≤ (meshSize hx) ^ (μ - 2) * Real.sqrt I_T + Δt * Real.sqrt I_tt :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg hh_pos.le _) (Real.sqrt_nonneg _))
        (mul_nonneg hΔt.le (Real.sqrt_nonneg _))
    exact hrt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn_rhs)
  · have htri_norm : ‖e_n.1‖ ≤ ‖η_n.1‖ + ‖θ_n.1.1‖ := by
      have he1 : e_n.1 = η_n.1 - θ_n.1.1 := congrArg Subtype.val he_eq
      rw [he1]; exact norm_sub_le _ _
    have h2mu := rpow_two_mu_le_min_fd hh_pos hh_le hβ (μ := μ)
    have hpow_sq : (meshSize hx) ^ (2 * μ + min 0 (β - 5)) =
        ((meshSize hx) ^ (μ + min 0 (β - 5) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hh_pos.le]; congr 1; push_cast; ring
    have hη_sq : ‖η_n.1‖ ^ 2 ≤
        (Real.sqrt (C_L2 * K_h2 * K_sob) *
          (meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T) ^ 2 := by
      have h1 : ‖η_n.1‖ ^ 2 ≤
          C_L2 * K_h2 * K_sob * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T := by
        calc ‖η_n.1‖ ^ 2 ≤ C_L2 * (meshSize hx) ^ (2 * μ) * intervalHsNormSq (u (t n)) := hη_L2
          _ ≤ C_L2 * (K_h2 * (meshSize hx) ^ (2 * μ + min 0 (β - 5))) * (K_sob * I_T) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2mu hCL2_pos.le) hu_eval
                (intervalHsNormSq_nonneg _) (by positivity)
          _ = C_L2 * K_h2 * K_sob * (meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T := by ring
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hI_T_nn, ← hpow_sq]
      exact h1
    have hη_rt : ‖η_n.1‖ ≤ Real.sqrt (C_L2 * K_h2 * K_sob) *
        (meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T :=
      le_of_sq_le_sq hη_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.rpow_nonneg hh_pos.le _)) (Real.sqrt_nonneg _))
    have hθ_rt : ‖θ_n.1.1‖ ≤ Real.sqrt C_G *
        ((meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T + Δt * Real.sqrt I_tt) := by
      have hsq : ‖θ_n.1.1‖ ^ 2 ≤
          C_G * ((meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T) ^ 2 +
            C_G * (Δt * Real.sqrt I_tt) ^ 2 := by
        rw [mul_pow, ← hpow_sq, mul_pow, Real.sq_sqrt hI_T_nn, Real.sq_sqrt hI_tt_nn]
        linarith only [hθ_L2, show C_G * ((meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T +
            Δt ^ 2 * I_tt) =
          C_G * ((meshSize hx) ^ (2 * μ + min 0 (β - 5)) * I_T) + C_G * (Δt ^ 2 * I_tt) by ring]
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _)] at h1
      have hsq1 : C_G * ((meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T) ^ 2 =
          (Real.sqrt C_G * ((meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T)) ^ 2 := by
        calc C_G * ((meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T) ^ 2
            = Real.sqrt C_G ^ 2 *
                ((meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T) ^ 2 := by
              rw [Real.sq_sqrt hCG_pos.le]
          _ = (Real.sqrt C_G *
                ((meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T)) ^ 2 :=
              (mul_pow _ _ 2).symm
      have hsq2 : C_G * (Δt * Real.sqrt I_tt) ^ 2 = (Real.sqrt C_G * (Δt * Real.sqrt I_tt)) ^ 2 :=
        calc C_G * (Δt * Real.sqrt I_tt) ^ 2
            = Real.sqrt C_G ^ 2 * (Δt * Real.sqrt I_tt) ^ 2 := by rw [Real.sq_sqrt hCG_pos.le]
          _ = (Real.sqrt C_G * (Δt * Real.sqrt I_tt)) ^ 2 := (mul_pow _ _ 2).symm
      rw [hsq1, hsq2] at h1
      have h2 := sqrt_add_le_sqrt_add_sqrt
        (sq_nonneg (Real.sqrt C_G * ((meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T)))
        (sq_nonneg (Real.sqrt C_G * (Δt * Real.sqrt I_tt)))
      rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.rpow_nonneg hh_pos.le _)
          (Real.sqrt_nonneg _))),
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hΔt.le (Real.sqrt_nonneg _)))]
        at h2
      exact (h1.trans h2).trans_eq (by ring)
    have hdt_nn : 0 ≤ Real.sqrt (C_L2 * K_h2 * K_sob) * (Δt * Real.sqrt I_tt) :=
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hΔt.le (Real.sqrt_nonneg _))
    have hL2_tot : ‖e_n.1‖ ≤ C_L2_tot *
        ((meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T + Δt * Real.sqrt I_tt) := by
      calc ‖e_n.1‖ ≤ ‖η_n.1‖ + ‖θ_n.1.1‖ := htri_norm
        _ ≤ Real.sqrt (C_L2 * K_h2 * K_sob) *
              (meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T +
            Real.sqrt C_G *
              ((meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T +
                Δt * Real.sqrt I_tt) := add_le_add hη_rt hθ_rt
        _ ≤ Real.sqrt (C_L2 * K_h2 * K_sob) *
              ((meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T +
                Δt * Real.sqrt I_tt) +
            Real.sqrt C_G *
              ((meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T +
                Δt * Real.sqrt I_tt) := by linarith only [hdt_nn]
        _ = C_L2_tot * ((meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T +
              Δt * Real.sqrt I_tt) := by dsimp [C_L2_tot]; ring
    have hnn_rhs : 0 ≤ (meshSize hx) ^ (μ + min 0 (β - 5) / 2) * Real.sqrt I_T +
        Δt * Real.sqrt I_tt :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg hh_pos.le _) (Real.sqrt_nonneg _))
        (mul_nonneg hΔt.le (Real.sqrt_nonneg _))
    exact hL2_tot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn_rhs)

/-- **Theorem 4.2 (optimal `O(h^{μ - 2} + Δt)` energy and optimal `O(h^μ + Δt)` `L²` estimates for
`5 ≤ β`)**: when `5 ≤ β`, `min 0 (β - 5) = 0` and both the backward Euler DG-energy error and
the `L²(a, b)` error achieve their full optimal orders. -/
theorem fullyDiscrete_error_of_five_le (k : ℕ) (hk : 3 ≤ k) {a b γ β σ₀ σ₁ s M_f T : ℝ}
    (hab : a < b) (hγ_pos : 0 < γ) (hβ : 5 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hs : 7 / 2 < s)
    (hMf : 0 ≤ M_f) (hT : 0 < T) :
    let μ := min ((k : ℝ) + 1) s
    ∃ K_step > 0, ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
      (hcoerc : ∀ v : BrokenHsPolySpace hx s k,
        (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
          rosenauBilinear hx β σ₀ σ₁ v.1 v.1) →
      ∀ {f f' : ℝ → ℝ} (_hf : ∀ y, HasDerivAt f (f' y) y)
        (_hf_cd : ContDiff ℝ 1 f) (_hf'_bd : ∀ y, |f' y| ≤ M_f)
        {u u_t u_tt : ℝ → IntervalHs a b s},
        (∀ τ : ℝ, IsClamped (hx.lt_of_pos (NeZero.pos N)) (u τ)) →
        (∀ τ ∈ Icc 0 T,
          Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u r - u τ) - u_t τ))
            (𝓝[≠] τ) (𝓝 0)) →
        (∀ τ ∈ Icc 0 T,
          Tendsto (fun r ↦ intervalHsNormSq ((r - τ)⁻¹ • (u_t r - u_t τ) - u_tt τ))
            (𝓝[≠] τ) (𝓝 0)) →
        IntervalIntegrable (fun τ ↦ intervalHsNormSq (u τ)) volume 0 T →
        IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_t τ)) volume 0 T →
        IntervalIntegrable (fun τ ↦ intervalHsNormSq (u_tt τ)) volume 0 T →
        (∀ τ ∈ Icc 0 T, IsRosenauWeakSolAt hx β σ₀ σ₁ (brokenHsOfGlobal hx s (u_t τ))
          (brokenFluxDeriv hx _hf_cd (brokenHsOfGlobal hx s (u τ)))) →
        ∀ {Δt : ℝ} (_hΔt : 0 < Δt) (_hΔt_step : K_step * Δt ≤ 1 / 2)
          {M : ℕ} (_hT_grid : (M : ℝ) * Δt ≤ T)
          {t : ℕ → ℝ} (_ht0 : t 0 = 0) (_ht_step : ∀ n < M, t (n + 1) = t n + Δt)
          {U : ℕ → BrokenHsPolySpace hx s k},
          IsBackwardEulerSol hx β σ₀ σ₁ f' Δt M U →
          U 0 = wheelerProj hx β hσ₀ hσ₁ hs k hcoerc (u 0) →
          ∀ n ≤ M,
            let e_n := brokenHsOfGlobal hx s (u (t n)) - (U n).1
            rosenauEnergyNorm hx β σ₀ σ₁ e_n ≤
              C * ((meshSize hx) ^ (μ - 2) *
                Real.sqrt (∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))) +
                Δt * Real.sqrt (∫ τ in (0 : ℝ)..T, intervalHsNormSq (u_tt τ))) ∧
            ‖e_n.1‖ ≤
              C * ((meshSize hx) ^ μ *
                Real.sqrt (∫ τ in (0 : ℝ)..T, (intervalHsNormSq (u τ) + intervalHsNormSq (u_t τ))) +
                Δt * Real.sqrt (∫ τ in (0 : ℝ)..T, intervalHsNormSq (u_tt τ))) := by
  intro μ
  obtain ⟨K_step, hKstep_pos, C, hC_pos, h3⟩ := fullyDiscrete_error_of_three_le k hk hab hγ_pos
    (β := β) (by linarith : (3 : ℝ) ≤ β) hσ₀ hσ₁ hs hMf hT
  have hmin0 : min (0 : ℝ) (β - 5) = 0 := min_eq_left (by linarith)
  refine ⟨K_step, hKstep_pos, C, hC_pos, fun {N} _ {x} hx hγ hcoerc {f f'} hf hf_cd hf'_bd
      {u u_t u_tt} hu_cl hudiff hutdiff hu_int hut_int hutt_int hweak {Δt} hΔt hΔt_step
      {M} hT_grid {t} ht0 ht_step {U} hbe hinit n hn ↦ ?_⟩
  have hres := h3 hx hγ hcoerc hf hf_cd hf'_bd hu_cl hudiff hutdiff hu_int hut_int hutt_int hweak
    hΔt hΔt_step hT_grid ht0 ht_step hbe hinit n hn
  simpa only [hmin0, zero_div, add_zero] using hres

end Papers.arxiv_1911_12795
