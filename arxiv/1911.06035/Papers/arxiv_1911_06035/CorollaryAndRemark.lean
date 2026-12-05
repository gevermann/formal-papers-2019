module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mongkhon Tuntapthai, "A note on second
   order linear functional equations in random normed spaces", arXiv:1911.06035,
   https://arxiv.org/abs/1911.06035. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_06035.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Normal-Distribution Corollary, Erratum Disproof, and Quadratic Remark

This module formalizes the normal-distribution Corollary (`L440-458`) and concluding Remark
(`L460-469`) of Mongkhon Tuntapthai's *"A note on second order linear functional equations in
random normed spaces"* (`arXiv:1911.06035`), together with a formal refutation and sharp repair
of the integration-limit discrepancy at `L451`.

## Main declarations

- `corollary_repaired`: the repaired normal-distribution stability bound with upper integration
  limit $\gamma t - x$ (corresponding to $\varphi_x(\gamma t)$).
- `stepRN`, `isProbabilisticNorm_stepRN_godel`, `isRNComplete_stepRN`: the complete step-type
  random normed space $(\mathbb{R}, \mu_{\mathrm{step}}, T_M)$.
- `counterexampleFun`, `counterexampleFun_satisfies_hyp`, `corollary_literal_false`: formal
  standard-Lean-axioms disproof of the normal-distribution bound with upper limit
  $\gamma(t - x)$.
- `remark_quadratic_roots`, `remark_nonunique_of_outside_unit_disk`: the quadratic roots formula
  and an explicit non-uniqueness witness outside $0 < |\beta| < |\alpha| < 1$.

## Source correspondence

From the compiled TeX source in `arXiv:1911.06035`:

- Section 2 (`L423-458`): `corollary_repaired` (repaired upper limit $\gamma t - x$) and
  `corollary_literal_false` (disproof of literal $\gamma(t - x)$ at `L451`)
- Section 2 (`L460-469`): `remark_quadratic_roots`, `remark_nonunique_of_outside_unit_disk`

## Formalization Notes

At `L451`, the compiled Corollary writes $\gamma(t - x)$ instead of $\gamma t - x$ when
evaluating $\varphi_x(\gamma t)$. `corollary_literal_false` disproves the literal bound on the
complete RN-space `(ℝ, stepRN, TNorm.godel)` and `corollary_repaired` proves the sharp bound.
-/

public section

namespace Papers.arxiv_1911_06035

open Filter MeasureTheory ProbabilityTheory Real Topology
open PaperLib.ProbabilisticNorm

/-! ### Repaired Normal-Distribution Stability Corollary -/

/-- Repaired normal-distribution stability bound: applying second-order RN-stability to the
shifted normal family $\varphi_x(t) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^{t - x}
e^{-u^2/2}\,du$ yields an exact solution $F$ of $F(x) = p F(x - 1) - q F(x - 2)$ satisfying
$\mu_{f(x)-F(x)}(t) \ge \varphi_x(\gamma t) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^{\gamma t - x}
e^{-u^2/2}\,du$ for all $x \in \mathbb{R}$ and $t > 0$. -/
theorem corollary_repaired {X : Type*} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ}
    (hμ : IsProbabilisticNorm μ TNorm.godel) (hcomp : IsRNComplete μ)
    {p q α β : ℝ} (hα : α ^ 2 - p * α + q = 0) (hβ : β ^ 2 - p * β + q = 0)
    (hαβ : α ≠ β) (hβ_pos : 0 < |β|) (hβα : |β| < |α|) (hα_lt : |α| < 1)
    {f : ℝ → X}
    (hf : ∀ x t : ℝ, 0 < t →
      (√(2 * π))⁻¹ * ∫ u in Set.Iic (t - x), rexp (-(u ^ 2 / 2)) ≤
        μ (f x - p • f (x - 1) + q • f (x - 2)) t) :
    ∃ F : ℝ → X, IsSecondOrderLinearEq p q F ∧
      ∀ x t : ℝ, 0 < t →
        (√(2 * π))⁻¹ * ∫ u in Set.Iic (gamma α β * t - x), rexp (-(u ^ 2 / 2)) ≤
          μ (f x - F x) t := by
  have hf_all : ∀ x t : ℝ,
      normalShiftDist x t ≤ μ (f x - p • f (x - 1) + q • f (x - 2)) t := fun x t ↦ by
    refine isPosDistFun_le_probNorm_of_pos (isPosDistFun_normalShiftDist x) hμ (fun s hs ↦ ?_) t
    rw [normalShiftDist_eq_integral hs]
    exact hf x s hs
  rcases theorem_2_1 hμ hcomp hα hβ hαβ hβ_pos hβα hα_lt isPosDistFun_normalShiftDist
      (fun _ ht ↦ tendsto_normalShiftDist_atBot ht) antitone_normalShiftDist hf_all with
    ⟨F, hF_eq, hF_bd⟩
  refine ⟨F, hF_eq, fun x t ht ↦ ?_⟩
  have hγ_pos : 0 < gamma α β :=
    gamma_pos hαβ (hβ_pos.trans hβα) hα_lt hβ_pos (hβα.trans hα_lt)
  have hγt_pos : 0 < gamma α β * t := mul_pos hγ_pos ht
  rw [← normalShiftDist_eq_integral hγt_pos]
  exact hF_bd x t ht

/-! ### Complete Step RN-Space and Disproof of $\gamma(t - x)$ Bound -/

/-- Step-valued random norm on `ℝ`: `0` for `t ≤ 0`, `1/2` for `0 < t ≤ |y|`, and `1` for
`|y| < t`. -/
noncomputable def stepRN (y t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ |y| then 1 / 2 else 1

/-- Definitional unfolding of `stepRN`. -/
theorem stepRN_def (y t : ℝ) :
    stepRN y t = if t ≤ 0 then 0 else if t ≤ |y| then 1 / 2 else 1 :=
  (rfl)

/-- Evaluation formula for `stepRN`. -/
@[simp, grind =]
theorem stepRN_apply (y t : ℝ) :
    stepRN y t = if t ≤ 0 then 0 else if t ≤ |y| then 1 / 2 else 1 :=
  (rfl)

/-- For `t ≤ 0`, `stepRN y t = 0`. -/
theorem stepRN_of_nonpos (y : ℝ) {t : ℝ} (ht : t ≤ 0) : stepRN y t = 0 := by
  simp [ht]

/-- For `0 < t ≤ |y|`, `stepRN y t = 1 / 2`. -/
theorem stepRN_of_pos_le {y t : ℝ} (ht0 : 0 < t) (hty : t ≤ |y|) : stepRN y t = 1 / 2 := by
  simp [not_le.mpr ht0, hty]

/-- For `max 0 |y| < t` (equivalently `0 < t` and `|y| < t`), `stepRN y t = 1`. -/
theorem stepRN_of_lt {y t : ℝ} (ht0 : 0 < t) (hty : |y| < t) : stepRN y t = 1 := by
  simp [not_le.mpr ht0, not_le.mpr hty]

/-- Every step distribution `stepRN y` is a distance distribution function. -/
theorem isProbDistFun_stepRN (y : ℝ) : IsProbDistFun (stepRN y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [stepRN_apply]
    split_ifs <;> linarith
  · intro t
    by_cases ht0 : t ≤ 0
    · refine ContinuousWithinAt.congr (continuousWithinAt_const (b := (0 : ℝ))) ?_ ?_
      · intro s hs
        exact stepRN_of_nonpos y (le_trans hs ht0)
      · exact stepRN_of_nonpos y ht0
    · have ht_pos : 0 < t := lt_of_not_ge ht0
      by_cases hty : t ≤ |y|
      · refine ContinuousWithinAt.congr_of_eventuallyEq
          (continuousWithinAt_const (b := (1 / 2 : ℝ))) ?_ ?_
        · rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
          filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht_pos] with s hs_pos hs_le
          exact stepRN_of_pos_le hs_pos (le_trans hs_le hty)
        · exact stepRN_of_pos_le ht_pos hty
      · have hy_lt : |y| < t := lt_of_not_ge hty
        refine ContinuousWithinAt.congr_of_eventuallyEq
          (continuousWithinAt_const (b := (1 : ℝ))) ?_ ?_
        · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
          filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht_pos,
            IsOpen.mem_nhds isOpen_Ioi hy_lt] with s hs_pos hs_gt
          exact stepRN_of_lt hs_pos hs_gt
        · exact stepRN_of_lt ht_pos hy_lt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (stepRN_of_nonpos y ht).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 |y|)] with t ht
    exact (stepRN_of_lt (lt_of_le_of_lt (le_max_left 0 |y|) ht)
      (lt_of_le_of_lt (le_max_right 0 |y|) ht)).symm

/-- `(ℝ, stepRN, TNorm.godel)` is a Šerstnev probabilistic normed space. -/
theorem isProbabilisticNorm_stepRN_godel : IsProbabilisticNorm stepRN TNorm.godel where
  distFun := isProbDistFun_stepRN
  continuous_tNorm := PaperLib.TNorm.isContinuous_godel
  map_zero_param y := stepRN_of_nonpos y le_rfl
  forall_pos_eq_one_iff y := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_contra hy0
      have hy_pos : 0 < |y| := abs_pos.mpr hy0
      have h1 := h |y| hy_pos
      rw [stepRN_of_pos_le hy_pos le_rfl] at h1
      norm_num at h1
    · rintro rfl t ht
      exact stepRN_of_lt ht (by simpa using ht)
  smul_apply α hα y {t} ht := by
    have hα_pos : 0 < |α| := abs_pos.mpr hα
    have hdiv_pos : 0 < t / |α| := div_pos ht hα_pos
    simp only [stepRN_apply, not_le.mpr ht, not_le.mpr hdiv_pos, ↓reduceIte, smul_eq_mul,
      abs_mul, div_le_iff₀ hα_pos, mul_comm |α| |y|]
  triangle x y {s t} hs ht := by
    rw [TNorm.coe_godel, IsProbDistFun.coe_unitVal, IsProbDistFun.coe_unitVal]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [stepRN_of_nonpos x le_rfl, min_eq_left ((isProbDistFun_stepRN y).nonneg s)]
      exact (isProbDistFun_stepRN (x + y)).nonneg (s + 0)
    · rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rw [stepRN_of_nonpos y le_rfl, min_eq_right ((isProbDistFun_stepRN x).nonneg t)]
        exact (isProbDistFun_stepRN (x + y)).nonneg (0 + t)
      · have hst_pos : 0 < s + t := add_pos hs_pos ht_pos
        by_cases hxy : s + t ≤ |x + y|
        · rw [stepRN_of_pos_le hst_pos hxy]
          have htri_abs : s + t ≤ |x| + |y| := hxy.trans (abs_add_le x y)
          by_cases hx : t ≤ |x|
          · rw [stepRN_of_pos_le ht_pos hx]
            exact min_le_left _ _
          · have hy : s ≤ |y| := by linarith
            rw [stepRN_of_pos_le hs_pos hy]
            exact min_le_right _ _
        · rw [stepRN_of_lt hst_pos (lt_of_not_ge hxy)]
          exact min_le_of_left_le ((isProbDistFun_stepRN x).le_one t)

/-- `(ℝ, stepRN, TNorm.godel)` is RN-complete. -/
theorem isRNComplete_stepRN : IsRNComplete stepRN := by
  rw [isRNComplete_iff]
  intro u hu
  rw [isRNCauchy_iff] at hu
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hu ε hε (1 / 4) (by norm_num) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · have hgt := hN m n hm hmn
      rw [Real.dist_eq, abs_sub_comm]
      by_contra hle
      have hbd : ε ≤ |u n - u m| := le_of_not_gt hle
      rw [stepRN_of_pos_le hε hbd] at hgt
      norm_num at hgt
    · have hgt := hN n m hn hnm
      rw [Real.dist_eq]
      by_contra hle
      have hbd : ε ≤ |u m - u n| := le_of_not_gt hle
      rw [stepRN_of_pos_le hε hbd] at hgt
      norm_num at hgt
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨ξ, hξ⟩
  refine ⟨ξ, ?_⟩
  rw [isRNConvergent_iff]
  intro ε hε lam hlam
  rcases Metric.tendsto_atTop.mp hξ ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt : |u n - ξ| < ε := by simpa only [Real.dist_eq] using hN n hn
  rw [stepRN_of_lt hε hlt]
  linarith

/-- Piecewise linear witness function $f(x) = \max(0, x) + \frac{3}{4}\max(0, x - 1)$
used to refute the upper integration limit $\gamma(t - x)$. -/
noncomputable def counterexampleFun (x : ℝ) : ℝ :=
  max 0 x + (3 / 4 : ℝ) * max 0 (x - 1)

/-- Definitional unfolding of `counterexampleFun`. -/
theorem counterexampleFun_def (x : ℝ) :
    counterexampleFun x = max 0 x + (3 / 4 : ℝ) * max 0 (x - 1) :=
  (rfl)

/-- Evaluation formula for `counterexampleFun`. -/
@[simp, grind =]
theorem counterexampleFun_apply (x : ℝ) :
    counterexampleFun x = max 0 x + (3 / 4 : ℝ) * max 0 (x - 1) :=
  (rfl)

private lemma counterexampleFun_defect_bounds (x : ℝ) :
    0 ≤ counterexampleFun x - (3 / 4 : ℝ) • counterexampleFun (x - 1) +
        (1 / 8 : ℝ) • counterexampleFun (x - 2) ∧
      counterexampleFun x - (3 / 4 : ℝ) • counterexampleFun (x - 1) +
        (1 / 8 : ℝ) • counterexampleFun (x - 2) ≤ max 0 x := by
  simp only [counterexampleFun_apply, smul_eq_mul]
  have h11 : x - 1 - 1 = x - 2 := by ring
  have h21 : x - 2 - 1 = x - 3 := by ring
  rw [h11, h21]
  by_cases h0 : x ≤ 0
  · simp only [max_eq_left h0, max_eq_left (by linarith : x - 1 ≤ 0),
      max_eq_left (by linarith : x - 2 ≤ 0), max_eq_left (by linarith : x - 3 ≤ 0)]
    norm_num
  · by_cases h1 : x ≤ 1
    · simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_left (by linarith : x - 1 ≤ 0),
        max_eq_left (by linarith : x - 2 ≤ 0), max_eq_left (by linarith : x - 3 ≤ 0)]
      constructor <;> linarith
    · by_cases h2 : x ≤ 2
      · simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_right (by linarith : 0 ≤ x - 1),
          max_eq_left (by linarith : x - 2 ≤ 0), max_eq_left (by linarith : x - 3 ≤ 0)]
        constructor <;> linarith
      · by_cases h3 : x ≤ 3
        · simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_right (by linarith : 0 ≤ x - 1),
            max_eq_right (by linarith : 0 ≤ x - 2), max_eq_left (by linarith : x - 3 ≤ 0)]
          constructor <;> linarith
        · simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_right (by linarith : 0 ≤ x - 1),
            max_eq_right (by linarith : 0 ≤ x - 2), max_eq_right (by linarith : 0 ≤ x - 3)]
          constructor <;> linarith

/-- Verification that `counterexampleFun` satisfies the shifted-Gaussian lower bound in
`(ℝ, stepRN, TNorm.godel)` for $p = 3/4, q = 1/8$. -/
theorem counterexampleFun_satisfies_hyp (x t : ℝ) (ht : 0 < t) :
    (√(2 * π))⁻¹ * ∫ u in Set.Iic (t - x), rexp (-(u ^ 2 / 2)) ≤
      stepRN (counterexampleFun x - (3 / 4 : ℝ) • counterexampleFun (x - 1) +
        (1 / 8 : ℝ) • counterexampleFun (x - 2)) t := by
  rw [← cdf_gaussianReal_zero_one_eq_integral (t - x)]
  rcases counterexampleFun_defect_bounds x with ⟨hg0, hgmax⟩
  by_cases hx : x ≤ 0
  · have hmax0 : max 0 x = 0 := max_eq_left hx
    rw [hmax0] at hgmax
    have hg_eq : counterexampleFun x - (3 / 4 : ℝ) • counterexampleFun (x - 1) +
        (1 / 8 : ℝ) • counterexampleFun (x - 2) = 0 := le_antisymm hgmax hg0
    rw [hg_eq, stepRN_of_lt ht (by simpa using ht)]
    exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (t - x)).le
  · have hx_pos : 0 < x := lt_of_not_ge hx
    rw [max_eq_right hx_pos.le] at hgmax
    have h_abs : |counterexampleFun x - (3 / 4 : ℝ) • counterexampleFun (x - 1) +
        (1 / 8 : ℝ) • counterexampleFun (x - 2)| ≤ x := by
      rwa [abs_of_nonneg hg0]
    by_cases htg : t ≤ |counterexampleFun x - (3 / 4 : ℝ) • counterexampleFun (x - 1) +
        (1 / 8 : ℝ) • counterexampleFun (x - 2)|
    · rw [stepRN_of_pos_le ht htg]
      have htx : t - x ≤ 0 := by linarith
      have hcdf : cdf (gaussianReal 0 1) (t - x) ≤ cdf (gaussianReal 0 1) 0 :=
        (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone htx
      rwa [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hcdf
    · rw [stepRN_of_lt ht (lt_of_not_ge htg)]
      exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (t - x)).le

/-- Disproof of the normal-distribution stability inequality with upper integration limit
$\gamma(t - x)$ rather than $\gamma t - x$. -/
theorem corollary_literal_false :
    ¬ (∀ {X : Type} [AddCommGroup X] [Module ℝ X] {μ : X → ℝ → ℝ},
        IsProbabilisticNorm μ TNorm.godel → IsRNComplete μ →
        ∀ {p q α β : ℝ}, α ^ 2 - p * α + q = 0 → β ^ 2 - p * β + q = 0 →
          α ≠ β → 0 < |β| → |β| < |α| → |α| < 1 →
          ∀ {f : ℝ → X},
            (∀ x t : ℝ, 0 < t →
              (√(2 * π))⁻¹ * ∫ u in Set.Iic (t - x), rexp (-(u ^ 2 / 2)) ≤
                μ (f x - p • f (x - 1) + q • f (x - 2)) t) →
            ∃ F : ℝ → X, IsSecondOrderLinearEq p q F ∧
              ∀ x t : ℝ, 0 < t →
                (√(2 * π))⁻¹ * ∫ u in Set.Iic (gamma α β * (t - x)), rexp (-(u ^ 2 / 2)) ≤
                  μ (f x - F x) t) := by
  intro hlit
  rcases hlit isProbabilisticNorm_stepRN_godel isRNComplete_stepRN
      (p := 3 / 4) (q := 1 / 8) (α := 1 / 2) (β := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      counterexampleFun_satisfies_hyp with ⟨F, hF_eq, hF_bd⟩
  have hγ : gamma (1 / 2) (1 / 4) = 3 / 16 := by
    rw [gamma_apply]
    norm_num
  have hF_zero_at : ∀ x : ℝ, x ≤ 0 → counterexampleFun x = 0 → F x = 0 := by
    intro x hx hfx
    have hlt_all : ∀ t : ℝ, 0 < t → |F x| < t := by
      intro t ht
      have hbd := hF_bd x t ht
      rw [← cdf_gaussianReal_zero_one_eq_integral, hγ] at hbd
      have harg_pos : 0 < (3 / 16 : ℝ) * (t - x) := by nlinarith
      have hhalf : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) ((3 / 16 : ℝ) * (t - x)) := by
        rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
        exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero harg_pos
      have hstep_gt : (1 / 2 : ℝ) < stepRN (counterexampleFun x - F x) t := hhalf.trans_le hbd
      rw [hfx, zero_sub, stepRN_apply, abs_neg] at hstep_gt
      simp only [not_le.mpr ht, ↓reduceIte] at hstep_gt
      by_contra hle
      have hle' : t ≤ |F x| := le_of_not_gt hle
      simp only [hle', ↓reduceIte] at hstep_gt
      linarith
    have habs_le : |F x| ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]
      exact (hlt_all ε hε).le
    exact abs_nonpos_iff.mp habs_le
  have hF0 : F 0 = 0 := hF_zero_at 0 le_rfl (by simp [counterexampleFun_apply])
  have hFm1 : F (-1) = 0 := hF_zero_at (-1) (by norm_num) (by simp [counterexampleFun_apply])
  have hrec := (isSecondOrderLinearEq_iff (3 / 4) (1 / 8)).mp hF_eq
  have hF1 : F 1 = 0 := by
    have h := hrec 1
    norm_num [smul_eq_mul, hF0, hFm1] at h
    exact h
  have hF2 : F 2 = 0 := by
    have h := hrec 2
    norm_num [smul_eq_mul, hF1, hF0] at h
    exact h
  have h2 : (√(2 * π))⁻¹ * ∫ u in Set.Iic (gamma (1 / 2) (1 / 4) * (5 / 2 - 2)),
      rexp (-(u ^ 2 / 2)) ≤ stepRN (counterexampleFun 2 - F 2) (5 / 2) :=
    hF_bd 2 (5 / 2) (by norm_num)
  rw [← cdf_gaussianReal_zero_one_eq_integral, hγ] at h2
  have hgt_half : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) ((3 / 16 : ℝ) * (5 / 2 - 2)) := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  have hf2 : counterexampleFun 2 = 11 / 4 := by
    simp only [counterexampleFun_apply]
    norm_num
  have hstep2 : stepRN (counterexampleFun 2 - F 2) (5 / 2) = 1 / 2 := by
    rw [hf2, hF2, sub_zero]
    apply stepRN_of_pos_le (by norm_num)
    norm_num
  rw [hstep2] at h2
  linarith

/-! ### Quadratic Roots and Non-Uniqueness Outside the Unit Disk -/

/-- Quadratic-roots characterization: for $q \neq 0$ and $p^2 - 4q > 0$,
$\alpha = \frac{p + \sqrt{p^2 - 4q}}{2}$ and $\beta = \frac{p - \sqrt{p^2 - 4q}}{2}$ are
distinct nonzero real solutions of $x^2 - px + q = 0$. -/
theorem remark_quadratic_roots {p q : ℝ} (hq : q ≠ 0) (hdisc : 0 < p ^ 2 - 4 * q) :
    let α := (p + √(p ^ 2 - 4 * q)) / 2
    let β := (p - √(p ^ 2 - 4 * q)) / 2
    α ^ 2 - p * α + q = 0 ∧ β ^ 2 - p * β + q = 0 ∧ α ≠ β ∧ α ≠ 0 ∧ β ≠ 0 := by
  have hsq : √(p ^ 2 - 4 * q) ^ 2 = p ^ 2 - 4 * q := sq_sqrt hdisc.le
  have hsqrt_pos : 0 < √(p ^ 2 - 4 * q) := sqrt_pos.mpr hdisc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hsq / 4
  · linear_combination hsq / 4
  · linarith
  · intro h0
    have heq : (p + √(p ^ 2 - 4 * q)) / 2 * ((p - √(p ^ 2 - 4 * q)) / 2) = q := by
      linear_combination -hsq / 4
    rw [h0, zero_mul] at heq
    exact hq heq.symm
  · intro h0
    have heq : (p + √(p ^ 2 - 4 * q)) / 2 * ((p - √(p ^ 2 - 4 * q)) / 2) = q := by
      linear_combination -hsq / 4
    rw [h0, mul_zero] at heq
    exact hq heq.symm

/-- Non-uniqueness outside the regime $0 < |\beta| < |\alpha| < 1$: on the complete RN-space
`(ℝ, normProbNorm ℝ, TNorm.godel)` with $p = 5/2, q = 1$ (roots $\alpha = 2, \beta = 1/2$, so
$|\alpha| > 1$), $\varphi_x(t) = \mathrm{normProbNorm}\,\mathbb{R}\,(2^x)\,t$, and $f = 0$,
there exist two distinct exact solutions $F_1 \neq F_2$ of $F(x) = p F(x - 1) - q F(x - 2)$ both
satisfying the stability inequality $\varphi_x(t) \le \mu_{f(x) - F_i(x)}(t)$ for all
$x \in \mathbb{R}$ and $t > 0$. -/
theorem remark_nonunique_of_outside_unit_disk :
    let p : ℝ := 5 / 2
    let q : ℝ := 1
    let α : ℝ := 2
    let β : ℝ := 1 / 2
    let φ : ℝ → ℝ → ℝ := fun x t ↦ normProbNorm ℝ ((2 : ℝ) ^ x) t
    let f : ℝ → ℝ := fun _ ↦ 0
    α ^ 2 - p * α + q = 0 ∧ β ^ 2 - p * β + q = 0 ∧ 1 < |α| ∧ 0 < |β| ∧ |β| < 1 ∧
      (∀ x : ℝ, IsPosDistFun (φ x)) ∧
      (∀ t > 0, Tendsto (fun x : ℝ ↦ φ x t) atBot (𝓝 1)) ∧
      (∀ x t : ℝ, φ (x + 1) t ≤ φ x t) ∧
      (∀ x t : ℝ, φ x t ≤ normProbNorm ℝ (f x - p • f (x - 1) + q • f (x - 2)) t) ∧
      ∃ F₁ F₂ : ℝ → ℝ, F₁ ≠ F₂ ∧
        IsSecondOrderLinearEq p q F₁ ∧ IsSecondOrderLinearEq p q F₂ ∧
        (∀ x t : ℝ, 0 < t → φ x t ≤ normProbNorm ℝ (f x - F₁ x) t) ∧
        (∀ x t : ℝ, 0 < t → φ x t ≤ normProbNorm ℝ (f x - F₂ x) t) := by
  let p : ℝ := 5 / 2
  let q : ℝ := 1
  let α : ℝ := 2
  let β : ℝ := 1 / 2
  let φ : ℝ → ℝ → ℝ := fun x t ↦ normProbNorm ℝ ((2 : ℝ) ^ x) t
  let f : ℝ → ℝ := fun _ ↦ 0
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact isPosDistFun_of_probNorm (instIsProbabilisticNormNormProbNormGodel ℝ) ((2 : ℝ) ^ x)
  · intro t ht
    have hexp_lim : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) atBot (𝓝 0) := by
      have hfun : (fun x : ℝ ↦ (2 : ℝ) ^ x) = fun x : ℝ ↦ rexp (Real.log 2 * x) := by
        funext x
        rw [Real.rpow_def_of_pos two_pos]
      rw [hfun]
      have hmul : Tendsto (fun x : ℝ ↦ Real.log 2 * x) atBot atBot :=
        tendsto_id.const_mul_atBot (Real.log_pos one_lt_two)
      exact Real.tendsto_exp_atBot.comp hmul
    have hdiv : Tendsto (fun x : ℝ ↦ t / (t + (2 : ℝ) ^ x)) atBot (𝓝 (t / (t + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hexp_lim) (by linarith)
    rw [add_zero, div_self ht.ne'] at hdiv
    refine hdiv.congr fun x ↦ ?_
    dsimp only [φ]
    rw [normProbNorm_of_pos _ ht, Real.norm_of_nonneg (rpow_nonneg zero_le_two x)]
  · intro x t
    dsimp only [φ]
    by_cases ht : t ≤ 0
    · rw [normProbNorm_of_nonpos _ ht, normProbNorm_of_nonpos _ ht]
    · have ht_pos : 0 < t := lt_of_not_ge ht
      rw [normProbNorm_of_pos _ ht_pos, normProbNorm_of_pos _ ht_pos,
        Real.norm_of_nonneg (rpow_nonneg zero_le_two _),
        Real.norm_of_nonneg (rpow_nonneg zero_le_two _)]
      have hle : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (x + 1) :=
        rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hden : 0 < t + (2 : ℝ) ^ x := add_pos ht_pos (rpow_pos_of_pos two_pos x)
      exact div_le_div_of_nonneg_left ht_pos.le hden (by linarith)
  · intro x t
    dsimp only [φ, f]
    simp only [smul_zero, sub_self, add_zero]
    by_cases ht : t ≤ 0
    · rw [normProbNorm_of_nonpos _ ht, normProbNorm_of_nonpos _ ht]
    · have ht_pos : 0 < t := lt_of_not_ge ht
      rw [normProbNorm_of_pos ((2 : ℝ) ^ x) ht_pos, normProbNorm_of_pos (0 : ℝ) ht_pos,
        norm_zero, add_zero, div_self ht_pos.ne']
      exact div_le_one_of_le₀ (le_add_of_nonneg_right (norm_nonneg _))
        (add_pos_of_pos_of_nonneg ht_pos (norm_nonneg _)).le
  · let F₁ : ℝ → ℝ := fun _ ↦ 0
    let F₂ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (2 : ℝ) ^ (⌊x⌋ : ℤ)
    refine ⟨F₁, F₂, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      norm_num [F₁, F₂] at h0
    · rw [isSecondOrderLinearEq_iff]
      intro x
      simp [F₁]
    · rw [isSecondOrderLinearEq_iff]
      intro x
      dsimp only [F₂]
      have h1 : ⌊x - 1⌋ = ⌊x⌋ - 1 := by
        simpa only [Int.cast_one] using Int.floor_sub_intCast x 1
      have h2 : ⌊x - 2⌋ = ⌊x⌋ - 2 := by
        simpa only [Int.cast_ofNat] using Int.floor_sub_intCast x 2
      rw [h1, h2, smul_eq_mul, smul_eq_mul]
      have hpow1 : (2 : ℝ) ^ (⌊x⌋ - 1) = (2 : ℝ) ^ ⌊x⌋ / 2 := by
        rw [zpow_sub₀ two_ne_zero, zpow_one]
      have hpow2 : (2 : ℝ) ^ (⌊x⌋ - 2) = (2 : ℝ) ^ ⌊x⌋ / 4 := by
        rw [zpow_sub₀ two_ne_zero]
        norm_num
      rw [hpow1, hpow2]
      ring
    · intro x t ht
      dsimp only [f, F₁, φ]
      rw [sub_self, normProbNorm_of_pos ((2 : ℝ) ^ x) ht, normProbNorm_of_pos (0 : ℝ) ht,
        norm_zero, add_zero, div_self ht.ne']
      exact div_le_one_of_le₀ (le_add_of_nonneg_right (norm_nonneg _))
        (add_pos_of_pos_of_nonneg ht (norm_nonneg _)).le
    · intro x t ht
      dsimp only [f, F₂, φ]
      rw [zero_sub, normProbNorm_of_pos _ ht, normProbNorm_of_pos _ ht, norm_neg,
        Real.norm_of_nonneg (rpow_nonneg zero_le_two _), Real.norm_of_nonneg (by positivity)]
      have hfloor_le : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
      have h2_le : (2 : ℝ) ^ (⌊x⌋ : ℤ) ≤ (2 : ℝ) ^ x := by
        rw [← rpow_intCast]
        exact rpow_le_rpow_of_exponent_le one_le_two hfloor_le
      have hhalf_le : (1 / 2 : ℝ) * (2 : ℝ) ^ ⌊x⌋ ≤ (2 : ℝ) ^ x := by
        have hpos : 0 < (2 : ℝ) ^ (⌊x⌋ : ℤ) := zpow_pos two_pos _
        linarith
      have hden : 0 < t + (1 / 2 : ℝ) * (2 : ℝ) ^ ⌊x⌋ := by positivity
      exact div_le_div_of_nonneg_left ht.le hden (by linarith)

end Papers.arxiv_1911_06035
