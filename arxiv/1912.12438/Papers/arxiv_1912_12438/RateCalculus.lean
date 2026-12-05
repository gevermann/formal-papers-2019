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
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite-Blocklength Rate Calculus, Concavity, and Log-Approximation Bounds

Calculus, monotonicity, convexity/concavity, global tangent minorant, and log-monomial surrogate
approximations for *Joint Pilot and Payload Power Allocation for Massive-MIMO-enabled URLLC IIoT
Networks* (`arXiv:1912.12438v1`).

## Main declarations

- Threshold & rate calculus: `rateThresholdInv`, `rateCoreOmega`, `rateCoreDeriv`, `rateCoreInv`,
  `reqSinrThreshold`, `effRateFromSinr_ge_iff`, `convexOn_rateCoreFun_rateCoreOmega`,
  `rateCoreFun_ge_tangent_of_mem_omega`.
- Concavity & Lemma 3: `concaveOn_channelDispersion`, `concaveOn_sqrtDispersion`,
  `sqrtDispersionLogApprox`, `sqrtDispersionLinApprox`, `sqrtDispersion_le_logApprox`,
  `sqrtDispersionLogApprox_le_linApprox`, `not_sqrtDispersionLinApprox_le_logApprox`.
- Lemma 4 & GP surrogate: `logOneAddApprox`, `logOneAddApprox_le_log_one_add`, `gpWeightCoeff`,
  `gpWeightCoeff_pos`, `weightedSumAuxObj_ge_surrogate`, `weightedSumAuxObj_eq_surrogate_iff`.

## Source correspondence

`Massive_MIMO_URLLC.tex` (`arXiv:1912.12438v1`): eqs. `(13)`–`(16)`, `(25)`, Lemma 1 (`:217-240`),
Lemma 2 & App. C (`:351-354, 928-960`, eqs. `(63)`–`(66)`), Lemma 3, `(27)`–`(31)`, App. D
(`:358-407, 961-997`, eqs. `(67)`–`(70)`), and Lemma 4, `(32)`–`(34)` (`:423-448`).

## Formalization notes

Section 3.1 prose discrepancy at `Massive_MIMO_URLLC.tex:407` (`arXiv:1912.12438v1`): the prose
claims $F(x)$ lies above $S(x)$, whereas $G(x) \le F(x) \le S(x)$ for all $x, \tilde x > 0$
(`sqrtDispersionLogApprox_le_linApprox`), witnessed as a strict counterexample at $\tilde x = 3$,
$x = 6$ by `not_sqrtDispersionLinApprox_le_logApprox`.
-/

public section

noncomputable section

namespace Papers.arxiv_1912_12438

open Filter Finset Real Set
open scoped Topology BigOperators

/-! ### 0. Elementary Derivative, Limit, and Sign Helpers -/

private theorem hasDerivAt_fun_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ f t ^ 2) (2 * f x * f') x :=
  (hf.fun_pow 2).congr_deriv (by simp [pow_one])

private theorem hasDerivAt_log_one_add_inv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + 1 / t)) (-1 / (x * (x + 1))) x :=
  (((hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_id' x)
    hx.ne')).log (by positivity)).congr_deriv (by field_simp [hx.ne']; ring)

private theorem hasDerivAt_sqrt_two_mul_add_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * t + 1)) (1 / Real.sqrt (2 * x + 1)) x :=
  ((((hasDerivAt_id' x).const_mul 2).add_const (1 : ℝ)).sqrt (by positivity)).congr_deriv
    (by field_simp [(by positivity : Real.sqrt (2 * x + 1) ≠ 0)])

private theorem log_one_add_inv_le {x : ℝ} (hx : 0 < x) : Real.log (1 + 1 / x) ≤ 1 / x := by
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / x by positivity)]

private theorem lemma3_const_pos : 0 < (Real.sqrt 17 - 3) / 4 := by
  linarith [Real.lt_sqrt_of_sq_lt (show (3 : ℝ) ^ 2 < 17 by norm_num)]

private theorem tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := tendsto_atTop_atTop.mpr
  fun b ↦ ⟨max b 0 ^ 2, fun _ hy ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hy)⟩

private theorem exists_ivt_pos {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Ioi 0))
    (h0 : Tendsto φ (𝓝[>] 0) atTop) (hinf : Tendsto φ atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    ∃ x ∈ Set.Ioi (0 : ℝ), φ x = a := by
  obtain ⟨x₁, hx₁, hx₁mem⟩ := ((h0.eventually_ge_atTop a).and self_mem_nhdsWithin).exists
  obtain ⟨x₂, hx₂a, hx₂gt⟩ :=
    ((hinf.eventually (eventually_lt_nhds ha)).and (eventually_gt_atTop x₁)).exists
  obtain ⟨x, hxIcc, hxeq⟩ := intermediate_value_Icc' hx₂gt.le
    (hcont.mono fun _ hy ↦ lt_of_lt_of_le hx₁mem hy.1) ⟨hx₂a.le, hx₁⟩
  exact ⟨x, lt_of_lt_of_le hx₁mem hxIcc.1, hxeq⟩

private theorem pos_of_deriv_sign {H H' : ℝ → ℝ} {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (hne : x ≠ x₀) (hH0 : H x₀ = 0) (hderiv : ∀ t, 0 < t → HasDerivAt H (H' t) t)
    (hleft : ∀ t, x < t → t < x₀ → H' t < 0) (hright : ∀ t, x₀ < t → t < x → 0 < H' t) :
    0 < H x := by
  have hc (a) (ha : 0 < a) : ContinuousOn H (Set.Ici a) := fun _ ht ↦
    (hderiv _ (ha.trans_le ht)).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> rw [← hH0]
  · exact strictAntiOn_of_deriv_neg (convex_Icc x x₀) ((hc x hx).mono fun _ h ↦ h.1)
      (fun t ht ↦ by rw [interior_Icc] at ht; rw [(hderiv t (hx.trans ht.1)).deriv]
                     exact hleft t ht.1 ht.2)
      (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  · exact strictMonoOn_of_deriv_pos (convex_Icc x₀ x) ((hc x₀ hx₀).mono fun _ h ↦ h.1)
      (fun t ht ↦ by rw [interior_Icc] at ht; rw [(hderiv t (hx₀.trans ht.1)).deriv]
                     exact hright t ht.1 ht.2)
      (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt

/-! ### 1. Threshold Boundary Function and Feasible Region -/

/-- Derivative formula for `rateThresholdFun` on `(0, ∞)`. -/
theorem hasDerivAt_rateThresholdFun {x : ℝ} (hx : 0 < x) :
    HasDerivAt rateThresholdFun
      ((-2 - 1 / x + x * Real.log (1 + 1 / x)) / (Real.sqrt (2 * x + 1) * (2 * x + 1))) x := by
  have hs : Real.sqrt (2 * x + 1) ≠ 0 := by positivity
  have hs2 : Real.sqrt (2 * x + 1) ^ 2 = 2 * x + 1 := Real.sq_sqrt (by positivity)
  have hnum := ((hasDerivAt_id' x).add_const (1 : ℝ)).fun_mul (hasDerivAt_log_one_add_inv hx)
  refine ((hnum.fun_div (hasDerivAt_sqrt_two_mul_add_one hx) hs).congr_of_eventuallyEq
    (Eventually.of_forall rateThresholdFun_def)).congr_deriv ?_
  generalize Real.sqrt (2 * x + 1) = s at hs hs2 ⊢; field_simp [hx.ne', hs]; rw [hs2]; ring

/-- Upper bound on the derivative expression of `rateThresholdFun` on `(0, ∞)`. -/
theorem deriv_rateThresholdFun_le {x : ℝ} (hx : 0 < x) :
    (-2 - 1 / x + x * Real.log (1 + 1 / x)) / (Real.sqrt (2 * x + 1) * (2 * x + 1)) ≤
      (-1 - 1 / x) / (Real.sqrt (2 * x + 1) * (2 * x + 1)) :=
  have h := (mul_le_mul_of_nonneg_left (log_one_add_inv_le hx) hx.le).trans_eq
    (mul_one_div_cancel hx.ne')
  div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Strict negativity of the derivative expression of `rateThresholdFun` on `(0, ∞)`. -/
theorem deriv_rateThresholdFun_neg {x : ℝ} (hx : 0 < x) :
    (-2 - 1 / x + x * Real.log (1 + 1 / x)) / (Real.sqrt (2 * x + 1) * (2 * x + 1)) < 0 := by
  have hinv : 0 < 1 / x := by positivity
  exact lt_of_le_of_lt (deriv_rateThresholdFun_le hx)
    (div_neg_of_neg_of_pos (by linarith) (by positivity))

/-- Continuity of `rateThresholdFun` on `(0, ∞)`. -/
theorem continuousOn_rateThresholdFun : ContinuousOn rateThresholdFun (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_rateThresholdFun hx).continuousAt.continuousWithinAt

/-- Strict antitonicity of `rateThresholdFun` on `(0, ∞)`. -/
theorem strictAntiOn_rateThresholdFun : StrictAntiOn rateThresholdFun (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) continuousOn_rateThresholdFun fun x hx ↦ by
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_rateThresholdFun hx).deriv]
    exact deriv_rateThresholdFun_neg hx

/-- Strict positivity of `rateThresholdFun x` for `0 < x`. -/
theorem rateThresholdFun_pos {x : ℝ} (hx : 0 < x) : 0 < rateThresholdFun x :=
  (rateThresholdFun_def x).symm ▸ div_pos (mul_pos (by positivity)
    (Real.log_pos (lt_add_of_pos_right 1 (by positivity)))) (by positivity)

/-- Right-hand limit of `rateThresholdFun` at `0` is `+∞`. -/
theorem tendsto_rateThresholdFun_nhdsWithin_zero : Tendsto rateThresholdFun (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hratio : 1 ≤ (x + 1) / Real.sqrt (2 * x + 1) := (one_le_div (by positivity)).mpr <|
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])).trans_eq (Real.sqrt_sq (by linarith))
  rw [rateThresholdFun_def, mul_div_right_comm]
  exact (Real.log_le_log (by positivity) (by rw [one_div]; linarith)).trans
    (le_mul_of_one_le_left (Real.log_pos (lt_add_of_pos_right 1 (by positivity))).le hratio)

/-- Limit of `rateThresholdFun` at `+∞` is `0`. -/
theorem tendsto_rateThresholdFun_atTop : Tendsto rateThresholdFun atTop (𝓝 0) := by
  have htop : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt (2 * x + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
      ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds))).const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (by filter_upwards [eventually_gt_atTop 0] with x hx; exact (rateThresholdFun_pos hx).le) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx; rw [rateThresholdFun_def]
  exact (div_le_div_of_nonneg_right (mul_le_mul (show x + 1 ≤ 2 * x by linarith)
    (log_one_add_inv_le hx0) (Real.log_pos (lt_add_of_pos_right 1 (by positivity))).le
    (by positivity)) (by positivity)).trans_eq (by field_simp [hx0.ne'])

private theorem exists_rateThresholdFun_eq {a : ℝ} (ha : 0 < a) :
    ∃ x ∈ Set.Ioi (0 : ℝ), rateThresholdFun x = a := exists_ivt_pos continuousOn_rateThresholdFun
  tendsto_rateThresholdFun_nhdsWithin_zero tendsto_rateThresholdFun_atTop ha

/-- Inverse `g⁻¹(a)` of `rateThresholdFun` on `(0, ∞)`. -/
def rateThresholdInv (a : ℝ) : ℝ := Function.invFunOn rateThresholdFun (Set.Ioi 0) a
/-- Definitional unfolding of `rateThresholdInv`. -/
theorem rateThresholdInv_def (a : ℝ) :
    rateThresholdInv a = Function.invFunOn rateThresholdFun (Set.Ioi 0) a := by rfl

/-- Positivity of `rateThresholdInv a` for `0 < a`. -/
theorem rateThresholdInv_pos {a : ℝ} (ha : 0 < a) : 0 < rateThresholdInv a :=
  (rateThresholdInv_def a).symm ▸ Function.invFunOn_mem (exists_rateThresholdFun_eq ha)

/-- Right inverse identity `rateThresholdFun (rateThresholdInv a) = a` for `0 < a`. -/
theorem rateThresholdFun_rateThresholdInv {a : ℝ} (ha : 0 < a) :
    rateThresholdFun (rateThresholdInv a) = a := by
  rw [rateThresholdInv_def]; exact Function.invFunOn_eq (exists_rateThresholdFun_eq ha)

/-- Left inverse identity `rateThresholdInv (rateThresholdFun x) = x` for `0 < x`. -/
theorem rateThresholdInv_rateThresholdFun {x : ℝ} (hx : 0 < x) :
    rateThresholdInv (rateThresholdFun x) = x := by
  rw [rateThresholdInv_def]; exact strictAntiOn_rateThresholdFun.injOn
    (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)

/-- Strict antitonicity of `rateThresholdInv` on `(0, ∞)`. -/
theorem strictAntiOn_rateThresholdInv : StrictAntiOn rateThresholdInv (Set.Ioi 0) :=
  fun a ha b hb hab ↦ by
    by_contra hle; push Not at hle
    have hfa := strictAntiOn_rateThresholdFun.antitoneOn
      (rateThresholdInv_pos ha) (rateThresholdInv_pos hb) hle
    rw [rateThresholdFun_rateThresholdInv ha, rateThresholdFun_rateThresholdInv hb] at hfa; linarith

/-- Feasible normalized-inverse-SINR region `Ω(a) = (0, g⁻¹(a)]`. -/
def rateCoreOmega (a : ℝ) : Set ℝ := Set.Ioc 0 (rateThresholdInv a)
/-- Definitional unfolding of `rateCoreOmega`. -/
theorem rateCoreOmega_def (a : ℝ) : rateCoreOmega a = Set.Ioc 0 (rateThresholdInv a) := by rfl
/-- Membership characterization for `rateCoreOmega`. -/
@[simp] theorem mem_rateCoreOmega_iff (a x : ℝ) :
    x ∈ rateCoreOmega a ↔ 0 < x ∧ x ≤ rateThresholdInv a := by rfl

/-- Convexity of `rateCoreOmega a`. -/
theorem convex_rateCoreOmega (a : ℝ) : Convex ℝ (rateCoreOmega a) :=
  (rateCoreOmega_def a).symm ▸ convex_Ioc 0 (rateThresholdInv a)

/-- The right endpoint `rateThresholdInv a` lies in `rateCoreOmega a` for `0 < a`. -/
theorem rateThresholdInv_mem_rateCoreOmega {a : ℝ} (ha : 0 < a) :
    rateThresholdInv a ∈ rateCoreOmega a := ⟨rateThresholdInv_pos ha, le_rfl⟩

/-- Equivalence between `x ∈ rateCoreOmega a` and `0 ≤ rateCoreFun a x` for `a > 0, x > 0`. -/
theorem mem_rateCoreOmega_iff_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    x ∈ rateCoreOmega a ↔ 0 ≤ rateCoreFun a x := by
  rw [mem_rateCoreOmega_iff, rateCoreFun_nonneg_iff hx]
  have ha_eq : a = rateThresholdFun (rateThresholdInv a) :=
    (rateThresholdFun_rateThresholdInv ha).symm
  refine ⟨fun ⟨_, hle⟩ ↦ ha_eq ▸ strictAntiOn_rateThresholdFun.antitoneOn hx
      (rateThresholdInv_pos ha) hle, fun hge ↦ ⟨hx, by
    by_contra hlt; push Not at hlt
    linarith [strictAntiOn_rateThresholdFun (rateThresholdInv_pos ha) hx hlt, ha_eq]⟩⟩

/-- Membership in `rateCoreOmega a` from `0 < a`, `0 < x`, and `0 ≤ rateCoreFun a x`. -/
theorem mem_rateCoreOmega_of_rateCoreFun_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hf : 0 ≤ rateCoreFun a x) : x ∈ rateCoreOmega a :=
  (mem_rateCoreOmega_iff_nonneg ha hx).mpr hf

/-! ### 2. Lemma 1, Global Tangent Minorant, and Inverse Core Rate Function -/

/-- First derivative of `rateCoreFun a` at `x > 0`. -/
def rateCoreDeriv (a x : ℝ) : ℝ :=
  -1 / (x * (x + 1)) + a * x / ((x + 1) ^ 2 * Real.sqrt (2 * x + 1))
/-- Definitional unfolding of `rateCoreDeriv`. -/
theorem rateCoreDeriv_def (a x : ℝ) : rateCoreDeriv a x =
    -1 / (x * (x + 1)) + a * x / ((x + 1) ^ 2 * Real.sqrt (2 * x + 1)) := by rfl

/-- Derivative of `rateCoreFun a` on `(0, ∞)`. -/
theorem hasDerivAt_rateCoreFun (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rateCoreFun a) (rateCoreDeriv a x) x := by
  have hs : Real.sqrt (2 * x + 1) ≠ 0 := by positivity
  have hs2 := Real.sq_sqrt (by positivity : 0 ≤ 2 * x + 1); have hx1 : x + 1 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * t + 1) / (t + 1))
      (-x / ((x + 1) ^ 2 * Real.sqrt (2 * x + 1))) x := by
    refine ((hasDerivAt_sqrt_two_mul_add_one hx).fun_div ((hasDerivAt_id' x).add_const 1)
      hx1).congr_deriv ?_
    generalize Real.sqrt (2 * x + 1) = s at hs hs2 ⊢; field_simp [hs, hx1]; rw [hs2]; ring
  exact (((hasDerivAt_log_one_add_inv hx).fun_sub (hsq.const_mul a)).congr_of_eventuallyEq
    (Eventually.of_forall (rateCoreFun_def a))).congr_deriv (by rw [rateCoreDeriv_def]; ring)

/-- Continuity of `rateCoreFun a` on `(0, ∞)`. -/
theorem continuousOn_rateCoreFun (a : ℝ) : ContinuousOn (rateCoreFun a) (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_rateCoreFun a hx).continuousAt.continuousWithinAt

/-- Auxiliary strictly decreasing threshold function `g_1(x) = (x + 1) √(2x + 1) / x²`. -/
def rateCoreDerivFun1 (x : ℝ) : ℝ := (x + 1) * Real.sqrt (2 * x + 1) / x ^ 2
/-- Definitional unfolding of `rateCoreDerivFun1`. -/
theorem rateCoreDerivFun1_def (x : ℝ) :
    rateCoreDerivFun1 x = (x + 1) * Real.sqrt (2 * x + 1) / x ^ 2 := by rfl

/-- Derivative of `rateCoreDerivFun1` on `(0, ∞)`. -/
theorem hasDerivAt_rateCoreDerivFun1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt rateCoreDerivFun1 (-(x ^ 2 + 4 * x + 2) / (x ^ 3 * Real.sqrt (2 * x + 1))) x := by
  have hs : Real.sqrt (2 * x + 1) ≠ 0 := by positivity
  have hs2 := Real.sq_sqrt (by positivity : 0 ≤ 2 * x + 1)
  refine (((((hasDerivAt_id' x).add_const 1).fun_mul (hasDerivAt_sqrt_two_mul_add_one hx)).fun_div
    (hasDerivAt_fun_sq (hasDerivAt_id' x)) (pow_ne_zero 2 hx.ne')).congr_of_eventuallyEq
    (Eventually.of_forall rateCoreDerivFun1_def)).congr_deriv ?_
  generalize Real.sqrt (2 * x + 1) = s at hs hs2 ⊢; field_simp [hx.ne', hs]; rw [hs2]; ring

/-- Strict antitonicity of `rateCoreDerivFun1` on `(0, ∞)`. -/
theorem strictAntiOn_rateCoreDerivFun1 : StrictAntiOn rateCoreDerivFun1 (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_rateCoreDerivFun1 hx).continuousAt.continuousWithinAt) fun x hx ↦ by
      rw [interior_Ioi] at hx; have hx0 : 0 < x := hx
      rw [(hasDerivAt_rateCoreDerivFun1 hx0).deriv]
      exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

/-- Strict inequality `rateThresholdFun x < rateCoreDerivFun1 x` for all `0 < x`. -/
theorem rateThresholdFun_lt_rateCoreDerivFun1 {x : ℝ} (hx : 0 < x) :
    rateThresholdFun x < rateCoreDerivFun1 x := by
  have h2 := Real.mul_self_sqrt (by positivity : 0 ≤ 2 * x + 1)
  rw [rateThresholdFun_def, rateCoreDerivFun1_def]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (log_one_add_inv_le hx)
    (by positivity)) (by positivity)).trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity),
    show (x + 1) * (1 / x) * x ^ 2 = (x + 1) * x by field_simp [hx.ne'], mul_assoc, h2]
  nlinarith [show 0 < x + 1 by positivity]

/-- Factored form of `rateCoreDeriv a x` via `rateCoreDerivFun1 x`. -/
theorem rateCoreDeriv_eq (a : ℝ) {x : ℝ} (hx : 0 < x) :
    rateCoreDeriv a x = x / ((x + 1) ^ 2 * Real.sqrt (2 * x + 1)) * (a - rateCoreDerivFun1 x) :=
  by rw [rateCoreDeriv_def, rateCoreDerivFun1_def]; field_simp [hx.ne',
    (by positivity : x + 1 ≠ 0), (by positivity : Real.sqrt (2 * x + 1) ≠ 0)]; ring

/-- Strict negativity of `rateCoreDeriv a x` on `rateCoreOmega a` for `0 < a`. -/
theorem rateCoreDeriv_neg_of_mem_rateCoreOmega {a x : ℝ} (ha : 0 < a) (hx : x ∈ rateCoreOmega a) :
    rateCoreDeriv a x < 0 := by
  have hx0 : 0 < x := hx.1
  have hle : a ≤ rateThresholdFun x := (rateThresholdFun_rateThresholdInv ha) ▸
    strictAntiOn_rateThresholdFun.antitoneOn hx0 (rateThresholdInv_pos ha) hx.2
  rw [rateCoreDeriv_eq a hx0]; exact mul_neg_of_pos_of_neg (by positivity)
    (sub_neg.mpr (lt_of_le_of_lt hle (rateThresholdFun_lt_rateCoreDerivFun1 hx0)))

/-- Strict decreasing monotonicity of `rateCoreFun a` on `rateCoreOmega a` (Lemma 1). -/
theorem strictAntiOn_rateCoreFun_rateCoreOmega {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (rateCoreFun a) (rateCoreOmega a) :=
  strictAntiOn_of_deriv_neg (convex_rateCoreOmega a)
    ((continuousOn_rateCoreFun a).mono fun _ hx ↦ hx.1) fun _ hx ↦ by
      have hx' : _ ∈ rateCoreOmega a := interior_subset hx
      rw [(hasDerivAt_rateCoreFun a hx'.1).deriv]
      exact rateCoreDeriv_neg_of_mem_rateCoreOmega ha hx'

/-- Non-strict decreasing monotonicity of `rateCoreFun a` on `rateCoreOmega a`. -/
theorem antitoneOn_rateCoreFun_rateCoreOmega {a : ℝ} (ha : 0 < a) :
    AntitoneOn (rateCoreFun a) (rateCoreOmega a) :=
  (strictAntiOn_rateCoreFun_rateCoreOmega ha).antitoneOn

private theorem hasDerivAt_rateCoreDeriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rateCoreDeriv a)
      (((x + 1) * Real.sqrt (2 * x + 1) * (2 * x + 1) ^ 2 - a * x ^ 2 * (3 * x ^ 2 - 1)) /
        (x ^ 2 * (x + 1) ^ 3 * (Real.sqrt (2 * x + 1) * (2 * x + 1)))) x := by
  have hs : Real.sqrt (2 * x + 1) ≠ 0 := by positivity
  have hs2 := Real.sq_sqrt (by positivity : 0 ≤ 2 * x + 1); have hx1 : x + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ -1 / (t * (t + 1))) ((2 * x + 1) / (x ^ 2 * (x + 1) ^ 2))
      x := ((hasDerivAt_const x (-1 : ℝ)).fun_div ((hasDerivAt_id' x).fun_mul
    ((hasDerivAt_id' x).add_const 1)) (by positivity)).congr_deriv
      (by field_simp [hx.ne', hx1]; ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ a * t / ((t + 1) ^ 2 * Real.sqrt (2 * t + 1)))
      (a * (1 - 3 * x ^ 2) / ((x + 1) ^ 3 * (Real.sqrt (2 * x + 1) * (2 * x + 1)))) x := by
    refine (((hasDerivAt_id' x).const_mul a).fun_div ((hasDerivAt_fun_sq
      ((hasDerivAt_id' x).add_const 1)).fun_mul (hasDerivAt_sqrt_two_mul_add_one hx))
      (by positivity)).congr_deriv ?_
    generalize Real.sqrt (2 * x + 1) = s at hs hs2 ⊢; field_simp [hx1, hs]; rw [hs2]; ring
  exact ((h1.fun_add h2).congr_of_eventuallyEq
    (Eventually.of_forall (rateCoreDeriv_def a))).congr_deriv
    (by field_simp [hx.ne', hx1, hs]; ring)

private theorem exists_rateCoreDerivFun1_eq {a : ℝ} (ha : 0 < a) :
    ∃ xStar ∈ Set.Ioi (0 : ℝ), rateCoreDerivFun1 xStar = a := by
  refine exists_ivt_pos
    (fun _ hx ↦ (hasDerivAt_rateCoreDerivFun1 hx).continuousAt.continuousWithinAt) ?_ ?_ ha
  · refine tendsto_atTop_mono' (𝓝[>] 0) ?_ tendsto_inv_nhdsGT_zero
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x ⟨hx0, hx1⟩; rw [rateCoreDerivFun1_def]
    exact (inv_anti₀ (pow_pos hx0 2) (by nlinarith)).trans <| (one_div _).symm.trans_le <|
      div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le (by linarith)
        (Real.one_le_sqrt.mpr (by linarith))) (by positivity)
  · have htop : Tendsto (fun x : ℝ ↦ 2 * Real.sqrt 3 / Real.sqrt x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul (2 * Real.sqrt 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop (by
      filter_upwards [eventually_gt_atTop 0] with x hx; rw [rateCoreDerivFun1_def]; positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx; rw [rateCoreDerivFun1_def]
    refine (div_le_div_of_nonneg_right (mul_le_mul (show x + 1 ≤ 2 * x by linarith)
      (Real.sqrt_le_sqrt (show 2 * x + 1 ≤ 3 * x by linarith))
      (by positivity) (by positivity)) (by positivity)).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [hx0.ne', (by positivity : Real.sqrt x ≠ 0)]; nlinarith [Real.sq_sqrt hx0.le]

private theorem rateThresholdInv_lt_of_g1_eq {a xStar : ℝ} (ha : 0 < a) (hxStar : 0 < xStar)
    (hxStareq : rateCoreDerivFun1 xStar = a) : rateThresholdInv a < xStar := by
  by_contra hle; push Not at hle
  have h1 := strictAntiOn_rateCoreDerivFun1.antitoneOn hxStar (rateThresholdInv_pos ha) hle
  rw [hxStareq] at h1
  have hlt := rateThresholdFun_lt_rateCoreDerivFun1 (rateThresholdInv_pos ha)
  rw [rateThresholdFun_rateThresholdInv ha] at hlt
  linarith

private theorem convexOn_rateCoreFun_Ioc_of_eq {a xStar : ℝ} (hxStar : 0 < xStar)
    (hxStareq : rateCoreDerivFun1 xStar = a) : ConvexOn ℝ (Set.Ioc 0 xStar) (rateCoreFun a) := by
  have ha0 : 0 < a := by rw [← hxStareq, rateCoreDerivFun1_def]; positivity
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc 0 xStar)
    ((continuousOn_rateCoreFun a).mono Set.Ioc_subset_Ioi_self)
    (fun x hx ↦ by
      rw [interior_Ioc] at hx; exact (hasDerivAt_rateCoreFun a hx.1).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioc] at hx; exact (hasDerivAt_rateCoreDeriv a hx.1).hasDerivWithinAt)
    fun x hx ↦ by
      rw [interior_Ioc] at hx; have hx0 : 0 < x := hx.1
      have hax := hxStareq ▸ strictAntiOn_rateCoreDerivFun1.antitoneOn hx0 hxStar hx.2.le
      refine div_nonneg ?_ (by positivity)
      by_cases hsign : 3 * x ^ 2 - 1 ≤ 0
      · have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha0.le (sq_nonneg x)) hsign
        have : 0 < (x + 1) * Real.sqrt (2 * x + 1) * (2 * x + 1) ^ 2 := by positivity
        linarith
      · push Not at hsign; rw [rateCoreDerivFun1_def, le_div_iff₀ (by positivity)] at hax
        have := mul_le_mul_of_nonneg_right hax hsign.le
        have := mul_lt_mul_of_pos_left (show 3 * x ^ 2 - 1 < (2 * x + 1) ^ 2 by nlinarith)
          (show 0 < (x + 1) * Real.sqrt (2 * x + 1) by positivity)
        linarith

/-- Convexity of `rateCoreFun a` on `rateCoreOmega a` for `0 < a` (Lemma 1). -/
theorem convexOn_rateCoreFun_rateCoreOmega {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (rateCoreOmega a) (rateCoreFun a) := by
  obtain ⟨xStar, hxStar, hxStareq⟩ := exists_rateCoreDerivFun1_eq ha
  exact (convexOn_rateCoreFun_Ioc_of_eq hxStar hxStareq).subset
    (Set.Ioc_subset_Ioc_right (rateThresholdInv_lt_of_g1_eq ha hxStar hxStareq).le)
    (convex_rateCoreOmega a)

/-- Global tangent minorant of `rateCoreFun a` at `μ ∈ rateCoreOmega a`, valid for all `x > 0`.
-/
theorem rateCoreFun_ge_tangent_of_mem_omega {a μ x : ℝ} (ha : 0 < a) (hμ : μ ∈ rateCoreOmega a)
    (hx : 0 < x) : rateCoreFun a μ + rateCoreDeriv a μ * (x - μ) ≤ rateCoreFun a x := by
  obtain ⟨xStar, hxStar, hxStareq⟩ := exists_rateCoreDerivFun1_eq ha
  have hconv := convexOn_rateCoreFun_Ioc_of_eq hxStar hxStareq
  have hμ_mem : μ ∈ Set.Ioc 0 xStar :=
    ⟨hμ.1, hμ.2.trans (rateThresholdInv_lt_of_g1_eq ha hxStar hxStareq).le⟩
  have htan (z : ℝ) (hz : z ∈ Set.Ioc 0 xStar) :
      rateCoreFun a μ + rateCoreDeriv a μ * (z - μ) ≤ rateCoreFun a z := by
    rcases lt_trichotomy μ z with hlt | rfl | hgt
    · have h := hconv.le_slope_of_hasDerivAt hμ_mem hz hlt (hasDerivAt_rateCoreFun a hμ.1)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h; linarith
    · simp
    · have h := hconv.slope_le_of_hasDerivAt hz hμ_mem hgt (hasDerivAt_rateCoreFun a hμ.1)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at h; linarith
  by_cases hxle : x ≤ xStar
  · exact htan x ⟨hx, hxle⟩
  · push Not at hxle
    have htail := mul_nonpos_of_nonpos_of_nonneg (rateCoreDeriv_neg_of_mem_rateCoreOmega ha hμ).le
      (sub_nonneg.mpr hxle.le)
    have hmono : MonotoneOn (rateCoreFun a) (Set.Ici xStar) := monotoneOn_of_deriv_nonneg
      (convex_Ici xStar) ((continuousOn_rateCoreFun a).mono fun _ ht ↦ hxStar.trans_le ht)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hasDerivAt_rateCoreFun a (hxStar.trans ht)).differentiableAt
          |>.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht; have ht0 : 0 < t := hxStar.trans ht
        rw [(hasDerivAt_rateCoreFun a ht0).deriv, rateCoreDeriv_eq a ht0, ← hxStareq]
        exact mul_nonneg (by positivity)
          (sub_nonneg.mpr (strictAntiOn_rateCoreDerivFun1 hxStar ht0 ht).le)
    have hstep := hmono (Set.mem_Ici.mpr le_rfl) hxle.le hxle.le
    linarith [htan xStar ⟨hxStar, le_rfl⟩, show rateCoreFun a μ + rateCoreDeriv a μ * (x - μ) =
      rateCoreFun a μ + rateCoreDeriv a μ * (xStar - μ) + rateCoreDeriv a μ * (x - xStar) by ring]

/-- Boundary vanishing `rateCoreFun a (rateThresholdInv a) = 0` for `0 < a`. -/
theorem rateCoreFun_rateThresholdInv {a : ℝ} (ha : 0 < a) :
    rateCoreFun a (rateThresholdInv a) = 0 := by
  set x := rateThresholdInv a
  have hx : 0 < x := rateThresholdInv_pos ha
  have hga : a = rateThresholdFun x := (rateThresholdFun_rateThresholdInv ha).symm
  rw [rateCoreFun_def, hga, rateThresholdFun_def]
  field_simp [(by positivity : x + 1 ≠ 0), (by positivity : Real.sqrt (2 * x + 1) ≠ 0)]; ring

/-- Right-hand limit of `rateCoreFun a` at `0` is `+∞`. -/
theorem tendsto_rateCoreFun_nhdsWithin_zero (a : ℝ) : Tendsto (rateCoreFun a) (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x⁻¹ - max a 0) (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlog
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hle1 : Real.sqrt (2 * x + 1) / (x + 1) ≤ 1 := (div_le_one (by positivity)).mpr <|
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])).trans_eq (Real.sqrt_sq (by linarith))
  have ha_le := (mul_le_mul_of_nonneg_right (le_max_left a 0) (by positivity)).trans
    (mul_le_of_le_one_right (le_max_right a 0) hle1)
  rw [rateCoreFun_def]
  linarith [Real.log_le_log (by positivity) (show x⁻¹ ≤ 1 + 1 / x by rw [one_div]; linarith)]

private theorem exists_rateCoreFun_eq {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    ∃ x ∈ rateCoreOmega a, rateCoreFun a x = r := by
  obtain ⟨x₁, hx₁, hx₁mem⟩ := (((tendsto_rateCoreFun_nhdsWithin_zero a).eventually_ge_atTop
    r).and self_mem_nhdsWithin).exists
  have hx0 : 0 < x₁ := hx₁mem
  have hmem0 : x₁ ≤ rateThresholdInv a := by
    by_contra hgt; push Not at hgt
    linarith [(mem_rateCoreOmega_of_rateCoreFun_nonneg ha hx0 (hr.trans hx₁)).2]
  have hsub : Set.Icc x₁ (rateThresholdInv a) ⊆ rateCoreOmega a :=
    fun _ hy ↦ ⟨lt_of_lt_of_le hx0 hy.1, hy.2⟩
  have hivt := intermediate_value_Icc' hmem0 ((continuousOn_rateCoreFun a).mono
    fun _ hy ↦ (hsub hy).1)
  rw [rateCoreFun_rateThresholdInv ha] at hivt
  obtain ⟨x, hxIcc, hxeq⟩ := hivt ⟨hr, hx₁⟩; exact ⟨x, hsub hxIcc, hxeq⟩

/-- Inverse `f⁻¹(r)` of `rateCoreFun a` mapping `[0, ∞)` onto `rateCoreOmega a`. -/
def rateCoreInv (a r : ℝ) : ℝ := Function.invFunOn (rateCoreFun a) (rateCoreOmega a) r
/-- Definitional unfolding of `rateCoreInv`. -/
theorem rateCoreInv_def (a r : ℝ) :
    rateCoreInv a r = Function.invFunOn (rateCoreFun a) (rateCoreOmega a) r := by rfl

/-- Membership of `rateCoreInv a r` in `rateCoreOmega a` for `0 < a` and `0 ≤ r`. -/
theorem rateCoreInv_mem_rateCoreOmega {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    rateCoreInv a r ∈ rateCoreOmega a := by
  rw [rateCoreInv_def]; exact Function.invFunOn_mem (exists_rateCoreFun_eq ha hr)

/-- Positivity of `rateCoreInv a r` for `0 < a` and `0 ≤ r`. -/
theorem rateCoreInv_pos {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) : 0 < rateCoreInv a r :=
  (rateCoreInv_mem_rateCoreOmega ha hr).1

/-- Right inverse identity `rateCoreFun a (rateCoreInv a r) = r` for `0 < a` and `0 ≤ r`. -/
theorem rateCoreFun_rateCoreInv {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    rateCoreFun a (rateCoreInv a r) = r := by
  rw [rateCoreInv_def]; exact Function.invFunOn_eq (exists_rateCoreFun_eq ha hr)

/-- Left inverse identity `rateCoreInv a (rateCoreFun a x) = x` for `x ∈ rateCoreOmega a`. -/
theorem rateCoreInv_rateCoreFun {a x : ℝ} (ha : 0 < a) (hx : x ∈ rateCoreOmega a) :
    rateCoreInv a (rateCoreFun a x) = x := by
  rw [rateCoreInv_def]; exact (strictAntiOn_rateCoreFun_rateCoreOmega ha).injOn
    (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)

/-- Strict antitonicity of `rateCoreInv a` on `[0, ∞)`. -/
theorem strictAntiOn_rateCoreInv {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (rateCoreInv a) (Set.Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
  by_contra hle; push Not at hle
  have hanti := antitoneOn_rateCoreFun_rateCoreOmega ha
    (rateCoreInv_mem_rateCoreOmega ha hr₁) (rateCoreInv_mem_rateCoreOmega ha hr₂) hle
  rw [rateCoreFun_rateCoreInv ha hr₁, rateCoreFun_rateCoreInv ha hr₂] at hanti; linarith

/-- Minimum SINR threshold `1 / f⁻¹(R_req ln 2 / (1 - β))` for `R_req ≤ effRateFromSinr`. -/
def reqSinrThreshold (K L : ℕ) (ε Rreq : ℝ) : ℝ :=
  (rateCoreInv (penaltyCoeff K L ε) (Rreq * Real.log 2 / (1 - pilotFraction K L)))⁻¹
/-- Definitional unfolding of `reqSinrThreshold`. -/
theorem reqSinrThreshold_def (K L : ℕ) (ε Rreq : ℝ) : reqSinrThreshold K L ε Rreq =
    (rateCoreInv (penaltyCoeff K L ε) (Rreq * Real.log 2 / (1 - pilotFraction K L)))⁻¹ := by rfl

/-- Strict positivity of `reqSinrThreshold K L ε Rreq` under standing system parameters. -/
theorem reqSinrThreshold_pos {K L : ℕ} (hKL : K < L) {ε Rreq : ℝ} (hε0 : 0 < ε)
    (hεHalf : ε < 1 / 2) (hR : 0 ≤ Rreq) : 0 < reqSinrThreshold K L ε Rreq := by
  have ha := penaltyCoeff_pos hKL hε0 hεHalf
  have h1b := one_sub_pilotFraction_pos hKL; have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [reqSinrThreshold_def]; exact inv_pos.mpr (rateCoreInv_pos ha (by positivity))

/-- Equivalence between `Rreq ≤ effRateFromSinr K L ε γ` and `reqSinrThreshold K L ε Rreq ≤ γ`. -/
theorem effRateFromSinr_ge_iff {K L : ℕ} (hKL : K < L) {ε Rreq γ : ℝ} (hε0 : 0 < ε)
    (hεHalf : ε < 1 / 2) (hR : 0 ≤ Rreq) (hγ : 0 < γ) :
    Rreq ≤ effRateFromSinr K L ε γ ↔ reqSinrThreshold K L ε Rreq ≤ γ := by
  set a := penaltyCoeff K L ε; set r := Rreq * Real.log 2 / (1 - pilotFraction K L)
  have ha := penaltyCoeff_pos hKL hε0 hεHalf
  have h1b := one_sub_pilotFraction_pos hKL; have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < (1 - pilotFraction K L) / Real.log 2 := div_pos h1b hln2
  have hr : 0 ≤ r := by positivity
  have hxStar := rateCoreInv_mem_rateCoreOmega ha hr
  have hR_eq : Rreq = ((1 - pilotFraction K L) / Real.log 2) * r := by
    dsimp [r]; field_simp [h1b.ne', hln2.ne']
  rw [effRateFromSinr_def, reqSinrThreshold_def]; nth_rw 1 [hR_eq]; rw [mul_le_mul_iff_right₀ hc]
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hmem := mem_rateCoreOmega_of_rateCoreFun_nonneg ha (inv_pos.mpr hγ) (hr.trans hle)
    have hinv : γ⁻¹ ≤ rateCoreInv a r := by
      by_contra hgt; push Not at hgt
      linarith [strictAntiOn_rateCoreFun_rateCoreOmega ha hxStar hmem hgt,
        rateCoreFun_rateCoreInv ha hr]
    exact (inv_anti₀ (inv_pos.mpr hγ) hinv).trans_eq (inv_inv γ)
  · have hinv := (inv_anti₀ (inv_pos.mpr hxStar.1) hle).trans_eq (inv_inv (rateCoreInv a r))
    simpa only [rateCoreFun_rateCoreInv ha hr] using antitoneOn_rateCoreFun_rateCoreOmega ha
      ⟨inv_pos.mpr hγ, hinv.trans hxStar.2⟩ hxStar hinv

/-- Strict increasing monotonicity of `effRateFromSinr K L ε` on `[(g⁻¹(a))⁻¹, ∞)`. -/
theorem strictMonoOn_effRateFromSinr {K L : ℕ} (hKL : K < L) {ε : ℝ} (hε0 : 0 < ε)
    (hεHalf : ε < 1 / 2) : StrictMonoOn (effRateFromSinr K L ε)
      (Set.Ici (rateThresholdInv (penaltyCoeff K L ε))⁻¹) := by
  set a := penaltyCoeff K L ε; have ha := penaltyCoeff_pos hKL hε0 hεHalf
  have hc : 0 < (1 - pilotFraction K L) / Real.log 2 :=
    div_pos (one_sub_pilotFraction_pos hKL) (Real.log_pos one_lt_two)
  have hgpos : 0 < (rateThresholdInv a)⁻¹ := inv_pos.mpr (rateThresholdInv_pos ha)
  intro x hx y hy hxy; have hx0 : 0 < x := lt_of_lt_of_le hgpos hx
  rw [effRateFromSinr_def, effRateFromSinr_def]
  exact mul_lt_mul_of_pos_left (strictAntiOn_rateCoreFun_rateCoreOmega ha
    ⟨inv_pos.mpr (hx0.trans hxy), (inv_anti₀ hgpos hy).trans_eq (inv_inv _)⟩
    ⟨inv_pos.mpr hx0, (inv_anti₀ hgpos hx).trans_eq (inv_inv _)⟩ (inv_strictAnti₀ hx0 hxy)) hc

/-- Strict increasing monotonicity of `effRateAlt K L ε` on `[(g⁻¹(a))⁻¹, ∞)`. -/
theorem strictMonoOn_effRateAlt {K L : ℕ} (hKL : K < L) {ε : ℝ} (hε0 : 0 < ε)
    (hεHalf : ε < 1 / 2) :
    StrictMonoOn (effRateAlt K L ε) (Set.Ici (rateThresholdInv (penaltyCoeff K L ε))⁻¹) := by
  have hgpos : 0 < (rateThresholdInv (penaltyCoeff K L ε))⁻¹ :=
    inv_pos.mpr (rateThresholdInv_pos (penaltyCoeff_pos hKL hε0 hεHalf))
  intro x hx y hy hxy
  rw [← effRateFromSinr_eq_effRateAlt K L ε (lt_of_lt_of_le hgpos hx),
    ← effRateFromSinr_eq_effRateAlt K L ε (lt_of_lt_of_le hgpos hy)]
  exact strictMonoOn_effRateFromSinr hKL hε0 hεHalf hx hy hxy

/-! ### 3. Lemma 2: Concavity of Channel Dispersion and Square-Root Dispersion -/

private theorem hasDerivAt_channelDispersion {x : ℝ} (hx : -1 < x) :
    HasDerivAt channelDispersion (2 / (1 + x) ^ 3) x := by
  have hx1 : 1 + x ≠ 0 := by linarith
  have hpow := (hasDerivAt_fun_sq ((hasDerivAt_id' x).const_add (1 : ℝ))).inv (pow_ne_zero 2 hx1)
  refine (((hasDerivAt_const x (1 : ℝ)).fun_sub hpow).congr_of_eventuallyEq
    (Eventually.of_forall channelDispersion_def)).congr_deriv ?_; field_simp [hx1]; ring

/-- Concavity of `channelDispersion` on `[0, ∞)` (Appendix C). -/
theorem concaveOn_channelDispersion : ConcaveOn ℝ (Set.Ici 0) channelDispersion := by
  have hf'' : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt (fun t : ℝ ↦ 2 / (1 + t) ^ 3) (-6 / (1 + x) ^ 4)
        (interior (Set.Ici 0)) x := fun x hx ↦ by
    rw [interior_Ici] at hx; have hx1 : 1 + x ≠ 0 := by linarith [hx.out]
    refine ((hasDerivAt_const x (2 : ℝ)).fun_div (((hasDerivAt_id' x).const_add 1).pow 3)
      (pow_ne_zero 3 hx1)).hasDerivWithinAt.congr_deriv ?_; field_simp [hx1]; norm_num; ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0)
    (fun _ hx ↦ (hasDerivAt_channelDispersion (by linarith [hx.out])).continuousAt
      |>.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact (hasDerivAt_channelDispersion (by linarith [hx.out])).hasDerivWithinAt)
    hf'' fun x hx ↦ by
      rw [interior_Ici] at hx
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg (by linarith [hx.out]) 4)

/-- Concavity of `sqrtDispersion` on `[0, ∞)` (Lemma 2). -/
theorem concaveOn_sqrtDispersion : ConcaveOn ℝ (Set.Ici 0) sqrtDispersion :=
  ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ by
    simpa only [sqrtDispersion_def, smul_eq_mul] using
      (Real.strictConcaveOn_sqrt.concaveOn.2 (channelDispersion_nonneg hx)
        (channelDispersion_nonneg hy) ha hb hab).trans
        (Real.sqrt_le_sqrt (concaveOn_channelDispersion.2 hx hy ha hb hab))⟩

/-! ### 4. Lemma 3, Tangent Comparison `G ≤ F ≤ S`, and Linear-vs-Logarithmic Ordering -/

/-- Derivative of `sqrtDispersion` on `(0, ∞)`. -/
def sqrtDispersionDeriv (x : ℝ) : ℝ := 1 / ((1 + x) ^ 2 * Real.sqrt (x ^ 2 + 2 * x))
/-- Definitional unfolding of `sqrtDispersionDeriv`. -/
theorem sqrtDispersionDeriv_def (x : ℝ) :
    sqrtDispersionDeriv x = 1 / ((1 + x) ^ 2 * Real.sqrt (x ^ 2 + 2 * x)) := by rfl

/-- Derivative of `sqrtDispersion` on `(0, ∞)`. -/
theorem hasDerivAt_sqrtDispersion {x : ℝ} (hx : 0 < x) :
    HasDerivAt sqrtDispersion (sqrtDispersionDeriv x) x := by
  have hVpos : channelDispersion x ≠ 0 := by rw [channelDispersion_eq_div (by linarith)]; positivity
  refine (((hasDerivAt_channelDispersion (by linarith)).sqrt hVpos).congr_of_eventuallyEq
    (Eventually.of_forall sqrtDispersion_def)).congr_deriv ?_
  rw [← sqrtDispersion_def, sqrtDispersion_eq_div hx.le, sqrtDispersionDeriv_def]
  field_simp [(by positivity : 1 + x ≠ 0), (by positivity : Real.sqrt (x ^ 2 + 2 * x) ≠ 0)]; ring

/-- Logarithmic slope coefficient `ρ(x̃)` for Lemma 3. -/
def sqrtDispersionApproxCoeff (xTilde : ℝ) : ℝ :=
  xTilde / Real.sqrt (xTilde ^ 2 + 2 * xTilde) -
    xTilde * Real.sqrt (xTilde ^ 2 + 2 * xTilde) / (1 + xTilde) ^ 2
/-- Definitional unfolding of `sqrtDispersionApproxCoeff`. -/
theorem sqrtDispersionApproxCoeff_def (xTilde : ℝ) :
    sqrtDispersionApproxCoeff xTilde = xTilde / Real.sqrt (xTilde ^ 2 + 2 * xTilde) -
      xTilde * Real.sqrt (xTilde ^ 2 + 2 * xTilde) / (1 + xTilde) ^ 2 := by rfl

/-- Identity `sqrtDispersionApproxCoeff x̃ = x̃ * sqrtDispersionDeriv x̃` for `x̃ > 0`. -/
theorem sqrtDispersionApproxCoeff_eq {xTilde : ℝ} (hx : 0 < xTilde) :
    sqrtDispersionApproxCoeff xTilde = xTilde * sqrtDispersionDeriv xTilde := by
  have hrs : Real.sqrt (xTilde ^ 2 + 2 * xTilde) ≠ 0 := by positivity
  have hs2 := Real.sq_sqrt (by positivity : 0 ≤ xTilde ^ 2 + 2 * xTilde)
  rw [sqrtDispersionApproxCoeff_def, sqrtDispersionDeriv_def]
  generalize Real.sqrt (xTilde ^ 2 + 2 * xTilde) = s at hrs hs2 ⊢
  field_simp [(by positivity : 1 + xTilde ≠ 0), hrs]; rw [hs2]; ring

/-- Strict positivity of `sqrtDispersionApproxCoeff x̃` for `0 < x̃`. -/
theorem sqrtDispersionApproxCoeff_pos {xTilde : ℝ} (hx : 0 < xTilde) :
    0 < sqrtDispersionApproxCoeff xTilde := by
  rw [sqrtDispersionApproxCoeff_eq hx, sqrtDispersionDeriv_def]; positivity

/-- Logarithmic approximation constant `η(x̃)` for Lemma 3. -/
def sqrtDispersionApproxConst (xTilde : ℝ) : ℝ :=
  sqrtDispersion xTilde - sqrtDispersionApproxCoeff xTilde * Real.log xTilde
/-- Definitional unfolding of `sqrtDispersionApproxConst`. -/
theorem sqrtDispersionApproxConst_def (xTilde : ℝ) : sqrtDispersionApproxConst xTilde =
    sqrtDispersion xTilde - sqrtDispersionApproxCoeff xTilde * Real.log xTilde := by rfl

/-- Logarithmic upper-bound approximation `F(x) = ρ(x̃) ln(x) + η(x̃)` for `sqrtDispersion x`. -/
def sqrtDispersionLogApprox (xTilde x : ℝ) : ℝ :=
  sqrtDispersionApproxCoeff xTilde * Real.log x + sqrtDispersionApproxConst xTilde
/-- Definitional unfolding of `sqrtDispersionLogApprox`. -/
theorem sqrtDispersionLogApprox_def (xTilde x : ℝ) : sqrtDispersionLogApprox xTilde x =
    sqrtDispersionApproxCoeff xTilde * Real.log x + sqrtDispersionApproxConst xTilde := by rfl

/-- Exact agreement `F(x̃) = G(x̃)` at the expansion point. -/
@[simp] theorem sqrtDispersionLogApprox_self (xTilde : ℝ) :
    sqrtDispersionLogApprox xTilde xTilde = sqrtDispersion xTilde := by
  rw [sqrtDispersionLogApprox_def, sqrtDispersionApproxConst_def]; ring

/-- Linear tangent upper-bound approximation `S(x) = G(x̃) + G'(x̃) (x - x̃)`. -/
def sqrtDispersionLinApprox (xTilde x : ℝ) : ℝ :=
  sqrtDispersion xTilde + sqrtDispersionDeriv xTilde * (x - xTilde)
/-- Definitional unfolding of `sqrtDispersionLinApprox`. -/
theorem sqrtDispersionLinApprox_def (xTilde x : ℝ) : sqrtDispersionLinApprox xTilde x =
    sqrtDispersion xTilde + sqrtDispersionDeriv xTilde * (x - xTilde) := by rfl

/-- Exact agreement `S(x̃) = G(x̃)` at the expansion point. -/
@[simp] theorem sqrtDispersionLinApprox_self (xTilde : ℝ) :
    sqrtDispersionLinApprox xTilde xTilde = sqrtDispersion xTilde := by
  rw [sqrtDispersionLinApprox_def]; ring

private theorem hasDerivAt_sqrtDispersionLogApprox (xTilde : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (sqrtDispersionLogApprox xTilde) (sqrtDispersionApproxCoeff xTilde / x) x :=
  (((Real.hasDerivAt_log hx.ne').const_mul (sqrtDispersionApproxCoeff xTilde)).fun_add
    (hasDerivAt_const x (sqrtDispersionApproxConst xTilde))).congr_of_eventuallyEq
    (Eventually.of_forall (sqrtDispersionLogApprox_def xTilde)) |>.congr_deriv (by ring)

/-- Derivative agreement `F'(x̃) = G'(x̃)` for `0 < x̃`. -/
theorem hasDerivAt_sqrtDispersionLogApprox_self {xTilde : ℝ} (hx : 0 < xTilde) :
    HasDerivAt (sqrtDispersionLogApprox xTilde) (sqrtDispersionDeriv xTilde) xTilde := by
  refine (hasDerivAt_sqrtDispersionLogApprox xTilde hx).congr_deriv ?_
  rw [sqrtDispersionApproxCoeff_eq hx]; field_simp [hx.ne']

private theorem strictMonoOn_sqrtDispersionAuxU :
    StrictMonoOn (fun x : ℝ ↦ Real.sqrt (1 + 2 / x) * (x + 1) ^ 2)
      (Set.Ici ((Real.sqrt 17 - 3) / 4)) := by
  set c := (Real.sqrt 17 - 3) / 4; have hc0 := lemma3_const_pos
  have hderiv : ∀ x ∈ Set.Ioi c, HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + 2 / t) * (t + 1) ^ 2)
      ((x + 1) * (2 * x ^ 2 + 3 * x - 1) / (x ^ 2 * Real.sqrt (1 + 2 / x))) x := fun x hx ↦ by
    have hx0 : 0 < x := hc0.trans hx
    have hrs : Real.sqrt (1 + 2 / x) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 + 2 / x)
    refine ((((hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_const x (2 : ℝ)).fun_div
      (hasDerivAt_id' x) hx0.ne')).sqrt (by positivity)).fun_mul (hasDerivAt_fun_sq
      ((hasDerivAt_id' x).add_const 1))).congr_deriv ?_
    generalize Real.sqrt (1 + 2 / x) = s at hrs hsq ⊢
    field_simp [hx0.ne', hrs]; rw [hsq]; field_simp [hx0.ne']; ring
  refine strictMonoOn_of_deriv_pos (convex_Ici c) (fun x hx ↦ have hx0 : 0 < x := hc0.trans_le hx
      ((continuousAt_const.add (continuousAt_const.div continuousAt_id hx0.ne')).sqrt.mul
        ((continuousAt_id.add continuousAt_const).pow 2)).continuousWithinAt) fun x hx ↦ by
    rw [interior_Ici] at hx; have hx0 : 0 < x := hc0.trans hx; rw [(hderiv x hx).deriv]
    have hxc : 0 < x - c := sub_pos.mpr hx
    have hfac : 2 * x ^ 2 + 3 * x - 1 = 2 * (x - c) * (x + (Real.sqrt 17 + 3) / 4) := by
      dsimp [c]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)]
    have h17 : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
    exact div_pos (mul_pos (by positivity) (hfac ▸ by positivity)) (by positivity)

/-- Logarithmic upper bound `sqrtDispersion x ≤ sqrtDispersionLogApprox x̃ x` for
`x̃, x ≥ (√17 - 3) / 4` (Lemma 3). -/
theorem sqrtDispersion_le_logApprox {xTilde x : ℝ} (hxTilde : (Real.sqrt 17 - 3) / 4 ≤ xTilde)
    (hx : (Real.sqrt 17 - 3) / 4 ≤ x) :
    sqrtDispersion x ≤ sqrtDispersionLogApprox xTilde x := by
  rcases eq_or_ne x xTilde with rfl | hne; · simp
  have hc0 := lemma3_const_pos; have hxt0 := hc0.trans_le hxTilde; have hx0 := hc0.trans_le hx
  set H : ℝ → ℝ := fun t ↦ sqrtDispersionLogApprox xTilde t - sqrtDispersion t
  let U : ℝ → ℝ := fun t ↦ Real.sqrt (1 + 2 / t) * (t + 1) ^ 2
  have hmul (u : ℝ) (hu : 0 < u) : Real.sqrt (1 + 2 / u) * u = Real.sqrt (u ^ 2 + 2 * u) := by
    nth_rw 2 [← Real.sqrt_sq hu.le]; rw [← Real.sqrt_mul (by positivity) (u ^ 2)]
    congr 1; field_simp [hu.ne']
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt H ((U t - U xTilde) * (t * xTilde) /
      (t * Real.sqrt (xTilde ^ 2 + 2 * xTilde) * (1 + xTilde) ^ 2 *
        Real.sqrt (t ^ 2 + 2 * t) * (1 + t) ^ 2)) t := fun t ht ↦ by
    refine ((hasDerivAt_sqrtDispersionLogApprox xTilde ht).sub
      (hasDerivAt_sqrtDispersion ht)).congr_deriv ?_
    rw [show (U t - U xTilde) * (t * xTilde) = (Real.sqrt (1 + 2 / t) * t) * xTilde *
        (t + 1) ^ 2 - (Real.sqrt (1 + 2 / xTilde) * xTilde) * t * (xTilde + 1) ^ 2 by
          dsimp [U]; ring, hmul t ht, hmul xTilde hxt0, sqrtDispersionApproxCoeff_eq hxt0,
      sqrtDispersionDeriv_def, sqrtDispersionDeriv_def]
    field_simp [ht.ne', hxt0.ne', (by positivity : Real.sqrt (xTilde ^ 2 + 2 * xTilde) ≠ 0),
      (by positivity : Real.sqrt (t ^ 2 + 2 * t) ≠ 0), (by positivity : 1 + xTilde ≠ 0),
      (by positivity : 1 + t ≠ 0)]; ring
  have hH : 0 < H x := pos_of_deriv_sign hxt0 hx0 hne (by simp [H]) hderiv
    (fun t hxt htx ↦ have ht0 := hx0.trans hxt; div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr (strictMonoOn_sqrtDispersionAuxU (hx.trans hxt.le) hxTilde htx))
      (by positivity)) (by positivity))
    (fun t hxt _ ↦ have ht0 := hxt0.trans hxt; div_pos (mul_pos (sub_pos.mpr
      (strictMonoOn_sqrtDispersionAuxU hxTilde (hxTilde.trans hxt.le) hxt)) (by positivity))
      (by positivity))
  change 0 < sqrtDispersionLogApprox xTilde x - sqrtDispersion x at hH; linarith

/-- Linear tangent upper bound `sqrtDispersion x ≤ sqrtDispersionLinApprox x̃ x`. -/
theorem sqrtDispersion_le_linApprox {xTilde x : ℝ} (hxTilde : 0 < xTilde) (hx : 0 ≤ x) :
    sqrtDispersion x ≤ sqrtDispersionLinApprox xTilde x := by
  rw [sqrtDispersionLinApprox_def]
  rcases lt_trichotomy x xTilde with hlt | rfl | hgt
  · have hs := concaveOn_sqrtDispersion.le_slope_of_hasDerivAt hx hxTilde.le hlt
      (hasDerivAt_sqrtDispersion hxTilde)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hs; linarith
  · simp
  · have hs := concaveOn_sqrtDispersion.slope_le_of_hasDerivAt hxTilde.le hx hgt
      (hasDerivAt_sqrtDispersion hxTilde)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hs; linarith

/-- Strict comparison `F(x) < S(x)` for `x̃ > 0`, `x > 0`, and `x ≠ x̃`. -/
theorem sqrtDispersionLogApprox_lt_linApprox {xTilde x : ℝ} (hxTilde : 0 < xTilde) (hx : 0 < x)
    (hne : x ≠ xTilde) : sqrtDispersionLogApprox xTilde x < sqrtDispersionLinApprox xTilde x := by
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hx hxTilde)
    fun heq ↦ hne ((div_eq_one_iff_eq hxTilde.ne').mp heq)
  rw [Real.log_div hx.ne' hxTilde.ne'] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog (sqrtDispersionApproxCoeff_pos hxTilde)
  rw [mul_sub, sqrtDispersionApproxCoeff_eq hxTilde] at hmul
  have hdiv : xTilde * sqrtDispersionDeriv xTilde * (x / xTilde - 1) =
      sqrtDispersionDeriv xTilde * (x - xTilde) := by field_simp [hxTilde.ne']
  rw [sqrtDispersionLogApprox_def, sqrtDispersionApproxConst_def, sqrtDispersionLinApprox_def,
    sqrtDispersionApproxCoeff_eq hxTilde]
  linarith

/-- Global comparison `F(x) ≤ S(x)` for all `x̃ > 0` and `x > 0`. -/
theorem sqrtDispersionLogApprox_le_linApprox {xTilde x : ℝ} (hxTilde : 0 < xTilde) (hx : 0 < x) :
    sqrtDispersionLogApprox xTilde x ≤ sqrtDispersionLinApprox xTilde x := by
  rcases eq_or_ne x xTilde with rfl | hne; · simp
  exact (sqrtDispersionLogApprox_lt_linApprox hxTilde hx hne).le

/-- Counterexample to the reversed Section 3.1 prose claim `S(x) ≤ F(x)` at `x̃ = 3, x = 6`. -/
theorem not_sqrtDispersionLinApprox_le_logApprox :
    ¬ (∀ xTilde ≥ (Real.sqrt 17 - 3) / 4, ∀ x ≥ (Real.sqrt 17 - 3) / 4,
      sqrtDispersionLinApprox xTilde x ≤ sqrtDispersionLogApprox xTilde x) := by
  intro h; have h17 : Real.sqrt 17 < 5 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5)).mpr
    (by norm_num)
  linarith [h 3 (by linarith) 6 (by linarith),
    sqrtDispersionLogApprox_lt_linApprox (xTilde := 3) (x := 6) (by norm_num) (by norm_num)
      (by norm_num)]

/-! ### 5. Lemma 4, Positive GP Weights, and Surrogate Lower Bound -/

/-- Logarithmic slope coefficient `ρ̂(x̃) = x̃ / (1 + x̃)` for Lemma 4. -/
def logOneAddApproxCoeff (xTilde : ℝ) : ℝ := xTilde / (1 + xTilde)
/-- Definitional unfolding of `logOneAddApproxCoeff`. -/
theorem logOneAddApproxCoeff_def (xTilde : ℝ) :
    logOneAddApproxCoeff xTilde = xTilde / (1 + xTilde) := by rfl

/-- Logarithmic constant `η̂(x̃) = ln(1 + x̃) - (x̃ / (1 + x̃)) ln(x̃)` for Lemma 4. -/
def logOneAddApproxConst (xTilde : ℝ) : ℝ :=
  Real.log (1 + xTilde) - xTilde / (1 + xTilde) * Real.log xTilde
/-- Definitional unfolding of `logOneAddApproxConst`. -/
theorem logOneAddApproxConst_def (xTilde : ℝ) : logOneAddApproxConst xTilde =
    Real.log (1 + xTilde) - xTilde / (1 + xTilde) * Real.log xTilde := by rfl

/-- Logarithmic lower-bound approximation `ρ̂(x̃) ln(x) + η̂(x̃)` for `ln(1 + x)`. -/
def logOneAddApprox (xTilde x : ℝ) : ℝ :=
  logOneAddApproxCoeff xTilde * Real.log x + logOneAddApproxConst xTilde
/-- Definitional unfolding of `logOneAddApprox`. -/
theorem logOneAddApprox_def (xTilde x : ℝ) : logOneAddApprox xTilde x =
    logOneAddApproxCoeff xTilde * Real.log x + logOneAddApproxConst xTilde := by rfl

/-- Exact agreement `logOneAddApprox x̃ x̃ = ln(1 + x̃)`. -/
@[simp] theorem logOneAddApprox_self (xTilde : ℝ) :
    logOneAddApprox xTilde xTilde = Real.log (1 + xTilde) := by
  rw [logOneAddApprox_def, logOneAddApproxCoeff_def, logOneAddApproxConst_def]; ring

private theorem logOneAddApprox_lt_log_one_add {xTilde x : ℝ} (hxTilde : 0 < xTilde) (hx : 0 < x)
    (hne : x ≠ xTilde) : logOneAddApprox xTilde x < Real.log (1 + x) := by
  set D : ℝ → ℝ := fun t ↦ Real.log (1 + t) - logOneAddApprox xTilde t
  have hD_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt D ((t - xTilde) / (t * (1 + t) * (1 + xTilde))) t := fun t ht ↦ by
    refine ((((hasDerivAt_id' t).const_add 1).log (by positivity)).sub
      ((((Real.hasDerivAt_log ht.ne').const_mul (logOneAddApproxCoeff xTilde)).fun_add
        (hasDerivAt_const t (logOneAddApproxConst xTilde))).congr_of_eventuallyEq
        (Eventually.of_forall (logOneAddApprox_def xTilde)))).congr_deriv ?_
    rw [logOneAddApproxCoeff_def]
    field_simp [ht.ne', show 1 + t ≠ 0 by positivity, show 1 + xTilde ≠ 0 by positivity]; ring
  have hDpos : 0 < D x := pos_of_deriv_sign hxTilde hx hne (by simp [D]) hD_deriv
    (fun t hxt htx ↦ have ht0 := hx.trans hxt; div_neg_of_neg_of_pos (sub_neg.mpr htx)
      (by positivity))
    (fun t hxt _ ↦ have ht0 := hxTilde.trans hxt; div_pos (sub_pos.mpr hxt) (by positivity))
  change 0 < Real.log (1 + x) - logOneAddApprox xTilde x at hDpos; linarith

/-- Logarithmic lower bound `logOneAddApprox x̃ x ≤ ln(1 + x)` for `x̃, x > 0` (Lemma 4). -/
theorem logOneAddApprox_le_log_one_add {xTilde x : ℝ} (hxTilde : 0 < xTilde) (hx : 0 < x) :
    logOneAddApprox xTilde x ≤ Real.log (1 + x) := by
  rcases eq_or_ne x xTilde with rfl | hne; · simp
  exact (logOneAddApprox_lt_log_one_add hxTilde hx hne).le

/-- Equality characterization in Lemma 4: `logOneAddApprox x̃ x = ln(1 + x) ↔ x = x̃`. -/
theorem logOneAddApprox_eq_log_one_add_iff {xTilde x : ℝ} (hxTilde : 0 < xTilde) (hx : 0 < x) :
    logOneAddApprox xTilde x = Real.log (1 + x) ↔ x = xTilde :=
  ⟨fun heq ↦ by_contra fun hne ↦ by linarith [logOneAddApprox_lt_log_one_add hxTilde hx hne],
    by rintro rfl; simp⟩

/-- Identity relating `ρ̂(x) - a ρ(x)` to `-x⁻¹ f'(x⁻¹)`. -/
theorem sub_coeff_eq_neg_inv_mul_rateCoreDeriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    logOneAddApproxCoeff x - a * sqrtDispersionApproxCoeff x = -x⁻¹ * rateCoreDeriv a x⁻¹ := by
  rw [logOneAddApproxCoeff_def, sqrtDispersionApproxCoeff_eq hx, sqrtDispersionDeriv_def,
    rateCoreDeriv_def, show x ^ 2 + 2 * x = x ^ 2 * (2 * x⁻¹ + 1) by field_simp [hx.ne']; ring,
    Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  field_simp [hx.ne', (by positivity : 1 + x ≠ 0), (by positivity : x⁻¹ + 1 ≠ 0),
    (by positivity : Real.sqrt (2 * x⁻¹ + 1) ≠ 0)]; ring

/-- Positivity of `ρ̂(x) - a ρ(x)` whenever `0 < a`, `0 < x`, and `x⁻¹ ∈ rateCoreOmega a`. -/
theorem sub_coeff_pos_of_inv_mem_omega {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hxMem : x⁻¹ ∈ rateCoreOmega a) :
    0 < logOneAddApproxCoeff x - a * sqrtDispersionApproxCoeff x := by
  rw [sub_coeff_eq_neg_inv_mul_rateCoreDeriv a hx]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.mpr hx))
    (rateCoreDeriv_neg_of_mem_rateCoreOmega ha hxMem)

/-- Transformed GP exponent weight `ŵ_k = w̃_k (ρ̂(x̃) - a_k ρ(x̃))`. -/
def gpWeightCoeff (K L : ℕ) (w ε xTilde : ℝ) : ℝ := scaledWeight K L w *
  (logOneAddApproxCoeff xTilde - penaltyCoeff K L ε * sqrtDispersionApproxCoeff xTilde)
/-- Definitional unfolding of `gpWeightCoeff`. -/
theorem gpWeightCoeff_def (K L : ℕ) (w ε xTilde : ℝ) : gpWeightCoeff K L w ε xTilde =
    scaledWeight K L w * (logOneAddApproxCoeff xTilde -
      penaltyCoeff K L ε * sqrtDispersionApproxCoeff xTilde) := by rfl

/-- Strict positivity of `gpWeightCoeff` whenever `x̃⁻¹ ∈ rateCoreOmega a_k`. -/
theorem gpWeightCoeff_pos {K L : ℕ} (hKL : K < L) {w ε xTilde : ℝ} (hw : 0 < w) (hε0 : 0 < ε)
    (hεHalf : ε < 1 / 2) (hx : 0 < xTilde)
    (hxMem : xTilde⁻¹ ∈ rateCoreOmega (penaltyCoeff K L ε)) :
    0 < gpWeightCoeff K L w ε xTilde := by
  rw [gpWeightCoeff_def]; exact mul_pos (scaledWeight_pos hKL hw)
    (sub_coeff_pos_of_inv_mem_omega (penaltyCoeff_pos hKL hε0 hεHalf) hx hxMem)

/-- Algebraic rewrite splitting the surrogate sum into `gpWeightCoeff * ln χ_k` plus constants. -/
theorem surrogate_eq_gpWeightCoeff_sum (K L : ℕ) (w ε χTilde χ : Fin K → ℝ) :
    ∑ k : Fin K, scaledWeight K L (w k) * (logOneAddApprox (χTilde k) (χ k) -
        penaltyCoeff K L (ε k) * sqrtDispersionLogApprox (χTilde k) (χ k)) =
      ∑ k : Fin K, (gpWeightCoeff K L (w k) (ε k) (χTilde k) * Real.log (χ k) +
        scaledWeight K L (w k) * (logOneAddApproxConst (χTilde k) -
          penaltyCoeff K L (ε k) * sqrtDispersionApproxConst (χTilde k))) :=
  Finset.sum_congr rfl fun k _ ↦ by
    rw [gpWeightCoeff_def, logOneAddApprox_def, sqrtDispersionLogApprox_def]; ring

private theorem surrogate_term_le {K L : ℕ} (hKL : K < L) {w ε xTilde x : ℝ} (hw : 0 < w)
    (hε0 : 0 < ε) (hεHalf : ε < 1 / 2) (hxTilde : (Real.sqrt 17 - 3) / 4 ≤ xTilde)
    (hx : (Real.sqrt 17 - 3) / 4 ≤ x) : scaledWeight K L w *
      (logOneAddApprox xTilde x - penaltyCoeff K L ε * sqrtDispersionLogApprox xTilde x) ≤
      scaledWeight K L w * (Real.log (1 + x) - penaltyCoeff K L ε * sqrtDispersion x) :=
  mul_le_mul_of_nonneg_left (sub_le_sub (logOneAddApprox_le_log_one_add
    (lemma3_const_pos.trans_le hxTilde) (lemma3_const_pos.trans_le hx))
    (mul_le_mul_of_nonneg_left (sqrtDispersion_le_logApprox hxTilde hx)
      (penaltyCoeff_pos hKL hε0 hεHalf).le)) (scaledWeight_pos hKL hw).le

/-- Global finite-sum surrogate lower bound on `weightedSumAuxObj`. -/
theorem weightedSumAuxObj_ge_surrogate {K L : ℕ} (hKL : K < L) {w ε χTilde χ : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hχTilde : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ χTilde k)
    (hχ : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ χ k) :
    ∑ k : Fin K, scaledWeight K L (w k) * (logOneAddApprox (χTilde k) (χ k) -
        penaltyCoeff K L (ε k) * sqrtDispersionLogApprox (χTilde k) (χ k)) ≤
      weightedSumAuxObj K L w ε χ :=
  (weightedSumAuxObj_def K L w ε χ).symm ▸ Finset.sum_le_sum fun k _ ↦
    surrogate_term_le hKL (hw k) (hε0 k) (hεHalf k) (hχTilde k) (hχ k)

/-- Equality in `weightedSumAuxObj_ge_surrogate` iff `χ k = χTilde k` for every `k`. -/
theorem weightedSumAuxObj_eq_surrogate_iff {K L : ℕ} (hKL : K < L) {w ε χTilde χ : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hε0 : ∀ k, 0 < ε k) (hεHalf : ∀ k, ε k < 1 / 2)
    (hχTilde : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ χTilde k)
    (hχ : ∀ k, (Real.sqrt 17 - 3) / 4 ≤ χ k) :
    (∑ k : Fin K, scaledWeight K L (w k) * (logOneAddApprox (χTilde k) (χ k) -
        penaltyCoeff K L (ε k) * sqrtDispersionLogApprox (χTilde k) (χ k))) =
        weightedSumAuxObj K L w ε χ ↔ ∀ k, χ k = χTilde k := by
  have hc0 := lemma3_const_pos; rw [weightedSumAuxObj_def, Finset.sum_eq_sum_iff_of_le
    fun k _ ↦ surrogate_term_le hKL (hw k) (hε0 k) (hεHalf k) (hχTilde k) (hχ k)]
  refine ⟨fun heq k ↦ ?_, fun heq k _ ↦ by rw [heq k, logOneAddApprox_self,
    sqrtDispersionLogApprox_self]⟩
  have hinner := mul_left_cancel₀ (scaledWeight_pos hKL (hw k)).ne' (heq k (Finset.mem_univ k))
  have ht0 := hc0.trans_le (hχTilde k); have hx0 := hc0.trans_le (hχ k)
  have hlog_le := logOneAddApprox_le_log_one_add ht0 hx0
  have hG_le := mul_le_mul_of_nonneg_left (sqrtDispersion_le_logApprox (hχTilde k) (hχ k))
    (penaltyCoeff_pos hKL (hε0 k) (hεHalf k)).le
  exact (logOneAddApprox_eq_log_one_add_iff ht0 hx0).mp (by linarith)

end Papers.arxiv_1912_12438

end
