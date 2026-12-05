module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ren, Cunhua Pan, Yansha Deng, Maged
   Elkashlan, Arumugam Nallanathan, "Joint Power and Blocklength Optimization for URLLC in a
   Factory Automation Scenario", arXiv:1911.13050 (v1), https://arxiv.org/abs/1911.13050.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_13050.Oma
public import Papers.arxiv_1911_13050.Noma
public import Papers.arxiv_1911_13050.Relay
public import Papers.arxiv_1911_13050.CNoma
public import Papers.arxiv_1911_13050.MultiDeviceOma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Joint Non-Vacuity Witnesses and Formal Counterexamples for Errata

This module provides:
1. **Joint non-vacuity witnesses** showing that all five resource-allocation feasibility
   predicates (`OmaFeasible`, `NomaFeasible`, `RelayFeasible`, `CNomaFeasible`, and
   `MultiOmaFeasible`) are jointly satisfiable on genuine non-degenerate factory-automation
   channel parameters ($h_1 > h_2 > 0$, $h_3 > 0$, $D > 0$, $E_{\mathrm{tot}} > 0$,
   $\varepsilon_1^{\max} \in (0, 1)$, $M \ge 2$).
2. **Formal counterexamples** for each of the five mathematical discrepancies identified in
   `arXiv:1911.13050v1`:
   - **Erratum 1 (Section III.A, Eqs. (10)–(11), lines 213–215)**: omission of the $1/h_1$ factor
     in the printed first and second derivatives of $g(m_1) = \frac{m_1}{h_1}(2^{D/m_1} - 1)$.
   - **Erratum 2 (Section III.D Remark, Eq. (56), lines 726–730)**: the specific choice
     $p_2 = (2^{D/m_1} - 1)/h_2$, $p_1 = (2^{2D/m_1} - 1)/h_1 - p_2$, and
     $p_s = p_1 + p_2 = (2^{2D/m_1} - 1)/h_1$ yields
     $\varepsilon_1^{\mathrm{relay}} = 1/2 > \varepsilon_1^{\max}$ (and $p_1 \le 0$ whenever
     $h_1 / h_2 \ge 2^{D/m_1} + 1$).
   - **Erratum 3 (Section IV.B, Problem (57), constraint (57d), line 751)**: the blocklength sum
     constraint $\sum_{k=1}^K m_k \le M$ can be strictly slack at the global optimum.
   - **Erratum 4 (Theorem 3, Section IV.C, line 771; Appendix D, lines 1091–1094)**:
     $g(m_k) = \frac{m_k}{h_k}(2^{D/m_k + A_k/\sqrt{m_k}} - 1)$ is strictly convex on
     $(0, s_+^2)$ but not monotonically decreasing on all of $(0, s_+^2)$.
   - **Erratum 5 (Section IV.D, Eq. (68), line 824)**: sign error `- M - m_K` instead of
     `- (M - m_K)` in the partial Lagrangian for Problem (67).

## Main declarations

- `exists_omaFeasible`, `exists_nomaFeasible`, `exists_relayFeasible`, `exists_cnomaFeasible`,
  `exists_multiOmaFeasible`.
- `erratum1_missing_channel_gain_in_energyCost_derivs`.
- `erratum2_relay_remark_eq56_infeasible`.
- `erratum3_multiOma_blocklength_sum_strict_inequality`.
- `erratum4_theorem3_energy_not_monotone_on_convex_interval`.
- `erratum5_multiOma_lagrangian_sign_typo`.

## Source correspondence

From `arXiv:1911.13050v1`:
- Feasibility non-vacuity: Problems `\label{initial-pro1}`, `\label{Ktarget}`.
- Erratum 1: Section III.A (`\label{deri_gm}` display, Eqs. (10)–(11), lines 213–215).
- Erratum 2: Section III.D Remark (`\label{dwefrswq}`, Eq. (56), lines 726–730).
- Erratum 3: Section IV.B (`\label{Ktarget}`, line 751).
- Erratum 4: Section IV.C Theorem 3 (`\label{theorem3}`, line 771) and Appendix D (lines 1091–1094).
- Erratum 5: Section IV.D (`\label{Kadwaqwdwt}`, Eq. (68), line 824).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_13050

open Filter Set PaperLib

/-! ### Part 0: Auxiliary Finite-Blocklength and Gaussian Tail Bounds -/

/-- Second-order lower bound `t - t^2 / 2 ≤ Real.log (1 + t)` for `0 ≤ t`. -/
private theorem sub_half_sq_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  let f : ℝ → ℝ := fun s ↦ Real.log (1 + s) - (s - s ^ 2 / 2)
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt f (s ^ 2 / (1 + s)) s := by
    intro s hs
    have hs0 : 0 ≤ s := mem_Ici.mp hs
    have h1s : 0 < 1 + s := by linarith
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + s)) s := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) (0 + 1) s :=
        (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)
      exact ((Real.hasDerivAt_log h1s.ne').comp s hlin).congr_deriv (by ring)
    have hpoly : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - 2 * s ^ (2 - 1) / 2) s :=
      (hasDerivAt_id' s).sub ((hasDerivAt_pow 2 s).div_const 2)
    refine (hlog.sub hpoly).congr_deriv ?_
    field_simp [h1s.ne']
    ring
  have hcont : ContinuousOn f (Ici 0) := fun s hs ↦
    (hd s hs).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Ici, mem_Ioi] at hs
        rw [(hd s hs.le).deriv]
        positivity
  have h0 : f 0 ≤ f t := hmono (by simp) ht ht
  dsimp [f] at h0
  simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

/-- Global algebraic-log upper bound `(1 + u) * Real.log (1 + u) ≤ (7 / 8) * u * Real.sqrt (2 + u)`
for all `0 ≤ u`. -/
private theorem mul_one_add_log_le_seven_eighths {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) * Real.log (1 + u) ≤ (7 / 8) * u * Real.sqrt (2 + u) := by
  let φ : ℝ → ℝ := fun t ↦ (7 / 8) * ((t ^ 2 - 2) * t) / (t ^ 2 - 1) - Real.log (t ^ 2 - 1)
  have hd : ∀ t ∈ Ioi (1 : ℝ),
      HasDerivAt φ ((7 * t ^ 4 - 16 * t ^ 3 - 7 * t ^ 2 + 16 * t + 14) /
        (8 * (t ^ 2 - 1) ^ 2)) t := by
    intro t ht
    have ht1 : 1 < t := mem_Ioi.mp ht
    have hden_pos : 0 < t ^ 2 - 1 := by nlinarith
    have hnum : HasDerivAt (fun x : ℝ ↦ (7 / 8) * ((x ^ 2 - 2) * x))
        ((7 / 8) * (3 * t ^ 2 - 2)) t := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 2) (2 * t) t :=
        ((hasDerivAt_pow 2 t).sub_const 2).congr_deriv (by push_cast; ring)
      have hm : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 2) * x) (2 * t * t + (t ^ 2 - 2) * 1) t :=
        hp.mul (hasDerivAt_id' t)
      exact (hm.const_mul (7 / 8 : ℝ)).congr_deriv (by ring)
    have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * t) t :=
      ((hasDerivAt_pow 2 t).sub_const 1).congr_deriv (by push_cast; ring)
    have hquot : HasDerivAt (fun x : ℝ ↦ (7 / 8) * ((x ^ 2 - 2) * x) / (x ^ 2 - 1))
        ((7 / 8 * (3 * t ^ 2 - 2) * (t ^ 2 - 1) -
          7 / 8 * ((t ^ 2 - 2) * t) * (2 * t)) / (t ^ 2 - 1) ^ 2) t :=
      hnum.fun_div hden hden_pos.ne'
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x ^ 2 - 1)) ((2 * t) / (t ^ 2 - 1)) t :=
      hden.log hden_pos.ne'
    refine (hquot.sub hlog).congr_deriv ?_
    field_simp [hden_pos.ne']
    ring
  have hcont : ContinuousOn φ (Ioi 1) := fun t ht ↦
    (hd t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn φ (Ioi 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 1) hcont
      (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ioi] at ht
        rw [(hd t ht).deriv]
        have ht1 : 1 < t := mem_Ioi.mp ht
        have hden_pos : 0 < 8 * (t ^ 2 - 1) ^ 2 := by
          have : 0 < t ^ 2 - 1 := by nlinarith
          positivity
        have hnum_pos :
            0 ≤ 7 * t ^ 4 - 16 * t ^ 3 - 7 * t ^ 2 + 16 * t + 14 := by
          have hid : 7 * t ^ 4 - 16 * t ^ 3 - 7 * t ^ 2 + 16 * t + 14 =
              7 * (t ^ 2 - 8 / 7 * t - 6 / 5) ^ 2 +
                23 / 35 * (t - 56 / 23) ^ 2 + 14 / 575 := by ring
          linarith [sq_nonneg (t ^ 2 - 8 / 7 * t - 6 / 5), sq_nonneg (t - 56 / 23)]
        exact div_nonneg hnum_pos hden_pos.le
  have hs2_gt : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsu_ge : Real.sqrt 2 ≤ Real.sqrt (2 + u) := Real.sqrt_le_sqrt (by linarith)
  have hsu_gt : 1 < Real.sqrt (2 + u) := lt_of_lt_of_le hs2_gt hsu_ge
  have hge : φ (Real.sqrt 2) ≤ φ (Real.sqrt (2 + u)) := hmono hs2_gt hsu_gt hsu_ge
  have hφ0 : φ (Real.sqrt 2) = 0 := by
    dsimp [φ]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsq : Real.sqrt (2 + u) ^ 2 = 2 + u := Real.sq_sqrt (by linarith)
  rw [hφ0] at hge
  dsimp [φ] at hge
  rw [hsq] at hge
  have h1u : 0 < 1 + u := by linarith
  have hsub1 : 2 + u - 1 = 1 + u := by ring
  have hsub2 : 2 + u - 2 = u := by ring
  rw [hsub1, hsub2] at hge
  have hle : Real.log (1 + u) ≤ (7 / 8) * (u * Real.sqrt (2 + u)) / (1 + u) := sub_nonneg.mp hge
  have hmul := (le_div_iff₀ h1u).mp hle
  linarith

/-- Rewriting `fblArg u m D` in terms of `Real.log (1 + u)` and `Real.sqrt (u * (2 + u))`. -/
private theorem fblArg_eq_sqrt_mul_log_div {u m D : ℝ} (hu : 0 < u) (hm : 0 < m) :
    fblArg u m D =
      Real.sqrt m * (1 + u) * (Real.log (1 + u) - (D / m) * Real.log 2) /
        Real.sqrt (u * (2 + u)) := by
  rw [fblArg_eq_logb D hm hu]
  have h1u : 0 < 1 + u := by linarith
  have hV : InformationTheory.channelDispersion u = (u * (2 + u)) / (1 + u) ^ 2 := by
    rw [InformationTheory.channelDispersion_def]
    field_simp [h1u.ne']
    ring
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hu2 : 0 < u * (2 + u) := by positivity
  rw [hV, Real.sqrt_div hm.le, Real.sqrt_div hu2.le, Real.sqrt_sq h1u.le, Real.logb]
  field_simp [hlog2, hu2.ne', h1u.ne']

/-- Energy-based upper bound `fblArg u m D ≤ (7 / 8) * Real.sqrt (m * u)` for all `u > 0`,
`m > 0`, `D ≥ 0`. -/
private theorem fblArg_le_seven_eighths_sqrt_energy {u m D : ℝ} (hu : 0 < u) (hm : 0 < m)
    (hD : 0 ≤ D) : fblArg u m D ≤ (7 / 8) * Real.sqrt (m * u) := by
  rw [fblArg_eq_sqrt_mul_log_div hu hm]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log (1 + u) - (D / m) * Real.log 2 ≤ Real.log (1 + u) := by
    have hnn : 0 ≤ (D / m) * Real.log 2 := by positivity
    linarith
  have hu2_pos : 0 < Real.sqrt (u * (2 + u)) := Real.sqrt_pos.mpr (by positivity)
  have h1 : Real.sqrt m * (1 + u) * (Real.log (1 + u) - (D / m) * Real.log 2) /
      Real.sqrt (u * (2 + u)) ≤
      Real.sqrt m * ((1 + u) * Real.log (1 + u)) / Real.sqrt (u * (2 + u)) := by
    refine div_le_div_of_nonneg_right ?_ hu2_pos.le
    calc Real.sqrt m * (1 + u) * (Real.log (1 + u) - (D / m) * Real.log 2)
        ≤ Real.sqrt m * (1 + u) * Real.log (1 + u) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = Real.sqrt m * ((1 + u) * Real.log (1 + u)) := by ring
  have h2 : Real.sqrt m * ((1 + u) * Real.log (1 + u)) / Real.sqrt (u * (2 + u)) ≤
      Real.sqrt m * ((7 / 8) * u * Real.sqrt (2 + u)) / Real.sqrt (u * (2 + u)) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_one_add_log_le_seven_eighths hu.le) (Real.sqrt_nonneg m))
      hu2_pos.le
  have heq : Real.sqrt m * ((7 / 8) * u * Real.sqrt (2 + u)) / Real.sqrt (u * (2 + u)) =
      (7 / 8) * Real.sqrt (m * u) := by
    rw [Real.sqrt_mul hu.le, Real.sqrt_mul hm.le]
    have hsu_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    have hs2u_ne : Real.sqrt (2 + u) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hsu2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
    calc Real.sqrt m * ((7 / 8) * u * Real.sqrt (2 + u)) / (Real.sqrt u * Real.sqrt (2 + u))
        = (7 / 8) * Real.sqrt m * (Real.sqrt u * Real.sqrt u) * Real.sqrt (2 + u) /
            (Real.sqrt u * Real.sqrt (2 + u)) := by rw [hsu2]; ring
      _ = (7 / 8) * (Real.sqrt m * Real.sqrt u) := by field_simp [hsu_ne, hs2u_ne]
  linarith [h1, h2]

/-- Small-SNR energy bound `fblArg u m D ≤ (1 + u) * Real.sqrt (m * u / 2)` for `u > 0`,
`m > 0`, `D ≥ 0`. -/
private theorem fblArg_le_one_add_mul_sqrt_energy_div_two {u m D : ℝ} (hu : 0 < u) (hm : 0 < m)
    (hD : 0 ≤ D) : fblArg u m D ≤ (1 + u) * Real.sqrt (m * u / 2) := by
  rw [fblArg_eq_sqrt_mul_log_div hu hm]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le1 : Real.log (1 + u) - (D / m) * Real.log 2 ≤ Real.log (1 + u) := by
    have hnn : 0 ≤ (D / m) * Real.log 2 := by positivity
    linarith
  have hlog_le2 : Real.log (1 + u) ≤ u := by
    have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)
    linarith
  have hnum_le : Real.sqrt m * (1 + u) * (Real.log (1 + u) - (D / m) * Real.log 2) ≤
      Real.sqrt m * (1 + u) * u :=
    mul_le_mul_of_nonneg_left (hlog_le1.trans hlog_le2) (by positivity)
  have hden_ge : Real.sqrt (2 * u) ≤ Real.sqrt (u * (2 + u)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hden_pos : 0 < Real.sqrt (2 * u) := Real.sqrt_pos.mpr (by positivity)
  have h1 : Real.sqrt m * (1 + u) * (Real.log (1 + u) - (D / m) * Real.log 2) /
      Real.sqrt (u * (2 + u)) ≤
      Real.sqrt m * (1 + u) * u / Real.sqrt (u * (2 + u)) :=
    div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
  have h2 : Real.sqrt m * (1 + u) * u / Real.sqrt (u * (2 + u)) ≤
      Real.sqrt m * (1 + u) * u / Real.sqrt (2 * u) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
  have heq : Real.sqrt m * (1 + u) * u / Real.sqrt (2 * u) =
      (1 + u) * Real.sqrt (m * u / 2) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hm.le, Real.sqrt_mul (by norm_num)]
    have hsu_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsu2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
    calc Real.sqrt m * (1 + u) * u / (Real.sqrt 2 * Real.sqrt u)
        = (1 + u) * Real.sqrt m * (Real.sqrt u * Real.sqrt u) / (Real.sqrt 2 * Real.sqrt u) := by
            rw [hsu2]; ring
      _ = (1 + u) * (Real.sqrt m * Real.sqrt u / Real.sqrt 2) := by
            field_simp [hsu_ne, hs2_ne]
  linarith [h1, h2]

/-- Numerical bounds `(100 / 251) * exp(-t^2 / 2) ≤ φ(t) ≤ (2 / 5) * exp(-t^2 / 2)`. -/
private theorem gaussianPDFReal_bounds (t : ℝ) :
    (100 / 251 : ℝ) * Real.exp (-t ^ 2 / 2) ≤ ProbabilityTheory.gaussianPDFReal 0 1 t ∧
      ProbabilityTheory.gaussianPDFReal 0 1 t ≤ (2 / 5 : ℝ) * Real.exp (-t ^ 2 / 2) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  simp only [sub_zero, NNReal.coe_one, mul_one]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 251 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d2]
  have hsqrt_gt : 5 / 2 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_d2]
  have hinv_gt : (100 / 251 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [inv_eq_one_div]
    exact (div_lt_div_iff₀ (by norm_num) hsqrt_pos).mpr (by linarith)
  have hinv_lt : (Real.sqrt (2 * Real.pi))⁻¹ < 2 / 5 := by
    rw [inv_eq_one_div]
    exact (div_lt_div_iff₀ hsqrt_pos (by norm_num)).mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-t ^ 2 / 2) := Real.exp_pos _
  exact ⟨mul_le_mul_of_nonneg_right hinv_gt.le hexp_pos.le,
    mul_le_mul_of_nonneg_right hinv_lt.le hexp_pos.le⟩

/-- Upper bound `gaussianQ (480 / 100) < 1 / 1000000` via Mitrinović's inequality. -/
private theorem gaussianQ_480_lt_1e6 :
    ProbabilityTheory.gaussianQ (480 / 100 : ℝ) < 1 / 1000000 := by
  have hmit := ProbabilityTheory.gaussianQ_le_mitrinovic (by norm_num : (0 : ℝ) ≤ 480 / 100)
  have hφ := (gaussianPDFReal_bounds (480 / 100)).2
  have he_gt : (2718281 / 1000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he11_gt : (2718281 / 1000000 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
    pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
  have h52_ge : (1 + 52 / 100 : ℝ) ≤ Real.exp (52 / 100) := by
    linarith [Real.add_one_le_exp (52 / 100 : ℝ)]
  have hexp_eq : Real.exp (-(480 / 100 : ℝ) ^ 2 / 2) =
      ((Real.exp 1) ^ 11 * Real.exp (52 / 100))⁻¹ := by
    rw [show -(480 / 100 : ℝ) ^ 2 / 2 = -(11 * (1 : ℝ) + 52 / 100) by norm_num,
      Real.exp_neg, Real.exp_add, show (11 : ℝ) * (1 : ℝ) = ((11 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
  have hprod_lt : (2718281 / 1000000 : ℝ) ^ 11 * (1 + 52 / 100 : ℝ) <
      (Real.exp 1) ^ 11 * Real.exp (52 / 100) := by
    calc (2718281 / 1000000 : ℝ) ^ 11 * (1 + 52 / 100 : ℝ)
        < (Real.exp 1) ^ 11 * (1 + 52 / 100 : ℝ) := mul_lt_mul_of_pos_right he11_gt (by norm_num)
      _ ≤ (Real.exp 1) ^ 11 * Real.exp (52 / 100) :=
          mul_le_mul_of_nonneg_left h52_ge (by positivity)
  have hexp_ub : Real.exp (-(480 / 100 : ℝ) ^ 2 / 2) <
      ((2718281 / 1000000 : ℝ) ^ 11 * (1 + 52 / 100 : ℝ))⁻¹ := by
    rw [hexp_eq]
    exact inv_strictAnti₀ (by positivity) hprod_lt
  have hpi : (253 / 100 : ℝ) ≤ 8 / Real.pi := by
    have hp : Real.pi < 316 / 100 := lt_trans Real.pi_lt_d2 (by norm_num)
    exact (le_div_iff₀ Real.pi_pos).mpr
      ((mul_le_mul_of_nonneg_left hp.le (by norm_num)).trans (by norm_num))
  have hsqrt_gt : (505 / 100 : ℝ) ≤ Real.sqrt ((480 / 100 : ℝ) ^ 2 + 8 / Real.pi) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hden_gt : (985 / 100 : ℝ) ≤
      480 / 100 + Real.sqrt ((480 / 100 : ℝ) ^ 2 + 8 / Real.pi) := by linarith
  have hnum_lt : 2 * ProbabilityTheory.gaussianPDFReal 0 1 (480 / 100) <
      (4 / 5 : ℝ) * ((2718281 / 1000000 : ℝ) ^ 11 * (1 + 52 / 100 : ℝ))⁻¹ := by
    linarith
  have hquot_lt : 2 * ProbabilityTheory.gaussianPDFReal 0 1 (480 / 100) /
      (480 / 100 + Real.sqrt ((480 / 100 : ℝ) ^ 2 + 8 / Real.pi)) <
      ((4 / 5 : ℝ) * ((2718281 / 1000000 : ℝ) ^ 11 * (1 + 52 / 100 : ℝ))⁻¹) /
        (985 / 100 : ℝ) := by
    calc 2 * ProbabilityTheory.gaussianPDFReal 0 1 (480 / 100) /
          (480 / 100 + Real.sqrt ((480 / 100 : ℝ) ^ 2 + 8 / Real.pi))
        ≤ 2 * ProbabilityTheory.gaussianPDFReal 0 1 (480 / 100) / (985 / 100 : ℝ) :=
          div_le_div_of_nonneg_left
            (mul_nonneg zero_le_two (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 (480 / 100)))
            (by norm_num) hden_gt
      _ < ((4 / 5 : ℝ) * ((2718281 / 1000000 : ℝ) ^ 11 * (1 + 52 / 100 : ℝ))⁻¹) /
            (985 / 100 : ℝ) :=
          div_lt_div_of_pos_right hnum_lt (by norm_num)
  have hrat : ((4 / 5 : ℝ) * ((2718281 / 1000000 : ℝ) ^ 11 * (1 + 52 / 100 : ℝ))⁻¹) /
      (985 / 100 : ℝ) < 1 / 1000000 := by norm_num
  linarith

/-- Lower bound `1 / 1000000 < gaussianQ (474 / 100)` via Birnbaum's inequality. -/
private theorem one_e6_lt_gaussianQ_474 :
    (1 / 1000000 : ℝ) < ProbabilityTheory.gaussianQ (474 / 100 : ℝ) := by
  have hbirn := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (474 / 100)
  have hφ := (gaussianPDFReal_bounds (474 / 100)).1
  have he_lt : Real.exp 1 < 2718282 / 1000000 := by linarith [Real.exp_one_lt_d9]
  have he11_lt : (Real.exp 1) ^ 11 < (2718282 / 1000000 : ℝ) ^ 11 :=
    pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
  have h2338_ge : (1 - 2338 / 10000 : ℝ) ≤ Real.exp (-2338 / 10000) := by
    linarith [Real.add_one_le_exp (-2338 / 10000 : ℝ)]
  have hexp_eq : Real.exp (-(474 / 100 : ℝ) ^ 2 / 2) =
      ((Real.exp 1) ^ 11)⁻¹ * Real.exp (-2338 / 10000) := by
    rw [show -(474 / 100 : ℝ) ^ 2 / 2 = -(11 * (1 : ℝ)) + (-2338 / 10000) by norm_num,
      Real.exp_add, Real.exp_neg,
      show (11 : ℝ) * (1 : ℝ) = ((11 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have hinv_gt : ((2718282 / 1000000 : ℝ) ^ 11)⁻¹ < ((Real.exp 1) ^ 11)⁻¹ :=
    inv_strictAnti₀ (by positivity) he11_lt
  have hexp_lb : ((2718282 / 1000000 : ℝ) ^ 11)⁻¹ * (1 - 2338 / 10000 : ℝ) <
      Real.exp (-(474 / 100 : ℝ) ^ 2 / 2) := by
    rw [hexp_eq]
    calc ((2718282 / 1000000 : ℝ) ^ 11)⁻¹ * (1 - 2338 / 10000 : ℝ)
        < ((Real.exp 1) ^ 11)⁻¹ * (1 - 2338 / 10000 : ℝ) :=
          mul_lt_mul_of_pos_right hinv_gt (by norm_num)
      _ ≤ ((Real.exp 1) ^ 11)⁻¹ * Real.exp (-2338 / 10000) :=
          mul_le_mul_of_nonneg_left h2338_ge (by positivity)
  have hsqrt_lt : Real.sqrt ((474 / 100 : ℝ) ^ 2 + 4) < 515 / 100 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden_lt : Real.sqrt ((474 / 100 : ℝ) ^ 2 + 4) + 474 / 100 < 989 / 100 := by linarith
  have hnum_gt :
      (200 / 251 : ℝ) * (((2718282 / 1000000 : ℝ) ^ 11)⁻¹ * (1 - 2338 / 10000 : ℝ)) <
        2 * ProbabilityTheory.gaussianPDFReal 0 1 (474 / 100) := by
    linarith
  have hquot_gt :
      ((200 / 251 : ℝ) * (((2718282 / 1000000 : ℝ) ^ 11)⁻¹ * (1 - 2338 / 10000 : ℝ))) /
          (989 / 100 : ℝ) <
        2 * ProbabilityTheory.gaussianPDFReal 0 1 (474 / 100) /
          (Real.sqrt ((474 / 100 : ℝ) ^ 2 + 4) + 474 / 100) := by
    calc ((200 / 251 : ℝ) * (((2718282 / 1000000 : ℝ) ^ 11)⁻¹ * (1 - 2338 / 10000 : ℝ))) /
          (989 / 100 : ℝ)
        < (2 * ProbabilityTheory.gaussianPDFReal 0 1 (474 / 100)) / (989 / 100 : ℝ) :=
          div_lt_div_of_pos_right hnum_gt (by norm_num)
      _ < 2 * ProbabilityTheory.gaussianPDFReal 0 1 (474 / 100) /
            (Real.sqrt ((474 / 100 : ℝ) ^ 2 + 4) + 474 / 100) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt
  have hrat : (1 / 1000000 : ℝ) <
      ((200 / 251 : ℝ) * (((2718282 / 1000000 : ℝ) ^ 11)⁻¹ * (1 - 2338 / 10000 : ℝ))) /
        (989 / 100 : ℝ) := by norm_num
  linarith

/-- Lower bound `480 / 100 ≤ fblArg (23 / 10 * 1) 16 1`. -/
private theorem fblArg_two_three_tenths_lb :
    (480 / 100 : ℝ) ≤ fblArg ((23 / 10 : ℝ) * 1) (16 : ℕ) 1 := by
  have hlog2_lt : Real.log 2 < 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
  have he_lt : Real.exp 1 < 2718282 / 1000000 := by linarith [Real.exp_one_lt_d9]
  set t : ℝ := (33 / 10 : ℝ) / Real.exp 1 - 1
  have ht_lb : (214 / 1000 : ℝ) ≤ t := by
    dsimp [t]
    have hdiv : (33 / 10 : ℝ) / (2718282 / 1000000 : ℝ) < (33 / 10 : ℝ) / Real.exp 1 :=
      div_lt_div_of_pos_left (by norm_num) (Real.exp_pos 1) he_lt
    linarith [show (214 / 1000 : ℝ) ≤ (33 / 10 : ℝ) / (2718282 / 1000000 : ℝ) - 1 by norm_num]
  have ht_ub : t ≤ 1 := by
    dsimp [t]
    have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hdiv : (33 / 10 : ℝ) / Real.exp 1 < (33 / 10 : ℝ) / 2 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) he_gt
    linarith
  have hlog33 : (1191 / 1000 : ℝ) ≤ Real.log (1 + (23 / 10 : ℝ) * 1) := by
    have hsplit : 1 + (23 / 10 : ℝ) * 1 = Real.exp 1 * (1 + t) := by
      dsimp [t]
      field_simp [(Real.exp_pos 1).ne']
      ring
    rw [hsplit, Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    have hsub := sub_half_sq_le_log_one_add (by linarith : 0 ≤ t)
    have hmono_q : (214 / 1000 : ℝ) - (214 / 1000 : ℝ) ^ 2 / 2 ≤ t - t ^ 2 / 2 := by
      have hid : (t - t ^ 2 / 2) - ((214 / 1000 : ℝ) - (214 / 1000 : ℝ) ^ 2 / 2) =
          (t - 214 / 1000) * (1 - (t + 214 / 1000) / 2) := by ring
      nlinarith
    linarith
  have hnum_lb : (1147 / 1000 : ℝ) ≤
      Real.log (1 + (23 / 10 : ℝ) * 1) - (1 / (16 : ℕ)) * Real.log 2 := by
    norm_num
    linarith
  have hden_lt : Real.sqrt ((23 / 10 : ℝ) * 1 * (2 + (23 / 10 : ℝ) * 1)) < 3145 / 1000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden_pos : 0 < Real.sqrt ((23 / 10 : ℝ) * 1 * (2 + (23 / 10 : ℝ) * 1)) :=
    Real.sqrt_pos.mpr (by norm_num)
  rw [fblArg_eq_sqrt_mul_log_div (by norm_num) (by norm_num)]
  have hsq16 : Real.sqrt (16 : ℕ) = 4 := by
    rw [Nat.cast_ofNat, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq16]
  rw [le_div_iff₀ hden_pos]
  nlinarith

/-- Lower bound `484 / 100 < fblArg (93 / 40 * 1) 16 1`. -/
private theorem fblArg_ninetythree_fortieths_lb :
    (484 / 100 : ℝ) < fblArg ((93 / 40 : ℝ) * 1) (16 : ℕ) 1 := by
  have hlog2_lt : Real.log 2 < 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
  have he_lt : Real.exp 1 < 2718282 / 1000000 := by linarith [Real.exp_one_lt_d9]
  set t : ℝ := (133 / 40 : ℝ) / Real.exp 1 - 1
  have ht_lb : (223 / 1000 : ℝ) ≤ t := by
    dsimp [t]
    have hdiv : (133 / 40 : ℝ) / (2718282 / 1000000 : ℝ) < (133 / 40 : ℝ) / Real.exp 1 :=
      div_lt_div_of_pos_left (by norm_num) (Real.exp_pos 1) he_lt
    linarith [show (223 / 1000 : ℝ) ≤ (133 / 40 : ℝ) / (2718282 / 1000000 : ℝ) - 1 by norm_num]
  have ht_ub : t ≤ 1 := by
    dsimp [t]
    have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hdiv : (133 / 40 : ℝ) / Real.exp 1 < (133 / 40 : ℝ) / 2 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) he_gt
    linarith
  have hlog133 : (11981 / 10000 : ℝ) ≤ Real.log (1 + (93 / 40 : ℝ) * 1) := by
    have hsplit : 1 + (93 / 40 : ℝ) * 1 = Real.exp 1 * (1 + t) := by
      dsimp [t]
      field_simp [(Real.exp_pos 1).ne']
      ring
    rw [hsplit, Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    have hsub := sub_half_sq_le_log_one_add (by linarith : 0 ≤ t)
    have hmono_q : (223 / 1000 : ℝ) - (223 / 1000 : ℝ) ^ 2 / 2 ≤ t - t ^ 2 / 2 := by
      have hid : (t - t ^ 2 / 2) - ((223 / 1000 : ℝ) - (223 / 1000 : ℝ) ^ 2 / 2) =
          (t - 223 / 1000) * (1 - (t + 223 / 1000) / 2) := by ring
      nlinarith
    linarith
  have hnum_lb : (11547 / 10000 : ℝ) ≤
      Real.log (1 + (93 / 40 : ℝ) * 1) - (1 / (16 : ℕ)) * Real.log 2 := by
    norm_num
    linarith
  have hden_lt : Real.sqrt ((93 / 40 : ℝ) * 1 * (2 + (93 / 40 : ℝ) * 1)) < 126843 / 40000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden_pos : 0 < Real.sqrt ((93 / 40 : ℝ) * 1 * (2 + (93 / 40 : ℝ) * 1)) :=
    Real.sqrt_pos.mpr (by norm_num)
  rw [fblArg_eq_sqrt_mul_log_div (by norm_num) (by norm_num)]
  have hsq16 : Real.sqrt (16 : ℕ) = 4 := by
    rw [Nat.cast_ofNat, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq16]
  rw [lt_div_iff₀ hden_pos]
  nlinarith

/-- Helper: for any SNR $\gamma \ge 23 / 10$, `fblErr γ 16 1 < 1 / 1000000`. -/
private theorem fblErr_sixteen_one_lt_1e6 {γ : ℝ} (hγ : (23 / 10 : ℝ) ≤ γ) :
    fblErr γ (16 : ℕ) 1 < 1 / 1000000 := by
  have hle : fblErr γ (16 : ℕ) 1 ≤ fblErr ((23 / 10 : ℝ) * 1) (16 : ℕ) 1 := by
    rcases eq_or_lt_of_le (by linarith : (23 / 10 : ℝ) * 1 ≤ γ) with heq | hlt
    · rw [heq]
    · exact (strictAntiOn_fblErr_snr (by norm_num) (by norm_num)
        (by norm_num : (0 : ℝ) < (23 / 10) * 1) (by linarith : 0 < γ) hlt).le
  rw [fblErr_eq_gaussianQ, fblErr_eq_gaussianQ] at hle
  have hQ :
      ProbabilityTheory.gaussianQ (fblArg ((23 / 10 : ℝ) * 1) (16 : ℕ) 1) < 1 / 1000000 :=
    lt_of_le_of_lt (ProbabilityTheory.antitone_gaussianQ fblArg_two_three_tenths_lb)
      gaussianQ_480_lt_1e6
  rw [fblErr_eq_gaussianQ]
  exact hle.trans_lt hQ

/-! ### Part 1: Joint Non-Vacuity Witnesses for All Five Feasibility Predicates -/

/-- Joint non-vacuity of `OmaFeasible` on non-degenerate parameters
$h_1 = 2 > h_2 = 1 > 0$, $D = 1$, $E_{\mathrm{tot}} = 100$, $\varepsilon_1^{\max} = 1/100 < 1/2$,
$M = 32$. -/
theorem exists_omaFeasible :
    ∃ m₁ m₂ p₁ p₂, OmaFeasible 2 1 1 100 (1 / 100) 32 m₁ m₂ p₁ p₂ := by
  refine ⟨16, 16, 2, 1, ?_⟩
  rw [omaFeasible_def]
  refine ⟨by omega, by omega, by omega, by norm_num, by norm_num, ?_, by norm_num⟩
  rw [omaRobotErr_def, omaRobotSnr_def]
  exact (fblErr_sixteen_one_lt_1e6 (by norm_num : (23 / 10 : ℝ) ≤ 2 * 2)).le.trans
    (by norm_num)

/-- Joint non-vacuity of `NomaFeasible` on non-degenerate parameters
$h_1 = 20 > h_2 = 1 > 0$, $D = 1$, $E_{\mathrm{tot}} = 1000$, $\varepsilon_1^{\max} = 1/100 < 1/2$,
$M = 16$. -/
theorem exists_nomaFeasible :
    ∃ p₁ p₂, NomaFeasible 20 1 1 1000 (1 / 100) 16 p₁ p₂ := by
  refine ⟨1, 50, ?_⟩
  rw [nomaFeasible_def]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  rw [nomaAvgRobotErr_def, nomaRobotPerfectSicErr_apply, nomaRobotFailedSicErr_apply,
    nomaSicDecodeActuatorErr_def]
  have h1 : fblErr ((1 : ℝ) * 20) (16 : ℕ) 1 < 1 / 1000000 :=
    fblErr_sixteen_one_lt_1e6 (by norm_num)
  have h2 : fblErr (nomaSicDecodeActuatorSnr 1 50 20) (16 : ℕ) 1 < 1 / 1000000 := by
    rw [nomaSicDecodeActuatorSnr_apply]
    exact fblErr_sixteen_one_lt_1e6 (by norm_num)
  have hε0 : 0 < fblErr (nomaSicDecodeActuatorSnr 1 50 20) (16 : ℕ) 1 := fblErr_pos _ _ _
  have hε1 : fblErr (nomaSicDecodeActuatorSnr 1 50 20) (16 : ℕ) 1 < 1 := fblErr_lt_one _ _ _
  have hfail : fblErr ((1 : ℝ) * 20 / (50 * 20 + 1)) (16 : ℕ) 1 < 1 := fblErr_lt_one _ _ _
  have hm1 : fblErr ((1 : ℝ) * 20) (16 : ℕ) 1 *
      (1 - fblErr (nomaSicDecodeActuatorSnr 1 50 20) (16 : ℕ) 1) < 1 / 1000000 :=
    lt_of_le_of_lt
      (mul_le_of_le_one_right (fblErr_pos _ _ _).le (by linarith)) h1
  have hm2 : fblErr ((1 : ℝ) * 20 / (50 * 20 + 1)) (16 : ℕ) 1 *
      fblErr (nomaSicDecodeActuatorSnr 1 50 20) (16 : ℕ) 1 < 1 / 1000000 :=
    lt_of_le_of_lt
      (mul_le_of_le_one_left hε0.le hfail.le) h2
  linarith

/-- Joint non-vacuity of `RelayFeasible` on non-degenerate parameters
$h_1 = 4 > h_2 = 1 > 0$, $h_3 = 2 > 0$, $D = 1/2$, $E_{\mathrm{tot}} = 100$,
$\varepsilon_1^{\max} = 1/100 < 1/2$, $M = 32$. -/
theorem exists_relayFeasible :
    ∃ m₁ m₂ pₛ pᵣ, RelayFeasible 4 1 2 (1 / 2) 100 (1 / 100) 32 m₁ m₂ pₛ pᵣ := by
  refine ⟨16, 16, 1, 1, ?_⟩
  rw [relayFeasible_iff]
  refine ⟨by omega, by omega, by omega, by norm_num, by norm_num, ?_, by norm_num⟩
  rw [relayPhase1RobotErr_apply]
  have hf := fblErr_sixteen_one_lt_1e6 (by norm_num : (23 / 10 : ℝ) ≤ 1 * 4)
  simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hf.le.trans (by norm_num)

/-- Joint non-vacuity of `CNomaFeasible` on non-degenerate parameters
$h_1 = 20 > h_2 = 1 > 0$, $h_3 = 3 > 0$, $D = 1$, $E_{\mathrm{tot}} = 1000$,
$\varepsilon_1^{\max} = 1/100 < 1/2$, $M = 32$. -/
theorem exists_cnomaFeasible :
    ∃ m₁ m₂ p₁ p₂ pᵣ, CNomaFeasible 20 1 3 1 1000 (1 / 100) 32 m₁ m₂ p₁ p₂ pᵣ := by
  refine ⟨16, 16, 1, 50, 1, ?_⟩
  have hnr : nomaAvgRobotErr 1 50 20 (16 : ℕ) 1 ≤ 1 / 100 := by
    rw [nomaAvgRobotErr_def, nomaRobotPerfectSicErr_apply, nomaRobotFailedSicErr_apply,
      nomaSicDecodeActuatorErr_def]
    have h1 : fblErr ((1 : ℝ) * 20) (16 : ℕ) 1 < 1 / 1000000 :=
      fblErr_sixteen_one_lt_1e6 (by norm_num)
    have h2 : fblErr (nomaSicDecodeActuatorSnr 1 50 20) (16 : ℕ) 1 < 1 / 1000000 := by
      rw [nomaSicDecodeActuatorSnr_apply]
      exact fblErr_sixteen_one_lt_1e6 (by norm_num)
    have hε0 : 0 < fblErr (nomaSicDecodeActuatorSnr 1 50 20) (16 : ℕ) 1 := fblErr_pos _ _ _
    have hε1 : fblErr (nomaSicDecodeActuatorSnr 1 50 20) (16 : ℕ) 1 < 1 := fblErr_lt_one _ _ _
    have hfail : fblErr ((1 : ℝ) * 20 / (50 * 20 + 1)) (16 : ℕ) 1 < 1 := fblErr_lt_one _ _ _
    have hm1 : fblErr ((1 : ℝ) * 20) (16 : ℕ) 1 *
        (1 - fblErr (nomaSicDecodeActuatorSnr 1 50 20) (16 : ℕ) 1) < 1 / 1000000 :=
      lt_of_le_of_lt
        (mul_le_of_le_one_right (fblErr_pos _ _ _).le (by linarith)) h1
    have hm2 : fblErr ((1 : ℝ) * 20 / (50 * 20 + 1)) (16 : ℕ) 1 *
        fblErr (nomaSicDecodeActuatorSnr 1 50 20) (16 : ℕ) 1 < 1 / 1000000 :=
      lt_of_le_of_lt
        (mul_le_of_le_one_left hε0.le hfail.le) h2
    linarith
  rw [cnomaFeasible_def, cnomaAvgRobotErr_def]
  exact ⟨by omega, by omega, by omega, by norm_num, by norm_num, by norm_num, hnr, by norm_num⟩

/-- Joint non-vacuity of `MultiOmaFeasible` on $K = 3$ devices with strictly
decreasing channel gains $h = (3, 2, 1)$, $D = 1$, $E_{\mathrm{tot}} = 100$,
$\varepsilon^{\max} = (1/100, 1/100, 1/100)$, and $M = 48$. -/
theorem exists_multiOmaFeasible :
    ∃ m p,
      MultiOmaFeasible (![3, 2, 1] : Fin 3 → ℝ) 1 100 (![1 / 100, 1 / 100, 1 / 100]) 48 m p := by
  refine ⟨![16, 16, 16], ![1, 2, 1], ?_⟩
  rw [multiOmaFeasible_def]
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, ?_, fun k ↦ by fin_cases k <;> norm_num, ?_, ?_⟩
  · simp [Fin.sum_univ_three]
  · intro k hk
    fin_cases k
    · simp only [multiOmaErr_def]
      exact (fblErr_sixteen_one_lt_1e6 (by norm_num : (23 / 10 : ℝ) ≤ 1 * 3)).le.trans
        (by norm_num)
    · simp only [multiOmaErr_def]
      exact (fblErr_sixteen_one_lt_1e6 (by norm_num : (23 / 10 : ℝ) ≤ 2 * 2)).le.trans
        (by norm_num)
    · exfalso; simp at hk
  · simp [Fin.sum_univ_three]
    norm_num

/-! ### Part 2: Formal Counterexamples for Errata 1–5 -/

/-- **Erratum 1 Counterexample (`arXiv:1911.13050v1`, Section III.A, Eqs. (10)–(11),
lines 213–215)**: the paper omits the $1/h_1$ factor in the printed first and second derivatives of
$g(m_1) = \frac{m_1}{h_1}(2^{D/m_1} - 1)$. At $h_1 = 2, D = 1, m_1 = 1$, neither derivative equals
the printed expression without $1/h_1$. -/
theorem erratum1_missing_channel_gain_in_energyCost_derivs :
    deriv (energyCost 2 1) 1 ≠
      (2 : ℝ) ^ ((1 : ℝ) / 1) - 1 - Real.log 2 * (1 / 1) * (2 : ℝ) ^ ((1 : ℝ) / 1) ∧
      deriv (deriv (energyCost 2 1)) 1 ≠
        (Real.log 2) ^ 2 * ((1 : ℝ) ^ 2 / 1 ^ 3) * (2 : ℝ) ^ ((1 : ℝ) / 1) := by
  have hd1 := (hasDerivAt_energyCost 2 1 (one_ne_zero : (1 : ℝ) ≠ 0)).deriv
  have hd2 := (hasDerivAt_deriv_energyCost 2 1 (one_ne_zero : (1 : ℝ) ≠ 0)).deriv
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨?_, ?_⟩
  · rw [hd1]
    simp only [div_one, Real.rpow_one]
    linarith
  · rw [hd2]
    simp only [div_one, one_pow, mul_one, Real.rpow_one]
    have hsq_pos : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog2_pos
    linarith

/-- **Erratum 2 Counterexample (`arXiv:1911.13050v1`, Section III.D Remark, Eq. (56),
lines 726–730)**: setting $p_2 = (2^{D/m_1} - 1)/h_2$,
$p_1 = (2^{2D/m_1} - 1)/h_1 - (2^{D/m_1} - 1)/h_2$, and $p_s = p_1 + p_2 = (2^{2D/m_1} - 1)/h_1$
makes the relay Phase-1 robot error equal to $1/2 > \varepsilon_1^{\max}$ for every
$\varepsilon_1^{\max} < 1/2$, and forces $p_1 \le 0$ whenever $h_1 / h_2 \ge 2^{D/m_1} + 1$
(e.g. $h_1 = 4, h_2 = 1, D = 1, m_1 = 1$). -/
theorem erratum2_relay_remark_eq56_infeasible :
    let h₁ : ℝ := 4
    let h₂ : ℝ := 1
    let D : ℝ := 1
    let m₁ : ℝ := 1
    let p₂ : ℝ := ((2 : ℝ) ^ (D / m₁) - 1) / h₂
    let p₁ : ℝ := ((2 : ℝ) ^ (2 * D / m₁) - 1) / h₁ - p₂
    let pₛ : ℝ := p₁ + p₂
    relayPhase1RobotErr pₛ h₁ m₁ D = 1 / 2 ∧ p₁ ≤ 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [relayPhase1RobotErr_apply, fblErr_eq_gaussianQ,
      fblArg_eq_logb (2 * (1 : ℝ)) (by norm_num) (by norm_num)]
    have hsnr :
        1 + (((2 : ℝ) ^ (2 * (1 : ℝ) / 1) - 1) / 4 - ((2 : ℝ) ^ ((1 : ℝ) / 1) - 1) / 1 +
          ((2 : ℝ) ^ ((1 : ℝ) / 1) - 1) / 1) * 4 = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hsnr, Real.logb_rpow zero_lt_two one_lt_two.ne']
    have hzero : (2 : ℝ) - 2 * 1 / 1 = 0 := by norm_num
    rw [hzero]
    simp [ProbabilityTheory.gaussianQ_zero]
  · norm_num

/-- **Erratum 3 Counterexample (`arXiv:1911.13050v1`, Section IV.B, Problem (57), constraint (57d),
line 751)**: for $K = 2$, strictly decreasing gains $h = (101/100, 1)$, $D = 1$,
$E_{\mathrm{tot}} = 74$, $\varepsilon^{\max} = (10^{-6}, 10^{-6})$, and $M = 8000$, the allocation
$m = (16, 16)$ with $p = (23/10, 93/40)$ is feasible with $m_1 + m_2 = 32 < 8000 = M$ and
achieves strictly lower device-$2$ decoding error than every feasible allocation $(m', p')$
saturating $m'_1 + m'_2 = M$. -/
theorem erratum3_multiOma_blocklength_sum_strict_inequality :
    let h : Fin 2 → ℝ := ![101 / 100, 1]
    let D : ℝ := 1
    let E_tot : ℝ := 74
    let εMax : Fin 2 → ℝ := ![1 / 1000000, 1 / 1000000]
    let M : ℕ := 8000
    let m : Fin 2 → ℕ := ![16, 16]
    let p : Fin 2 → ℝ := ![23 / 10, 93 / 40]
    0 < h 1 ∧ h 1 < h 0 ∧
      MultiOmaFeasible h D E_tot εMax M m p ∧
      (∑ k, m k) < M ∧
      ∀ m' p', MultiOmaFeasible h D E_tot εMax M m' p' → ∑ k, m' k = M →
        multiOmaErr h D m p ⟨1, by omega⟩ < multiOmaErr h D m' p' ⟨1, by omega⟩ := by
  dsimp only
  have hfeas0 : MultiOmaFeasible (![101 / 100, 1] : Fin 2 → ℝ) 1 74 (![1 / 1000000, 1 / 1000000])
      8000 (![16, 16]) (![23 / 10, 93 / 40]) := by
    rw [multiOmaFeasible_def]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num, ?_, fun k ↦ by fin_cases k <;> norm_num, ?_, ?_⟩
    · simp [Fin.sum_univ_two]
    · intro k hk
      fin_cases k
      · simp only [multiOmaErr_def]
        have hmono : fblErr ((23 / 10 : ℝ) * (101 / 100)) (16 : ℕ) 1 ≤
            fblErr ((23 / 10 : ℝ) * 1) (16 : ℕ) 1 :=
          (strictAntiOn_fblErr_snr (by norm_num) (by norm_num)
            (by norm_num : (0 : ℝ) < (23 / 10) * 1)
            (by norm_num : (0 : ℝ) < (23 / 10) * (101 / 100)) (by norm_num)).le
        refine hmono.trans ?_
        rw [fblErr_eq_gaussianQ]
        exact ((ProbabilityTheory.antitone_gaussianQ fblArg_two_three_tenths_lb).trans
          gaussianQ_480_lt_1e6.le)
      · exfalso; simp at hk
    · simp [Fin.sum_univ_two]
      norm_num
  refine ⟨by norm_num, by norm_num, hfeas0, by simp [Fin.sum_univ_two], ?_⟩
  intro m' p' hfeas' hsum'
  rw [multiOmaFeasible_def] at hfeas'
  obtain ⟨hm', _, hp', herr', henergy'⟩ := hfeas'
  have hm'0_pos : (0 : ℝ) < (m' 0 : ℝ) := Nat.cast_pos.mpr (by have := hm' 0; omega)
  have hm'1_pos : (0 : ℝ) < (m' 1 : ℝ) := Nat.cast_pos.mpr (by have := hm' 1; omega)
  have herr0 := herr' 0 (by omega)
  simp only [multiOmaErr_def, Matrix.cons_val_zero, fblErr_eq_gaussianQ] at herr0
  have hf0_gt : (474 / 100 : ℝ) < fblArg (p' 0 * (101 / 100)) (m' 0 : ℝ) 1 := by
    by_contra hle
    push Not at hle
    have hQ := ProbabilityTheory.antitone_gaussianQ hle
    linarith [one_e6_lt_gaussianQ_474]
  have henergy_split : (m' 0 : ℝ) * p' 0 + (m' 1 : ℝ) * p' 1 ≤ 74 := by
    simpa [Fin.sum_univ_two] using henergy'
  have hE0_nn : 0 ≤ (m' 0 : ℝ) * (p' 0 * (101 / 100)) :=
    mul_nonneg hm'0_pos.le (mul_nonneg (hp' 0).le (by norm_num))
  have hE1_nn : 0 ≤ (m' 1 : ℝ) * p' 1 := mul_nonneg hm'1_pos.le (hp' 1).le
  have hsum_nat : m' 0 + m' 1 = 8000 := by simpa [Fin.sum_univ_two] using hsum'
  simp only [multiOmaErr_def, fblErr_eq_gaussianQ]
  refine ProbabilityTheory.strictAnti_gaussianQ ?_
  change fblArg (p' 1 * 1) (m' 1 : ℝ) 1 < fblArg ((93 / 40 : ℝ) * 1) (16 : ℕ) 1
  have h1_ub : fblArg (p' 1 * 1) (m' 1 : ℝ) 1 ≤ 484 / 100 := by
    have hE0_gt : (2905 / 100 : ℝ) < (m' 0 : ℝ) * p' 0 := by
      have hb := fblArg_le_seven_eighths_sqrt_energy
        (mul_pos (hp' 0) (by norm_num : (0 : ℝ) < 101 / 100)) hm'0_pos zero_le_one
      have hsq_gt :
          (474 / 100 : ℝ) < (7 / 8 : ℝ) * Real.sqrt ((m' 0 : ℝ) * (p' 0 * (101 / 100))) :=
        lt_of_lt_of_le hf0_gt hb
      have hsqrt_gt :
          (474 / 100 : ℝ) * (8 / 7) < Real.sqrt ((m' 0 : ℝ) * (p' 0 * (101 / 100))) := by
        linarith
      have hsq :
          ((474 / 100 : ℝ) * (8 / 7)) ^ 2 < (m' 0 : ℝ) * (p' 0 * (101 / 100)) := by
        calc ((474 / 100 : ℝ) * (8 / 7)) ^ 2
            < (Real.sqrt ((m' 0 : ℝ) * (p' 0 * (101 / 100)))) ^ 2 :=
              pow_lt_pow_left₀ hsqrt_gt (by norm_num) (by norm_num)
          _ = (m' 0 : ℝ) * (p' 0 * (101 / 100)) := Real.sq_sqrt hE0_nn
      have hconst : (2905 / 100 : ℝ) * (101 / 100) < ((474 / 100 : ℝ) * (8 / 7)) ^ 2 := by
        norm_num
      nlinarith
    have hE1_lt : (m' 1 : ℝ) * p' 1 < 4495 / 100 := by linarith
    rcases le_or_gt 4000 (m' 1) with hm1_ge | hm1_lt
    · have hm1_cast : (4000 : ℝ) ≤ (m' 1 : ℝ) := by exact_mod_cast hm1_ge
      have hp1_lt : p' 1 * 1 < 12 / 1000 := by
        have hmul : (4000 : ℝ) * p' 1 ≤ (m' 1 : ℝ) * p' 1 :=
          mul_le_mul_of_nonneg_right hm1_cast (hp' 1).le
        linarith
      have hsmall := fblArg_le_one_add_mul_sqrt_energy_div_two
        (mul_pos (hp' 1) zero_lt_one) hm'1_pos zero_le_one
      have hsqrt_lt : Real.sqrt ((m' 1 : ℝ) * (p' 1 * 1) / 2) ≤ 475 / 100 := by
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        nlinarith [show (m' 1 : ℝ) * (p' 1 * 1) = (m' 1 : ℝ) * p' 1 by ring]
      have hprod : (1 + p' 1 * 1) * Real.sqrt ((m' 1 : ℝ) * (p' 1 * 1) / 2) ≤ 484 / 100 :=
        calc (1 + p' 1 * 1) * Real.sqrt ((m' 1 : ℝ) * (p' 1 * 1) / 2)
            ≤ (1 + 12 / 1000 : ℝ) * (475 / 100 : ℝ) :=
              mul_le_mul (by linarith) hsqrt_lt (Real.sqrt_nonneg _) (by norm_num)
          _ ≤ 484 / 100 := by norm_num
      exact hsmall.trans hprod
    · have hm0_ge : 4000 ≤ m' 0 := by omega
      have hm0_cast : (4000 : ℝ) ≤ (m' 0 : ℝ) := by exact_mod_cast hm0_ge
      by_contra hgt1
      push Not at hgt1
      have hE1_gt : (30596 / 1000 : ℝ) < (m' 1 : ℝ) * p' 1 := by
        have hb := fblArg_le_seven_eighths_sqrt_energy (mul_pos (hp' 1) zero_lt_one) hm'1_pos
          zero_le_one
        have hsq_gt : (484 / 100 : ℝ) < (7 / 8 : ℝ) * Real.sqrt ((m' 1 : ℝ) * p' 1) := by
          simpa [mul_assoc] using lt_of_lt_of_le hgt1 hb
        have hsqrt_gt : (484 / 100 : ℝ) * (8 / 7) < Real.sqrt ((m' 1 : ℝ) * p' 1) := by linarith
        have hsq : ((484 / 100 : ℝ) * (8 / 7)) ^ 2 < (m' 1 : ℝ) * p' 1 := by
          calc ((484 / 100 : ℝ) * (8 / 7)) ^ 2
              < (Real.sqrt ((m' 1 : ℝ) * p' 1)) ^ 2 :=
                pow_lt_pow_left₀ hsqrt_gt (by norm_num) (by norm_num)
            _ = (m' 1 : ℝ) * p' 1 := Real.sq_sqrt hE1_nn
        linarith [show (30596 / 1000 : ℝ) < ((484 / 100 : ℝ) * (8 / 7)) ^ 2 by norm_num]
      have hE0_lt : (m' 0 : ℝ) * p' 0 < 43404 / 1000 := by linarith
      have hp0_lt : p' 0 * (101 / 100) < 11 / 1000 := by
        have hmul : (4000 : ℝ) * p' 0 ≤ (m' 0 : ℝ) * p' 0 :=
          mul_le_mul_of_nonneg_right hm0_cast (hp' 0).le
        linarith
      have hsmall0 := fblArg_le_one_add_mul_sqrt_energy_div_two
        (mul_pos (hp' 0) (by norm_num : (0 : ℝ) < 101 / 100)) hm'0_pos zero_le_one
      have hsqrt0_lt : Real.sqrt ((m' 0 : ℝ) * (p' 0 * (101 / 100)) / 2) ≤ 4682 / 1000 := by
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        nlinarith
      have hprod0 :
          (1 + p' 0 * (101 / 100)) * Real.sqrt ((m' 0 : ℝ) * (p' 0 * (101 / 100)) / 2) ≤
            474 / 100 :=
        calc (1 + p' 0 * (101 / 100)) * Real.sqrt ((m' 0 : ℝ) * (p' 0 * (101 / 100)) / 2)
            ≤ (1 + 11 / 1000 : ℝ) * (4682 / 1000 : ℝ) :=
              mul_le_mul (by linarith) hsqrt0_lt (Real.sqrt_nonneg _) (by norm_num)
          _ ≤ 474 / 100 := by norm_num
      linarith
  exact lt_of_le_of_lt h1_ub fblArg_ninetythree_fortieths_lb

/-- Fourth-order Taylor upper bound `exp t ≤ 1 + t + t^2 / 2 + t^3 / 6 + t^4 / 16`
for `0 ≤ t ≤ 1`. -/
private theorem exp_le_quartic_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 16 := by
  let f : ℝ → ℝ := fun s ↦ (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 16) * Real.exp (-s)
  have hd : ∀ s : ℝ, HasDerivAt f ((s ^ 3 * (4 - 3 * s) / 48) * Real.exp (-s)) s := by
    intro s
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 16)
        (0 + 1 + 2 * s ^ (2 - 1) / 2 + 3 * s ^ (3 - 1) / 6 + 4 * s ^ (4 - 1) / 16) s :=
      ((((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).add
        ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 4 s).div_const 16)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s :=
      ((hasDerivAt_neg s).exp).congr_deriv (by ring)
    refine (hpoly.mul hexp).congr_deriv ?_
    ring
  have hcont : Continuous f := Differentiable.continuous fun s ↦ (hd s).differentiableAt
  have hmono : MonotoneOn f (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont.continuousOn
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [interior_Icc, mem_Ioo] at hs
        rw [(hd s).deriv]
        have hs1 : 0 ≤ s := hs.1.le
        have h4s : 0 ≤ 4 - 3 * s := by linarith [hs.2]
        exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg hs1 3) h4s) (by norm_num))
          (Real.exp_pos (-s)).le
  have hge := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  dsimp [f] at hge
  simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    neg_zero, Real.exp_zero, mul_one] at hge
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hid : (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 16) * Real.exp (-t) * Real.exp t =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 16 := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  nlinarith

/-- Second-order Taylor lower bound `1 + t + t^2 / 2 ≤ exp t` for `0 ≤ t`. -/
private theorem one_add_add_sq_div_two_le_exp {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 ≤ Real.exp t := by
  let f : ℝ → ℝ := fun s ↦ Real.exp s - (1 + s + s ^ 2 / 2)
  have hd : ∀ s : ℝ, HasDerivAt f (Real.exp s - (1 + s)) s := fun s ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2 / 2) (0 + 1 + 2 * s ^ (2 - 1) / 2) s :=
      ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).add ((hasDerivAt_pow 2 s).div_const 2)
    exact ((Real.hasDerivAt_exp s).sub hp).congr_deriv (by ring)
  have hcont : Continuous f := Differentiable.continuous fun s ↦ (hd s).differentiableAt
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s _ ↦ by
        rw [(hd s).deriv]
        linarith [Real.add_one_le_exp s]
  have hge := hmono le_rfl ht ht
  dsimp [f] at hge
  simp at hge
  linarith

/-- **Erratum 4 Counterexample (`arXiv:1911.13050v1`, Section IV.C, Theorem 3, line 771;
Appendix D, lines 1091–1094)**: for $D = 1, h = 1, A = 12$, both $m = 25$ and $m = 36$ lie strictly
inside the convexity interval $(0, s_+^2)$, yet $g(25) < g(36)$, refuting the claim that
$g(m_k)$ is monotonically decreasing on all of $(0, s_+^2)$. -/
theorem erratum4_theorem3_energy_not_monotone_on_convex_interval :
    let h : ℝ := 1
    let D : ℝ := 1
    let A : ℝ := 12
    (0 : ℝ) < 25 ∧ (25 : ℝ) < 36 ∧ (36 : ℝ) < (multiOmaConvexThreshold A D) ^ 2 ∧
      ((25 : ℝ) / h) * ((2 : ℝ) ^ (D / 25 + A / Real.sqrt 25) - 1) <
        ((36 : ℝ) / h) * ((2 : ℝ) ^ (D / 36 + A / Real.sqrt 36) - 1) := by
  dsimp only
  have hlog2_gt : (693147 / 1000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
  have hs_gt : (6 : ℝ) < multiOmaConvexThreshold 12 1 := by
    rw [multiOmaConvexThreshold_def]
    have hrad_pos : 0 < (9 / 16 : ℝ) * (Real.log 2) ^ 2 * 12 ^ 2 + 8 * 1 * Real.log 2 := by
      positivity
    have hsqrt_gt : (6 : ℝ) <
        Real.sqrt ((9 / 16 : ℝ) * (Real.log 2) ^ 2 * 12 ^ 2 + 8 * 1 * Real.log 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    linarith
  have hsq25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq36 : Real.sqrt 36 = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, by norm_num, by nlinarith, ?_⟩
  rw [hsq25, hsq36]
  have hpow25 : (2 : ℝ) ^ ((1 : ℝ) / 25 + 12 / 5) < 54272 / 10000 := by
    have hsplit : (2 : ℝ) ^ ((1 : ℝ) / 25 + 12 / 5) = 4 * (2 : ℝ) ^ ((11 : ℝ) / 25) := by
      have heq : (1 : ℝ) / 25 + 12 / 5 = (2 : ℝ) + 11 / 25 := by norm_num
      rw [heq, Real.rpow_add zero_lt_two]
      norm_num
    rw [hsplit, Real.rpow_def_of_pos zero_lt_two]
    set t : ℝ := Real.log 2 * (11 / 25 : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have ht_lt : t < 305 / 1000 := by dsimp [t]; linarith
    have hexp_le := exp_le_quartic_of_mem_Icc ht0 (by linarith)
    have hmono : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 16 <
        1 + (305 / 1000 : ℝ) + (305 / 1000) ^ 2 / 2 + (305 / 1000) ^ 3 / 6 +
          (305 / 1000) ^ 4 / 16 := by
      have ht2 : t ^ 2 < (305 / 1000 : ℝ) ^ 2 := by nlinarith
      have ht3 : t ^ 3 < (305 / 1000 : ℝ) ^ 3 := by nlinarith
      have ht4 : t ^ 4 < (305 / 1000 : ℝ) ^ 4 := by nlinarith
      linarith
    have hpoly : 4 * (1 + (305 / 1000 : ℝ) + (305 / 1000) ^ 2 / 2 + (305 / 1000) ^ 3 / 6 +
        (305 / 1000) ^ 4 / 16) < 54272 / 10000 := by norm_num
    linarith
  have hpow36 : (407775 / 100000 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 36 + 12 / 6) := by
    have hsplit : (2 : ℝ) ^ ((1 : ℝ) / 36 + 12 / 6) = 4 * (2 : ℝ) ^ ((1 : ℝ) / 36) := by
      have heq : (1 : ℝ) / 36 + 12 / 6 = (2 : ℝ) + 1 / 36 := by norm_num
      rw [heq, Real.rpow_add zero_lt_two]
      norm_num
    rw [hsplit, Real.rpow_def_of_pos zero_lt_two]
    set t : ℝ := Real.log 2 * (1 / 36 : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have ht_gt : (693147 / 36000000 : ℝ) < t := by dsimp [t]; linarith
    have h1 := one_add_add_sq_div_two_le_exp ht0
    have ht2 : (693147 / 36000000 : ℝ) ^ 2 < t ^ 2 := by nlinarith
    have hpoly : (407775 / 100000 : ℝ) <
        4 * (1 + (693147 / 36000000 : ℝ) + (693147 / 36000000 : ℝ) ^ 2 / 2) := by norm_num
    linarith
  linarith

/-- **Erratum 5 Counterexample (`arXiv:1911.13050v1`, Section IV.D, Eq. (68), line 824)**:
in the partial Lagrangian for Problem (67), the paper prints `- M - m_K` instead of
`- (M - m_K) = - M + m_K`. For every $\lambda > 0$ and $m_K \ge 1$, the printed expression
differs from the valid Lagrangian `multiOmaLagrangian` by $-2 \lambda m_K < 0$. -/
theorem erratum5_multiOma_lagrangian_sign_typo {K : ℕ} (g : Fin K → ℝ → ℝ) (M mK : ℝ)
    (m : Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam) (hmK : 1 ≤ mK) :
    (∑ k ∈ nonLastDevices K, g k (m k)) + lam * ((∑ k ∈ nonLastDevices K, m k) - M - mK) <
      multiOmaLagrangian g M mK m lam := by
  rw [multiOmaLagrangian_def]
  have hdiff : 0 < 2 * lam * mK := by positivity
  linarith

end Papers.arxiv_1911_13050

end
