module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kazimirow, "On some estimates for
   Erd\"os-R\`enyi random graph", arXiv:1904.01263, https://arxiv.org/abs/1904.01263. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1904_01263.AsymptoticsZone3
public import Papers.arxiv_1904_01263.Consequences
public import Papers.arxiv_1904_01263.Defs
public import Papers.arxiv_1904_01263.MomentBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field

/-!
# Section 6 (Part 2): Connectivity Bounds, Isolation Bounds, and Theorem 5

Formalizes the connectivity and isolated-vertex bounds in Section 6 (`main.tex:766-841`) and
Theorem 5 (`main.tex:834-841`) of Nikolay Kazimirow, *On some estimates for Erdős–Rényi random
graph* (`arXiv:1904.01263v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_01263.one_sub_compSubOneFactorialMoment_mul_div_le_connectedProb`
- `Papers.arxiv_1904_01263.one_sub_two_mul_le_connectedProb`
- `Papers.arxiv_1904_01263.connectedProb_log_threshold_lower`
- `Papers.arxiv_1904_01263.tendsto_connectedProb_exp_neg`
- `Papers.arxiv_1904_01263.isolatedProb_poisson_lower`
- `Papers.arxiv_1904_01263.one_sub_isolatedProb_pred_mul_le`
- `Papers.arxiv_1904_01263.not_one_sub_isolatedProb_self_mul_le`
- `Papers.arxiv_1904_01263.one_sub_inv_pred_le_isolatedProb`
- `Papers.arxiv_1904_01263.theorem_5_bounds`
- `Papers.arxiv_1904_01263.theorem_5_asymptotic_substitution`

## Source correspondence

`main.tex` (`arXiv:1904.01263v1`):
- Section 6 (*Several Consequences*, lines 766–841, including Eq. (21), Eq. (22),
  Eq. (27), and Theorem 5 at lines 834–841).

## Implementation notes

In Section 6 (`main.tex:828`), extracting the $x^n$ coefficient of $PI \gg (A - PI) x$ yields
$pi_n \ge (1 - pi_{n-1}) n q^{n-1}$ (`one_sub_isolatedProb_pred_mul_le`), not the printed
$pi_n \ge (1 - pi_n) n q^{n-1}$ (refuted at $n = 3, p = 9/10$ by
`not_one_sub_isolatedProb_self_mul_le`). Nevertheless, both Eq. (27)
($pi_n \ge 1 - \frac{1}{n q^{n-1}}$, `one_sub_inv_pred_le_isolatedProb`) and Theorem 5
(`theorem_5_bounds`, `theorem_5_asymptotic_substitution`) hold unconditionally.
See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1904_01263

open Asymptotics Filter MeasureTheory Polynomial ProbabilityTheory SimpleGraph
open scoped BigOperators Nat Topology

/-! ### 1. Connectivity and Poisson-Regime Consequences (`main.tex:767-820`) -/

/-- **Eq. (21) (`main.tex:768`)**: for $n \ge 2$,
$p_n \ge 1 - \mathsf{E}(\nu_n - 1) \frac{n}{n - 1}$. -/
theorem one_sub_compSubOneFactorialMoment_mul_div_le_connectedProb {n : ℕ} (hn : 2 ≤ n)
    (p : unitInterval) :
    1 - compSubOneFactorialMoment n 1 p * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ connectedProb n p := by
  have h1 := one_sub_compSubOneFactorialMoment_le_connectedProb (by omega : 1 ≤ n) p
  have hmom_nn : 0 ≤ compSubOneFactorialMoment n 1 p := by
    rw [compSubOneFactorialMoment_eq_compSubOneFactorialMomentPoly]
    exact compSubOneFactorialMomentPoly_nonneg (by omega) 1 (unitInterval.one_sub_nonneg p)
      (sub_le_self 1 p.2.1)
  have hrat : (1 : ℝ) ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast Nat.sub_le n 1
  have hmul : compSubOneFactorialMoment n 1 p ≤
      compSubOneFactorialMoment n 1 p * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) :=
    le_mul_of_one_le_right hmom_nn hrat
  linarith

/-- **Eq. (22) (`main.tex:772`, and Theorem 5 `main.tex:836`)**:
for all $n \ge 1$ and $p \in [0, 1]$, $1 - 2 n (1 - p)^{n - 1} \le p_n$. -/
theorem one_sub_two_mul_le_connectedProb {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    1 - 2 * (n : ℝ) * (1 - (p : ℝ)) ^ (n - 1) ≤ connectedProb n p := by
  have h1 := one_sub_compSubOneFactorialMoment_le_connectedProb hn p
  have h2 := (compSubOneFactorialMoment_one_bounds hn p).2
  have hnm : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hqpow : 0 ≤ (1 - (p : ℝ)) ^ (n - 1) := pow_nonneg (unitInterval.one_sub_nonneg p) _
  have h3 : 2 * ((n - 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ (n - 1) ≤
      2 * (n : ℝ) * (1 - (p : ℝ)) ^ (n - 1) := by
    have := mul_le_mul_of_nonneg_right hnm hqpow
    linarith
  linarith

/-- **Logarithmic threshold connectivity bound (`main.tex:775-779`)**:
if $c > 1$ and eventually $p_n = \frac{c \ln n}{n}$, then there exists
$R(n) = O\!\left(\frac{\ln^2 n}{n}\right)$ such that eventually
$p_n \ge 1 - \frac{2}{n^{c - 1}} (1 + R(n))$. -/
theorem connectedProb_log_threshold_lower (p : ℕ → unitInterval) {c : ℝ} (hc : 1 < c)
    (hp_eq : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c * Real.log (n : ℝ) / (n : ℝ)) :
    ∃ R : ℕ → ℝ,
      R =O[atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        1 - 2 / (n : ℝ) ^ (c - 1) * (1 + R n) ≤ connectedProb n (p n) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by simpa using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  have hlog2_div : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have h2 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (𝓝 0) := by simpa using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  let E : ℕ → ℝ := fun n ↦
    ((n - 1 : ℕ) : ℝ) * Real.log (1 - (p n : ℝ)) + c * Real.log (n : ℝ)
  let R : ℕ → ℝ := fun n ↦ Real.exp (E n) - 1
  have hclog_zero : Tendsto (fun n : ℕ ↦ c * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using hlog_div.const_mul c
  have hE_bound : ∀ᶠ n : ℕ in atTop,
      |E n| ≤ (2 * c ^ 2 + c) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by
    have hcp : ∀ᶠ n : ℕ in atTop, c * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2 :=
      hclog_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hp_eq, hcp, eventually_ge_atTop 3] with n hpn hhalf hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h3 : Real.exp 1 ≤ (n : ℝ) := by
        have hlt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h3
    have hp_le_half : (p n : ℝ) ≤ 1 / 2 := by
      rw [hpn, mul_div_assoc]; exact hhalf
    have hq_ge_half : 1 / 2 ≤ 1 - (p n : ℝ) := by linarith
    have hq_pos : 0 < 1 - (p n : ℝ) := by linarith
    have hlog_upper : Real.log (1 - (p n : ℝ)) ≤ -(p n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hq_pos]
    have hlog_lower : -(p n : ℝ) - 2 * (p n : ℝ) ^ 2 ≤ Real.log (1 - (p n : ℝ)) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hq_pos)
      rw [Real.log_inv] at hinv
      have hfrac : (1 - (p n : ℝ))⁻¹ - 1 = (p n : ℝ) + (p n : ℝ) ^ 2 / (1 - (p n : ℝ)) := by
        field_simp [hq_pos.ne']; ring
      have hsq : (p n : ℝ) ^ 2 / (1 - (p n : ℝ)) ≤ 2 * (p n : ℝ) ^ 2 := by
        rw [div_le_iff₀ hq_pos]; nlinarith [sq_nonneg (p n : ℝ)]
      linarith
    have hnm_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hnp_eq : (n : ℝ) * (p n : ℝ) = c * Real.log (n : ℝ) := by
      rw [hpn, mul_div_cancel₀ _ hn_pos.ne']
    have hE_hi : E n ≤ c * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [E]
      have h1 := mul_le_mul_of_nonneg_left hlog_upper (Nat.cast_nonneg (α := ℝ) (n - 1))
      rw [hnm_eq] at h1
      have h2 : ((n : ℝ) - 1) * -(p n : ℝ) = -((n : ℝ) * (p n : ℝ)) + (p n : ℝ) := by ring
      rw [h2, hnp_eq] at h1
      have hpn' : (p n : ℝ) = c * (Real.log (n : ℝ) / (n : ℝ)) := by rw [hpn, mul_div_assoc]
      rw [hnm_eq]
      linarith
    have hE_lo : -(2 * c ^ 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) ≤ E n := by
      dsimp only [E]
      have h1 := mul_le_mul_of_nonneg_left hlog_lower (Nat.cast_nonneg (α := ℝ) (n - 1))
      have hnm_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hneg_nn : 0 ≤ (p n : ℝ) + 2 * (p n : ℝ) ^ 2 := by
        have := (p n).2.1; positivity
      have h2 : (n : ℝ) * (-(p n : ℝ) - 2 * (p n : ℝ) ^ 2) ≤
          ((n - 1 : ℕ) : ℝ) * (-(p n : ℝ) - 2 * (p n : ℝ) ^ 2) := by
        nlinarith
      have h3 : (n : ℝ) * (p n : ℝ) ^ 2 = c ^ 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by
        rw [hpn, div_pow, mul_pow]; field_simp [hn_pos.ne']
      have h4 : (n : ℝ) * (-(p n : ℝ) - 2 * (p n : ℝ) ^ 2) =
          -(n : ℝ) * (p n : ℝ) - 2 * ((n : ℝ) * (p n : ℝ) ^ 2) := by ring
      rw [h4, neg_mul, hnp_eq, h3] at h2
      linarith
    have hlog_le_sq : Real.log (n : ℝ) / (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      nlinarith
    rw [abs_le]
    constructor
    · have : 0 ≤ c * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by positivity
      linarith
    · have : 0 ≤ 2 * c ^ 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by positivity
      have := mul_le_mul_of_nonneg_left hlog_le_sq (by linarith : (0 : ℝ) ≤ c)
      linarith
  refine ⟨R, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 * (2 * c ^ 2 + c), ?_⟩
    have hE_le1 : ∀ᶠ n : ℕ in atTop, |E n| ≤ 1 := by
      have hlim0 : Tendsto (fun n : ℕ ↦ (2 * c ^ 2 + c) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))
          atTop (𝓝 0) := by
        simpa using hlog2_div.const_mul (2 * c ^ 2 + c)
      have h0 := hlim0.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      filter_upwards [hE_bound, h0] with n hn h1
      exact hn.trans h1
    filter_upwards [hE_bound, hE_le1, eventually_ge_atTop 1] with n hEb hE1 hn1
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hdiv_nn : 0 ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) :=
      div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
    rw [abs_of_nonneg hdiv_nn]
    have hexp_bd : |Real.exp (E n) - 1| ≤ 2 * |E n| := by
      have h := Real.abs_exp_sub_one_le hE1
      linarith
    dsimp only [R]
    exact hexp_bd.trans (by linarith)
  · have hcp : ∀ᶠ n : ℕ in atTop, c * (Real.log (n : ℝ) / (n : ℝ)) < 1 :=
      hclog_zero.eventually (Iio_mem_nhds one_pos)
    filter_upwards [hp_eq, hcp, eventually_ge_atTop 1] with n hpn hlt1 hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_pos : 0 < 1 - (p n : ℝ) := by rw [hpn, mul_div_assoc]; linarith
    have hid : (n : ℝ) * (1 - (p n : ℝ)) ^ (n - 1) =
        1 / (n : ℝ) ^ (c - 1) * (1 + R n) := by
      have h1 : (1 - (p n : ℝ)) ^ (n - 1) =
          Real.exp (((n - 1 : ℕ) : ℝ) * Real.log (1 - (p n : ℝ))) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hq_pos _)]
      have h2 : (n : ℝ) ^ (c - 1) = Real.exp ((c - 1) * Real.log (n : ℝ)) := by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      have h3 : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
      dsimp only [R, E]
      rw [add_sub_cancel, h1, h2]
      conv_lhs => rw [h3]
      rw [← Real.exp_add, one_div, ← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    have hlow := one_sub_two_mul_le_connectedProb hn1 (p n)
    have hmul : 2 * (n : ℝ) * (1 - (p n : ℝ)) ^ (n - 1) =
        2 / (n : ℝ) ^ (c - 1) * (1 + R n) := by
      rw [mul_assoc, hid]; ring
    linarith

/-- **Section 6 Poisson-regime connectivity limit (`main.tex:781-784`)**:
if $n q_n^n \to \alpha > 0$, then $p_n \to e^{-\alpha}$. -/
theorem tendsto_connectedProb_exp_neg (p : ℕ → unitInterval) {α : ℝ} (hα : 0 < α)
    (hα_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ)) ^ n) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ connectedProb n (p n)) atTop (𝓝 (Real.exp (-α))) := by
  have h := tendsto_componentProb_poisson p hα hα_lim (le_refl 1)
  simpa [connectedProb_eq_componentProb_one] using h

/-- **Section 6 Poisson-regime isolated-vertex lower bound (`main.tex:819`)**:
if $n q_n^n \to \alpha > 0$, then there exists $r(n) \to 0$ such that eventually
$\alpha e^{-\alpha} + r(n) \le pi_n$. -/
theorem isolatedProb_poisson_lower (p : ℕ → unitInterval) {α : ℝ} (hα : 0 < α)
    (hα_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ)) ^ n) atTop (𝓝 α)) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, α * Real.exp (-α) + r n ≤ isolatedProb n (p n) := by
  let pShift : ℕ → unitInterval := fun m ↦ p (m + 1)
  have hq_one : Tendsto (fun n : ℕ ↦ 1 - (p n : ℝ)) atTop (𝓝 1) := by
    have hlog_lim : Tendsto (fun n : ℕ ↦ Real.log (1 - (p n : ℝ))) atTop (𝓝 0) := by
      have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        exact h1.comp tendsto_natCast_atTop_atTop
      have hlog_prod : Tendsto
          (fun n : ℕ ↦ Real.log ((n : ℝ) * (1 - (p n : ℝ)) ^ n) / (n : ℝ)) atTop (𝓝 0) := by
        have h1 := (Real.continuousAt_log hα.ne').tendsto.comp hα_lim
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [div_eq_mul_inv] using h1.mul hinv
      have hsub := hlog_prod.sub hlog_n
      rw [sub_self] at hsub
      refine hsub.congr' ?_
      filter_upwards [hα_lim.eventually (Ioi_mem_nhds (half_lt_self hα)), eventually_ge_atTop 1]
        with n hn h1
      have hq_pos : 0 < 1 - (p n : ℝ) := by
        rcases eq_or_lt_of_le (unitInterval.one_sub_nonneg (p n)) with h0 | hlt
        · rw [← h0, zero_pow (by omega : n ≠ 0), mul_zero] at hn; linarith
        · exact hlt
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.log_mul hn_pos.ne' (pow_pos hq_pos n).ne', Real.log_pow]
      field_simp [hn_pos.ne']
      ring
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_lim
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [hα_lim.eventually (Ioi_mem_nhds (half_lt_self hα)), eventually_ge_atTop 1]
      with n hn h1
    have hq_pos : 0 < 1 - (p n : ℝ) := by
      rcases eq_or_lt_of_le (unitInterval.one_sub_nonneg (p n)) with h0 | hlt
      · rw [← h0, zero_pow (by omega : n ≠ 0), mul_zero] at hn; linarith
      · exact hlt
    exact Real.exp_log hq_pos
  have hshift_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) * (1 - (pShift m : ℝ)) ^ m) atTop (𝓝 α) := by
    have h1 := hα_lim.comp (tendsto_add_atTop_nat 1)
    have h2 := hq_one.comp (tendsto_add_atTop_nat 1)
    have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h0 := tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        refine h0.congr fun m ↦ ?_
        simp [one_div]
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hinv
      rw [sub_zero] at hsub
      refine hsub.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      push_cast; field_simp [hm1]; ring
    have hcomb := (hratio.mul h1).div h2 one_ne_zero
    rw [one_mul, div_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [h2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with m hm
    dsimp only [Function.comp_apply] at hm
    have hq_pos : 0 < 1 - (p (m + 1) : ℝ) := by linarith
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    dsimp only [Pi.div_apply, Function.comp_apply, pShift]
    rw [pow_succ]
    field_simp [hm1, hq_pos.ne']
  have hconn := tendsto_connectedProb_exp_neg pShift hα hshift_lim
  let r : ℕ → ℝ := fun n ↦
    if n = 0 then 0
    else ((n - 1 : ℕ) : ℝ) * (1 - (p n : ℝ)) ^ (n - 1) * connectedProb (n - 1) (p n) -
      α * Real.exp (-α)
  refine ⟨r, ?_, ?_⟩
  · have hprod := hshift_lim.mul hconn
    have hsub := (hprod.sub_const (α * Real.exp (-α))).comp (tendsto_sub_atTop_nat 1)
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : n ≠ 0 := by omega
    have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    simp only [Function.comp_apply, r, hne, ↓reduceIte, pShift, hsub1]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : n ≠ 0 := by omega
    simp only [r, hne, ↓reduceIte]
    have hstep := mul_connectedProb_le_isolatedProb_succ (n - 1) (p n)
    rw [Nat.sub_add_cancel hn] at hstep
    linarith

/-! ### 2. Isolated-Vertex Lower Bounds and Eq. (27) (`main.tex:826-831`) -/

private lemma sgU_deriv_add_sgU_dom {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    sgDom (PowerSeries.derivative (sgA q - sgPI q) + (sgA q - sgPI q))
      (PowerSeries.rescale q⁻¹ (sgA q - sgPI q)) := by
  have hq_ne : q ≠ 0 := hq0.ne'
  have hU_eq : sgA q - sgPI q = sgA q * PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ) := by
    rw [sgPI_eq_sgA_mul_one_sub_exp_neg hq_ne]; ring
  have hderiv_A : PowerSeries.derivative (sgA q) = PowerSeries.rescale q⁻¹ (sgA q) := by
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, sgA_def, coeff_sgSeries,
      coeff_sgSeries]
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
    have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hqne1 : q ^ n.choose 2 ≠ 0 := pow_ne_zero _ hq_ne
    have hqne2 : q ^ n ≠ 0 := pow_ne_zero _ hq_ne
    rw [hfac, hch, pow_add, inv_pow]
    field_simp [hn1, hfne, hqne1, hqne2]
    push_cast; rfl
  have hderiv_exp_neg :
      PowerSeries.derivative (PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ)) =
        -PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ) := by
    ext n
    rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, PowerSeries.coeff_exp]
    have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [map_div₀, map_one, map_natCast]
    rw [pow_succ, hfac]
    have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast]
    field_simp [hn1, hfne]
  have hid : PowerSeries.derivative (sgA q - sgPI q) + (sgA q - sgPI q) =
      PowerSeries.rescale q⁻¹ (sgA q - sgPI q) *
        PowerSeries.rescale (q⁻¹ - 1) (PowerSeries.exp ℝ) := by
    have hexp_mul :
        PowerSeries.rescale (-q⁻¹) (PowerSeries.exp ℝ) *
            PowerSeries.rescale (q⁻¹ - 1) (PowerSeries.exp ℝ) =
          PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ) := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add]
      have hring : -q⁻¹ + (q⁻¹ - 1) = -1 := by ring
      rw [hring]
    have hresc_U : PowerSeries.rescale q⁻¹ (sgA q - sgPI q) =
        PowerSeries.rescale q⁻¹ (sgA q) * PowerSeries.rescale (-q⁻¹) (PowerSeries.exp ℝ) := by
      rw [hU_eq, map_mul]
      congr 1
      ext n
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
      rw [← mul_assoc, ← mul_pow]
      congr 2; ring
    conv_lhs => rw [hU_eq]
    rw [PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul, hderiv_A, hderiv_exp_neg,
      hresc_U, mul_assoc, hexp_mul]
    ring
  have hU_nonneg : sgDom (PowerSeries.rescale q⁻¹ (sgA q - sgPI q)) 0 := by
    rw [sgDom_iff]
    intro m
    rw [PowerSeries.coeff_rescale, map_zero, sgA_def, sgPI_def, ← sgSeries_sub, coeff_sgSeries]
    have hp_mem : 1 - q ∈ unitInterval := ⟨sub_nonneg.mpr hq1, by linarith⟩
    have hpi_le1 : isolatedProbPoly m q ≤ 1 := by
      have h1 := isolatedProb_eq_isolatedProbPoly m ⟨1 - q, hp_mem⟩
      have hqeq : (1 : ℝ) - ((⟨1 - q, hp_mem⟩ : unitInterval) : ℝ) = q := by simp
      rw [hqeq] at h1
      rw [← h1, isolatedProb_def]
      exact measureReal_le_one
    have hden : 0 < (m.factorial : ℝ) * q ^ m.choose 2 :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pow_pos hq0 _)
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hq0.le) m)
      (div_nonneg (sub_nonneg.mpr hpi_le1) hden.le)
  have hexp_ge1 : sgDom (PowerSeries.rescale (q⁻¹ - 1) (PowerSeries.exp ℝ)) 1 := by
    rw [sgDom_iff]
    intro m
    have hqinv : 0 ≤ q⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hq0).mpr hq1)
    rcases m with _ | m
    · simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    · simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_one,
        Nat.succ_ne_zero, ↓reduceIte, map_div₀, map_one, map_natCast]
      positivity
  rw [hid]
  simpa [mul_one] using sgDom.mul_left hU_nonneg hexp_ge1

/-- **Repaired coefficient inequality from $PI \gg (A - PI) x$ (`main.tex:828`)**:
for all $n \ge 1$ and $p \in [0, 1]$,
$(1 - pi_{n-1}) n (1 - p)^{n - 1} \le pi_n$. -/
theorem one_sub_isolatedProb_pred_mul_le {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    (1 - isolatedProb (n - 1) p) * (n : ℝ) * (1 - (p : ℝ)) ^ (n - 1) ≤ isolatedProb n p := by
  set q : ℝ := 1 - (p : ℝ)
  rcases eq_or_lt_of_le (unitInterval.one_sub_nonneg p) with hq0 | hq_pos
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [Nat.sub_self, isolatedProb_zero, isolatedProb_one]; norm_num
    · have hq_zero : q = 0 := hq0.symm
      rw [hq_zero, zero_pow (by omega : n - 1 ≠ 0), mul_zero, isolatedProb_def]
      exact measureReal_nonneg
  · have hq_ne : q ≠ 0 := hq_pos.ne'
    have hPI_id : sgPI q = (sgA q - sgPI q) * (PowerSeries.exp ℝ - 1) := by
      have hmul : PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ) * PowerSeries.exp ℝ = 1 := by
        simpa using PowerSeries.exp_mul_exp_eq_exp_add (A := ℝ) (-1 : ℝ) (1 : ℝ)
      calc
        sgPI q = sgA q * (1 - PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ)) :=
          sgPI_eq_sgA_mul_one_sub_exp_neg hq_ne
        _ = sgA q * ((1 - PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ)) *
              PowerSeries.exp ℝ) - sgPI q * (PowerSeries.exp ℝ - 1) := by
          rw [sgPI_eq_sgA_mul_one_sub_exp_neg hq_ne]; ring
        _ = (sgA q - sgPI q) * (PowerSeries.exp ℝ - 1) := by
          rw [sub_mul, one_mul, hmul]; ring
    have hdom_exp : sgDom (PowerSeries.exp ℝ - 1) PowerSeries.X := by
      rw [sgDom_iff]
      intro k
      rcases k with _ | _ | k
      · simp [PowerSeries.coeff_X]
      · simp [PowerSeries.coeff_one]
      · have hne1 : k + 1 + 1 ≠ 1 := by omega
        have hne0 : k + 1 + 1 ≠ 0 := by omega
        simp only [PowerSeries.coeff_X, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one,
          hne1, hne0, ↓reduceIte, sub_zero, map_div₀, map_one, map_natCast]
        positivity
    have hdom_sub : sgDom (sgA q - sgPI q) 0 := by
      rw [sgDom_iff]
      intro m
      rw [sgA_def, sgPI_def, ← sgSeries_sub, map_zero, coeff_sgSeries]
      have hle1 : isolatedProbPoly m q ≤ 1 := by
        rw [← isolatedProb_eq_isolatedProbPoly m p, isolatedProb_def]; exact measureReal_le_one
      have hden : 0 < (m.factorial : ℝ) * q ^ m.choose 2 :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pow_pos hq_pos _)
      exact div_nonneg (sub_nonneg.mpr hle1) hden.le
    have hdom : sgDom (sgPI q) ((sgA q - sgPI q) * PowerSeries.X) := by
      have h1 := sgDom.mul_left hdom_sub hdom_exp
      rwa [← hPI_id] at h1
    set m : ℕ := n - 1
    have hmn : m + 1 = n := Nat.sub_add_cancel hn
    have hcoeff := sgDom_iff.mp hdom (m + 1)
    rw [mul_comm (sgA q - sgPI q) PowerSeries.X, PowerSeries.coeff_succ_X_mul,
      sgA_def, sgPI_def, ← sgSeries_sub, coeff_sgSeries, coeff_sgSeries] at hcoeff
    have hch : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hden_m : 0 < (m.factorial : ℝ) * q ^ m.choose 2 :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pow_pos hq_pos _)
    have hden_n : 0 < ((m + 1).factorial : ℝ) * q ^ (m + 1).choose 2 :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))) (pow_pos hq_pos _)
    have hmul := (div_le_div_iff₀ hden_m hden_n).mp hcoeff
    have hsplit : ((m + 1).factorial : ℝ) * q ^ (m + 1).choose 2 =
        (((m + 1 : ℕ) : ℝ) * q ^ m) * ((m.factorial : ℝ) * q ^ m.choose 2) := by
      rw [hfac, hch, pow_add]; ring
    rw [hsplit, ← mul_assoc] at hmul
    have hstep := le_of_mul_le_mul_right hmul hden_m
    rw [← isolatedProb_eq_isolatedProbPoly m p, ← isolatedProb_eq_isolatedProbPoly (m + 1) p,
      hmn] at hstep
    simpa [mul_assoc] using hstep

/-- Counterexample showing that the literal prose inequality $pi_n \ge (1 - pi_n) n q^{n-1}$ at
`main.tex:828` (where $1 - pi_n$ was printed instead of $1 - pi_{n-1}$) fails at $n = 3$,
$p = 9/10$ ($q = 1/10$): $pi_3 = 7/250 = 0.028$, whereas $(1 - pi_3) \cdot 3 \cdot (1/10)^2 =
729/25000 = 0.02916$. -/
theorem not_one_sub_isolatedProb_self_mul_le :
    let p : unitInterval := ⟨9 / 10, by norm_num⟩
    ¬ ((1 - isolatedProb 3 p) * (3 : ℝ) * (1 - (p : ℝ)) ^ (3 - 1) ≤ isolatedProb 3 p) := by
  dsimp only
  set p : unitInterval := ⟨9 / 10, by norm_num⟩
  have hpi3 : isolatedProb 3 p = 7 / 250 := by
    rw [isolatedProb_eq_isolatedProbPoly, isolatedProbPoly_def]
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    have hq : (1 : ℝ) - (p : ℝ) = 1 / 10 := by norm_num [p]
    rw [hq, hIcc]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    norm_num [Nat.choose]
  rw [hpi3]
  have hq : (1 : ℝ) - (p : ℝ) = 1 / 10 := by norm_num [p]
  rw [hq]
  norm_num

/-- **Eq. (27) (`main.tex:830`)**:
for all $n \ge 1$ and $p \in [0, 1)$ ($1 - p > 0$),
$1 - \frac{1}{n (1 - p)^{n - 1}} \le pi_n$. -/
theorem one_sub_inv_pred_le_isolatedProb {n : ℕ} (hn : 1 ≤ n) (p : unitInterval)
    (hq : 0 < 1 - (p : ℝ)) :
    1 - 1 / ((n : ℝ) * (1 - (p : ℝ)) ^ (n - 1)) ≤ isolatedProb n p := by
  set q : ℝ := 1 - (p : ℝ)
  have hq1 : q ≤ 1 := sub_le_self 1 p.2.1
  have h1 : (1 - isolatedProb n p) * ((n + 1 : ℕ) : ℝ) * q ^ n ≤ isolatedProb (n + 1) p := by
    simpa using one_sub_isolatedProb_pred_mul_le (n := n + 1) (Nat.succ_pos n) p
  have hdom := sgDom_iff.mp (sgU_deriv_add_sgU_dom hq hq1) n
  rw [map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, sgA_def, sgPI_def,
    ← sgSeries_sub, coeff_sgSeries, coeff_sgSeries] at hdom
  have hch : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hden_succ : 0 < (n.factorial : ℝ) * q ^ (n + 1).choose 2 :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hq _)
  have hmul := mul_le_mul_of_nonneg_right hdom hden_succ.le
  have hL : (q⁻¹) ^ n * ((1 - isolatedProbPoly n q) / ((n.factorial : ℝ) * q ^ n.choose 2)) *
      ((n.factorial : ℝ) * q ^ (n + 1).choose 2) = 1 - isolatedProbPoly n q := by
    have hfne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hch, pow_add, inv_pow]
    field_simp [hfne, (pow_pos hq (n.choose 2)).ne', (pow_pos hq n).ne']
  have hR : (((1 - isolatedProbPoly (n + 1) q) /
      (((n + 1).factorial : ℝ) * q ^ (n + 1).choose 2)) * ((n : ℝ) + 1) +
      (1 - isolatedProbPoly n q) / ((n.factorial : ℝ) * q ^ n.choose 2)) *
      ((n.factorial : ℝ) * q ^ (n + 1).choose 2) =
      (1 - isolatedProbPoly (n + 1) q) + q ^ n * (1 - isolatedProbPoly n q) := by
    have hfne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, hfac, hch, pow_add]
    field_simp [hfne, hn1, (pow_pos hq (n.choose 2)).ne', (pow_pos hq n).ne']
  rw [hL, hR, ← isolatedProb_eq_isolatedProbPoly n p,
    ← isolatedProb_eq_isolatedProbPoly (n + 1) p] at hmul
  have hcomb : (1 + (n : ℝ) * q ^ n) * (1 - isolatedProb n p) ≤ 1 := by
    push_cast at h1
    linarith
  have hbinom : (n : ℝ) * (1 - q) * q ^ (n - 1) ≤ 1 := by
    have hpow1 : ((1 - q) + q) ^ n = 1 := by simp
    rw [add_pow] at hpow1
    have hmem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hterm := Finset.single_le_sum (f := fun k ↦ (1 - q) ^ k * q ^ (n - k) * (n.choose k : ℝ))
      (fun k _ ↦ mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hq1) _)
        (pow_nonneg hq.le _)) (Nat.cast_nonneg _)) hmem
    rw [hpow1, pow_one, Nat.choose_one_right] at hterm
    linarith
  have hnq_le : (n : ℝ) * q ^ (n - 1) ≤ 1 + (n : ℝ) * q ^ n := by
    have hqpow : q ^ n = q * q ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hdist : (n : ℝ) * (1 - q) * q ^ (n - 1) =
        (n : ℝ) * q ^ (n - 1) - (n : ℝ) * (q * q ^ (n - 1)) := by ring
    rw [← hqpow] at hdist
    linarith
  have hu_nn : 0 ≤ 1 - isolatedProb n p := by
    rw [sub_nonneg, isolatedProb_def]; exact measureReal_le_one
  have hfinal : (1 - isolatedProb n p) * ((n : ℝ) * q ^ (n - 1)) ≤ 1 := by
    calc
      (1 - isolatedProb n p) * ((n : ℝ) * q ^ (n - 1)) ≤
          (1 - isolatedProb n p) * (1 + (n : ℝ) * q ^ n) :=
        mul_le_mul_of_nonneg_left hnq_le hu_nn
      _ = (1 + (n : ℝ) * q ^ n) * (1 - isolatedProb n p) := mul_comm _ _
      _ ≤ 1 := hcomb
  have hden_pos : 0 < (n : ℝ) * q ^ (n - 1) := mul_pos (Nat.cast_pos.mpr hn) (pow_pos hq _)
  have hdiv : 1 - isolatedProb n p ≤ 1 / ((n : ℝ) * q ^ (n - 1)) :=
    (le_div_iff₀ hden_pos).mpr hfinal
  linarith

/-! ### 3. Theorem 5 (`main.tex:834-841`) -/

/-- **Theorem 5, Part 1 (`main.tex:834-839`)**:
for all $n \ge 1$ and $p \in [0, 1)$ ($q = 1 - p > 0$),
$$1 - 2 n q^{n-1} \le p_n \le \frac{1}{n q^n}, \qquad
  1 - \frac{1}{n q^n} \le pi_n \le n q^{n-1}, \qquad
  n q^n p_n \le pi_{n+1}.$$ -/
theorem theorem_5_bounds {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) (hq : 0 < 1 - (p : ℝ)) :
    (1 - 2 * (n : ℝ) * (1 - (p : ℝ)) ^ (n - 1) ≤ connectedProb n p ∧
      connectedProb n p ≤ 1 / ((n : ℝ) * (1 - (p : ℝ)) ^ n)) ∧
    (1 - 1 / ((n : ℝ) * (1 - (p : ℝ)) ^ n) ≤ isolatedProb n p ∧
      isolatedProb n p ≤ (n : ℝ) * (1 - (p : ℝ)) ^ (n - 1)) ∧
    (n : ℝ) * (1 - (p : ℝ)) ^ n * connectedProb n p ≤ isolatedProb (n + 1) p :=
  ⟨⟨one_sub_two_mul_le_connectedProb hn p, connectedProb_le_inv hn p hq⟩,
    ⟨one_sub_inv_le_isolatedProb hn p hq, isolatedProb_le n p⟩,
    mul_connectedProb_le_isolatedProb_succ n p⟩

private lemma one_sub_isolatedProb_le_two_div_sq {n : ℕ} (hn : 1 ≤ n) (p : unitInterval)
    (hq : 0 < 1 - (p : ℝ)) :
    1 - isolatedProb n p ≤ 2 / ((1 - (p : ℝ)) * ((n : ℝ) * (1 - (p : ℝ)) ^ n) ^ 2) := by
  set q : ℝ := 1 - (p : ℝ)
  have hq_ne : q ≠ 0 := hq.ne'
  have hA_eq : sgA q = (sgA q - sgPI q) * PowerSeries.exp ℝ := by
    have hmul : PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ) * PowerSeries.exp ℝ = 1 := by
      simpa using PowerSeries.exp_mul_exp_eq_exp_add (A := ℝ) (-1 : ℝ) (1 : ℝ)
    rw [sgPI_eq_sgA_mul_one_sub_exp_neg hq_ne]
    calc
      sgA q = sgA q * (PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ) *
          PowerSeries.exp ℝ) := by rw [hmul, mul_one]
      _ = (sgA q - sgA q * (1 - PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ))) *
          PowerSeries.exp ℝ := by ring
  have hexp_sg : PowerSeries.exp ℝ = sgSeries q (fun k ↦ q ^ k.choose 2) := by
    ext k
    rw [PowerSeries.coeff_exp, coeff_sgSeries]
    simp only [map_div₀, map_one, map_natCast]
    field_simp [(pow_pos hq (k.choose 2)).ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  rw [sgA_def, sgPI_def, ← sgSeries_sub, hexp_sg, sgSeries_mul hq_ne] at hA_eq
  have hcoeff := congrArg (sgCoeff q · (n + 2)) hA_eq
  rw [sgCoeff_sgSeries hq_ne, sgCoeff_sgSeries hq_ne, sgConv_def] at hcoeff
  have hmem : n ∈ Finset.range (n + 2 + 1) := Finset.mem_range.mpr (by omega)
  have hterm := Finset.single_le_sum
    (f := fun k ↦ ((n + 2).choose k : ℝ) * q ^ (k * (n + 2 - k)) *
      (1 - isolatedProbPoly k q) * q ^ (n + 2 - k).choose 2)
    (fun k _ ↦ by
      have hle1 : isolatedProbPoly k q ≤ 1 := by
        rw [← isolatedProb_eq_isolatedProbPoly k p, isolatedProb_def]; exact measureReal_le_one
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.le _))
        (sub_nonneg.mpr hle1)) (pow_nonneg hq.le _))
    hmem
  have hch_symm : (n + 2).choose n = (n + 2).choose 2 := by
    rw [← Nat.choose_symm (by omega : n ≤ n + 2)]
    congr 1; omega
  rw [← hcoeff, show n + 2 - n = 2 by omega, hch_symm,
    ← isolatedProb_eq_isolatedProbPoly n p] at hterm
  have hch2 : ((n + 2).choose 2 : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2 := by
    rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self (n + 2)).two_dvd (by norm_num)]
    push_cast; ring
  have hqexp : q ^ (n * 2) * q ^ (Nat.choose 2 2) = q * (q ^ n) ^ 2 := by
    rw [Nat.choose_self, pow_one, ← pow_mul, mul_comm n 2, pow_mul, mul_comm]
  have h1 : ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2 * (q * (q ^ n) ^ 2) *
      (1 - isolatedProb n p) ≤ 1 := by
    rw [hch2] at hterm
    have hrew : ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2 * q ^ (n * 2) *
        (1 - isolatedProb n p) * q ^ Nat.choose 2 2 =
        ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2 * (q * (q ^ n) ^ 2) *
          (1 - isolatedProb n p) := by
      rw [← hqexp]; ring
    linarith
  have hnsq : (n : ℝ) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    have h1n : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 2)
    have h2n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hu_nn : 0 ≤ 1 - isolatedProb n p := by
    rw [sub_nonneg, isolatedProb_def]; exact measureReal_le_one
  have h2 : (n : ℝ) ^ 2 / 2 * (q * (q ^ n) ^ 2) * (1 - isolatedProb n p) ≤ 1 := by
    have hmul : (n : ℝ) ^ 2 / 2 * (q * (q ^ n) ^ 2 * (1 - isolatedProb n p)) ≤
        ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2 * (q * (q ^ n) ^ 2 * (1 - isolatedProb n p)) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hnsq (by norm_num : (0 : ℝ) ≤ 2))
        (mul_nonneg (mul_nonneg hq.le (sq_nonneg (q ^ n))) hu_nn)
    linarith
  have hden : 0 < q * ((n : ℝ) * q ^ n) ^ 2 :=
    mul_pos hq (pow_pos (mul_pos (Nat.cast_pos.mpr hn) (pow_pos hq n)) 2)
  rw [le_div_iff₀ hden, mul_pow]
  linarith

private lemma connectedProb_le_one_sub_isolatedProb {n : ℕ} (hn : 2 ≤ n) (p : unitInterval) :
    connectedProb n p ≤ 1 - isolatedProb n p := by
  have hsub : {g : SimpleGraph (Fin n) | g.Connected} ⊆
      ({g : SimpleGraph (Fin n) | ∃ v : Fin n, g.neighborSet v = ∅})ᶜ := by
    intro g hg ⟨v, hv⟩
    have hconn : g.Connected := hg
    have hne : ∃ w : Fin n, w ≠ v := by
      rcases eq_or_ne v ⟨0, by omega⟩ with rfl | h0
      · exact ⟨⟨1, by omega⟩, by intro h; simp [Fin.ext_iff] at h⟩
      · exact ⟨⟨0, by omega⟩, h0.symm⟩
    obtain ⟨w, hw⟩ := hne
    obtain ⟨walk⟩ := hconn.preconnected v w
    cases walk with
    | nil => exact hw rfl
    | @cons _ u _ hadj _ =>
      have hu : u ∈ g.neighborSet v := hadj
      rw [hv] at hu
      exact hu
  have hmeas_iso :
      MeasurableSet {g : SimpleGraph (Fin n) | ∃ v : Fin n, g.neighborSet v = ∅} := by
    change @MeasurableSet (SimpleGraph (Fin n))
      (inferInstance : MeasurableSpace (SimpleGraph (Fin n))) _
    rw [SimpleGraph.measurableSpace_simpleGraph_eq_top (Fin n)]
    trivial
  rw [connectedProb_def, isolatedProb_def]
  have hcompl := probReal_compl_eq_one_sub (μ := erdosRenyiMeasure (Fin n) p) hmeas_iso
  rw [← hcompl]
  exact measureReal_mono hsub

/-- **Theorem 5, Part 2 (`main.tex:840`)**:
if $n q_n^n \ge C > 0$ eventually as $n \to \infty$, then there exists $\varepsilon(n) \to 0$
such that eventually every occurrence of $n q_n^n$ in Theorem 5 can be substituted by
$\mathsf{E}(\nu_n - 1)(1 + \varepsilon(n))$. -/
theorem theorem_5_asymptotic_substitution (p : ℕ → unitInterval) {C : ℝ} (hC : 0 < C)
    (hC_ev : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) * (1 - (p n : ℝ)) ^ n) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        let M := compSubOneFactorialMoment n 1 (p n) * (1 + ε n)
        (1 - 2 * (n : ℝ) * (1 - (p n : ℝ)) ^ (n - 1) ≤ connectedProb n (p n) ∧
          connectedProb n (p n) ≤ 1 / M) ∧
        (1 - 1 / M ≤ isolatedProb n (p n) ∧
          isolatedProb n (p n) ≤ (n : ℝ) * (1 - (p n : ℝ)) ^ (n - 1)) ∧
        M * connectedProb n (p n) ≤ isolatedProb (n + 1) (p n) := by
  classical
  let isSmall : ℕ → Prop := fun n ↦ (1 - (p n : ℝ)) ^ n ≤ 1 / Real.sqrt (n : ℝ)
  let ε : ℕ → ℝ := fun n ↦
    if isSmall n then
      (n : ℝ) * (1 - (p n : ℝ)) ^ n / compSubOneFactorialMoment n 1 (p n) - 1
    else 0
  have hq_pos : ∀ᶠ n : ℕ in atTop, 0 < 1 - (p n : ℝ) := by
    filter_upwards [hC_ev, eventually_ge_atTop 1] with n hCn hn
    rcases eq_or_lt_of_le (unitInterval.one_sub_nonneg (p n)) with h0 | hlt
    · rw [← h0, zero_pow (by omega : n ≠ 0), mul_zero] at hCn; linarith
    · exact hlt
  have hq_ge_half : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ 1 - (p n : ℝ) := by
    have hlog_pos : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n < C / (n : ℝ) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        have h0 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
        refine h0.congr fun n ↦ ?_
        simp [div_eq_mul_inv, inv_pow]
      filter_upwards [h1.eventually (Iio_mem_nhds hC), eventually_ge_atTop 1] with n hn h1n
      exact (lt_div_iff₀ (Nat.cast_pos.mpr h1n)).mpr (by linarith)
    filter_upwards [hC_ev, hlog_pos, eventually_ge_atTop 1] with n hCn hlt h1n
    by_contra h
    push Not at h
    have hpow : (1 - (p n : ℝ)) ^ n ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_left₀ (unitInterval.one_sub_nonneg (p n)) h.le n
    have hle : C / (n : ℝ) ≤ (1 - (p n : ℝ)) ^ n :=
      (div_le_iff₀ (Nat.cast_pos.mpr h1n)).mpr (by linarith)
    linarith
  refine ⟨ε, ?_, ?_⟩
  · let qAlt : ℕ → ℝ := fun m ↦ (C / (m : ℝ)) ^ (1 / (m : ℝ))
    have hqAlt_mem : ∀ {m : ℕ}, 1 ≤ m → C ≤ (m : ℝ) → 0 < qAlt m ∧ qAlt m ≤ 1 :=
      fun {m} hm hCm ↦ by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpos : 0 < C / (m : ℝ) := div_pos hC hm_pos
        have hle1 : C / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hCm
        exact ⟨Real.rpow_pos_of_pos hpos _, Real.rpow_le_one hpos.le hle1 (by positivity)⟩
    let pSmall : ℕ → unitInterval := fun m ↦
      if isSmall m then p m
      else if h : 1 ≤ m ∧ C ≤ (m : ℝ) then
        ⟨1 - qAlt m, ⟨sub_nonneg.mpr (hqAlt_mem h.1 h.2).2,
          by linarith [(hqAlt_mem h.1 h.2).1]⟩⟩
      else 0
    have hqAlt_pow : ∀ {m : ℕ}, 1 ≤ m → C ≤ (m : ℝ) → (qAlt m) ^ m = C / (m : ℝ) :=
      fun {m} hm hCm ↦ by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        dsimp only [qAlt]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hC hm_pos).le,
          one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    have hqSmall0 : Tendsto (fun m : ℕ ↦ (1 - (pSmall m : ℝ)) ^ m) atTop (𝓝 0) := by
      have hsqrt_inv : Tendsto (fun m : ℕ ↦ 1 / Real.sqrt (m : ℝ)) atTop (𝓝 0) := by
        have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b ↦ by
            obtain ⟨N, hN⟩ := tendsto_natCast_atTop_atTop.eventually
              (Ici_mem_atTop (max b 0 ^ 2)) |> eventually_atTop.mp
            refine ⟨N, fun m hm ↦ (le_max_left b 0).trans ?_⟩
            rw [← Real.sqrt_sq (le_max_right b 0)]
            exact Real.sqrt_le_sqrt (hN m hm)
        refine (tendsto_inv_atTop_zero.comp hsqrt).congr fun m ↦ ?_
        simp [one_div]
      have hC_div : Tendsto (fun m : ℕ ↦ C / (m : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
      have hmax : Tendsto (fun m : ℕ ↦ max (1 / Real.sqrt (m : ℝ)) (C / (m : ℝ))) atTop (𝓝 0) := by
        simpa using hsqrt_inv.max hC_div
      refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦
        pow_nonneg (unitInterval.one_sub_nonneg _) _) ?_ hmax
      filter_upwards [eventually_ge_atTop 1,
        tendsto_natCast_atTop_atTop.eventually (Ici_mem_atTop C)] with m hm1 hmC
      dsimp only [pSmall]
      split_ifs with hs hcond
      · exact hs.trans (le_max_left _ _)
      · change (1 - (1 - qAlt m)) ^ m ≤ max (1 / Real.sqrt (m : ℝ)) (C / (m : ℝ))
        rw [sub_sub_cancel, hqAlt_pow hm1 hmC]
        exact le_max_right _ _
      · exact False.elim (hcond ⟨hm1, hmC⟩)
    have hCSmall : ∀ᶠ m : ℕ in atTop, C ≤ (m : ℝ) * (1 - (pSmall m : ℝ)) ^ m := by
      filter_upwards [hC_ev, eventually_ge_atTop 1,
        tendsto_natCast_atTop_atTop.eventually (Ici_mem_atTop C)] with m hCm hm1 hmC
      dsimp only [pSmall]
      split_ifs with hs hcond
      · exact hCm
      · change C ≤ (m : ℝ) * (1 - (1 - qAlt m)) ^ m
        rw [sub_sub_cancel, hqAlt_pow hm1 hmC, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      · exact False.elim (hcond ⟨hm1, hmC⟩)
    have hrat :=
      ((tendsto_compSubOneFactorialMoment_div_zone3 pSmall hC hqSmall0 hCSmall 1).inv₀
        one_ne_zero).sub_const 1
    rw [inv_one, sub_self] at hrat
    rw [Metric.tendsto_atTop] at hrat ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := hrat δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    by_cases hs : isSmall n
    · have hEq : ε n = (compSubOneFactorialMoment n 1 (pSmall n) /
          ((n : ℝ) * (1 - (pSmall n : ℝ)) ^ n) ^ 1)⁻¹ - 1 := by
        simp [ε, pSmall, hs, pow_one, inv_div]
      rw [hEq]
      exact hN n hn
    · simp [ε, hs, hδ]
  · filter_upwards [hC_ev, hq_pos, hq_ge_half, eventually_ge_atTop 1600]
      with n hCn hqp hqhalf hn1600
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have htb := theorem_5_bounds hn1 (p n) hqp
    dsimp only
    by_cases hs : isSmall n
    · have hmom_pos : 0 < compSubOneFactorialMoment n 1 (p n) := by
        have hlo := (compSubOneFactorialMoment_one_bounds hn1 (p n)).1
        have hpos : 0 < ((n - 1 : ℕ) : ℝ) * (1 - (p n : ℝ)) ^ (n - 1) :=
          mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos hqp _)
        linarith
      have hM_eq : compSubOneFactorialMoment n 1 (p n) * (1 + ε n) =
          (n : ℝ) * (1 - (p n : ℝ)) ^ n := by
        simp only [ε, hs, ↓reduceIte]
        field_simp [hmom_pos.ne']
        ring
      rw [hM_eq]
      exact htb
    · simp only [ε, hs, ↓reduceIte, add_zero, mul_one]
      have hgt : 1 / Real.sqrt (n : ℝ) < (1 - (p n : ℝ)) ^ n := not_le.mp hs
      have hsqrt_ge40 : (40 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
        have : (1600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1600
        linarith
      have hnq_gt40 : (40 : ℝ) < (n : ℝ) * (1 - (p n : ℝ)) ^ n := by
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by linarith
        have h1 := mul_lt_mul_of_pos_left hgt (Nat.cast_pos.mpr hn1)
        have hrew : (n : ℝ) * (1 / Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) := by
          rw [mul_one_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt (Nat.cast_nonneg n)]
        linarith
      have hmom_bounds := compSubOneFactorialMoment_one_bounds hn1 (p n)
      have hmom_pos : 0 < compSubOneFactorialMoment n 1 (p n) := by
        have hpos : 0 < ((n - 1 : ℕ) : ℝ) * (1 - (p n : ℝ)) ^ (n - 1) :=
          mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos hqp _)
        linarith [hmom_bounds.1]
      have hmom_le : compSubOneFactorialMoment n 1 (p n) ≤
          4 * ((n : ℝ) * (1 - (p n : ℝ)) ^ n) := by
        have hnm : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have hqpow : (1 - (p n : ℝ)) ^ (n - 1) ≤ 2 * (1 - (p n : ℝ)) ^ n := by
          have h1 : (1 - (p n : ℝ)) ^ n = (1 - (p n : ℝ)) * (1 - (p n : ℝ)) ^ (n - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hn1]
          nlinarith [pow_nonneg hqp.le (n - 1)]
        have hmul := mul_le_mul hnm hqpow (pow_nonneg hqp.le _) (Nat.cast_nonneg n)
        linarith [hmom_bounds.2]
      have hu_bd : 1 - isolatedProb n (p n) ≤
          4 / ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ^ 2 := by
        have h1 := one_sub_isolatedProb_le_two_div_sq hn1 (p n) hqp
        have hX2 : 0 < ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ^ 2 := by positivity
        have h2 : 2 / ((1 - (p n : ℝ)) * ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ^ 2) ≤
            4 / ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ^ 2 := by
          rw [div_le_div_iff₀ (mul_pos hqp hX2) hX2]
          nlinarith
        exact h1.trans h2
      have h4_le : 4 / ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ^ 2 ≤
          1 / compSubOneFactorialMoment n 1 (p n) := by
        rw [div_le_div_iff₀ (by positivity) hmom_pos, one_mul]
        have hX_pos : 0 < (n : ℝ) * (1 - (p n : ℝ)) ^ n := by linarith
        nlinarith [hmom_le, hnq_gt40]
      have hp_le_u : connectedProb n (p n) ≤ 1 - isolatedProb n (p n) :=
        connectedProb_le_one_sub_isolatedProb hn2 (p n)
      have hpi_succ : (1 / 2 : ℝ) ≤ isolatedProb (n + 1) (p n) := by
        have h1 := one_sub_inv_le_isolatedProb (by omega : 1 ≤ n + 1) (p n) hqp
        have hge : (20 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (1 - (p n : ℝ)) ^ (n + 1) := by
          have hns : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
          have hpow : (1 - (p n : ℝ)) ^ (n + 1) =
              (1 - (p n : ℝ)) * (1 - (p n : ℝ)) ^ n := by rw [pow_succ']
          rw [hpow]
          have h2 : (1 / 2 : ℝ) * ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ≤
              ((n + 1 : ℕ) : ℝ) * ((1 - (p n : ℝ)) * (1 - (p n : ℝ)) ^ n) := by
            have h3 := mul_le_mul_of_nonneg_right hqhalf (pow_nonneg hqp.le n)
            have h4 := mul_le_mul hns h3 (by positivity) (Nat.cast_nonneg _)
            linarith
          linarith
        have hinv : 1 / (((n + 1 : ℕ) : ℝ) * (1 - (p n : ℝ)) ^ (n + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        linarith
      have hprod_le : compSubOneFactorialMoment n 1 (p n) * connectedProb n (p n) ≤
          isolatedProb (n + 1) (p n) := by
        have h1 : compSubOneFactorialMoment n 1 (p n) * connectedProb n (p n) ≤
            (4 * ((n : ℝ) * (1 - (p n : ℝ)) ^ n)) *
              (4 / ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ^ 2) :=
          mul_le_mul hmom_le (hp_le_u.trans hu_bd)
            (by rw [connectedProb_def]; exact measureReal_nonneg) (by linarith)
        have h2 : (4 * ((n : ℝ) * (1 - (p n : ℝ)) ^ n)) *
              (4 / ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ^ 2) ≤ 1 / 2 := by
          have hX : 0 < (n : ℝ) * (1 - (p n : ℝ)) ^ n := by linarith
          have hrew : (4 * ((n : ℝ) * (1 - (p n : ℝ)) ^ n)) *
              (4 / ((n : ℝ) * (1 - (p n : ℝ)) ^ n) ^ 2) =
              16 / ((n : ℝ) * (1 - (p n : ℝ)) ^ n) := by
            field_simp [hX.ne']; ring
          rw [hrew, div_le_div_iff₀ hX (by norm_num)]
          linarith
        exact (h1.trans h2).trans hpi_succ
      refine ⟨⟨htb.1.1, hp_le_u.trans (hu_bd.trans h4_le)⟩,
        ⟨by linarith [hu_bd.trans h4_le], htb.2.1.2⟩, hprod_le⟩

end Papers.arxiv_1904_01263
