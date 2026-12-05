module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Garlík, "Resolution Lower Bounds for
   Refutation Statements", lipics-mfcs-2019-37, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2019.37. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 parameters and asymptotic inequalities

Defines the restriction probability `paramP ε t = t ^ (-paramA ε)` and clause-width parameter
`paramW t = t ^ (4 / 5)` from Section 4 of Garlík (MFCS 2019), and proves that for every `ε > 0`
there exist `δ > 0` and `t₀` such that the paper's inequalities (17)–(19) (together with the
additional `2 p² t` term needed for the repaired Lemma 13 bound on `B₁ ∩ A_I = ∅`) hold for all
`n, r, s, t` with `t ≥ s ≥ n + 1`, `r ≥ 2`, `n ≥ 2`, `t ≥ (max r n) ^ (3 + ε)`, and `t ≥ t₀`.
-/

public section

namespace Papers.lipics_mfcs_2019_37

/-- Exponent `a = min ((2 + ε / 2) / (3 + ε / 2)) (3 / 4)` for `p = t ^ (-a)`. -/
noncomputable def paramA (ε : ℝ) : ℝ :=
  min ((2 + ε / 2) / (3 + ε / 2)) (3 / 4)

/-- Restriction inclusion probability `p = t ^ (-a)`. -/
noncomputable def paramP (ε : ℝ) (t : ℕ) : ℝ :=
  (t : ℝ) ^ (-paramA ε)

/-- Width threshold `w = t ^ (4 / 5)`. -/
noncomputable def paramW (t : ℕ) : ℝ :=
  (t : ℝ) ^ ((4 : ℝ) / 5)

theorem two_thirds_lt_paramA {ε : ℝ} (hε : 0 < ε) : (2 : ℝ) / 3 < paramA ε := by
  unfold paramA
  refine lt_min ?_ (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

theorem paramA_le_three_fourths (ε : ℝ) : paramA ε ≤ 3 / 4 :=
  min_le_right _ _

theorem paramA_le_frac (ε : ℝ) : paramA ε ≤ (2 + ε / 2) / (3 + ε / 2) :=
  min_le_left _ _

theorem paramP_pos {ε : ℝ} {t : ℕ} (ht : 0 < t) : 0 < paramP ε t :=
  Real.rpow_pos_of_pos (Nat.cast_pos.2 ht) _

theorem paramW_pos {t : ℕ} (ht : 0 < t) : 0 < paramW t :=
  Real.rpow_pos_of_pos (Nat.cast_pos.2 ht) _

theorem paramP_le_one {ε : ℝ} {t : ℕ} (hε : 0 < ε) (ht : 1 ≤ t) : paramP ε t ≤ 1 := by
  unfold paramP
  have ha : 0 ≤ paramA ε := le_trans (by norm_num) (two_thirds_lt_paramA hε).le
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  calc (t : ℝ) ^ (-paramA ε) ≤ (t : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    _ = 1 := Real.rpow_zero _

/-- Elementary bound: for `c > 0`, `c * x ≤ exp (c * x)` gives `x ^ (-α) → 0` quantitatively via
`x ^ α ≥ 1 + α * log x` and even simpler power bounds. Here we use Mathlib's `Tendsto` for
`rpow` and `exp`/`log` to extract a single threshold `t₀`. -/
private theorem tendsto_rpow_neg_zero {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun x : ℝ => x ^ (-α)) Filter.atTop (nhds 0) :=
  tendsto_rpow_neg_atTop hα

private theorem tendsto_exp_neg_rpow_mul {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ => Real.exp (-(c * x ^ α))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => -(c * x ^ α)) Filter.atTop Filter.atBot := by
    have hpow : Filter.Tendsto (fun x : ℝ => x ^ α) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop hα
    exact Filter.tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop hc)
  exact Real.tendsto_exp_atBot.comp h1

private theorem tendsto_poly_mul_exp_neg_rpow {k α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ => x ^ k * Real.exp (-(c * x ^ α))) Filter.atTop (nhds 0) := by
  -- Change of variables: `y = x ^ α`, so `x ^ k * exp (-c * x ^ α) = y ^ (k / α) * exp (-c * y)`.
  have hbase : Filter.Tendsto (fun y : ℝ => y ^ (k / α) * Real.exp (-(c * y)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun z : ℝ => z ^ (k / α) * Real.exp (-z)) Filter.atTop (nhds 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using
        isLittleO_rpow_exp_atTop (k / α) |>.tendsto_div_nhds_zero
    have h2 : Filter.Tendsto (fun y : ℝ => (c * y) ^ (k / α) * Real.exp (-(c * y)))
        Filter.atTop (nhds 0) :=
      h1.comp (Filter.tendsto_id.const_mul_atTop hc)
    have h3 : Filter.Tendsto
        (fun y : ℝ => (c ^ (k / α))⁻¹ * ((c * y) ^ (k / α) * Real.exp (-(c * y))))
        Filter.atTop (nhds 0) := by
      simpa using h2.const_mul (c ^ (k / α))⁻¹
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Real.mul_rpow hc.le hy.le, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne', one_mul]
  have hcomp := hbase.comp (tendsto_rpow_atTop hα)
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul hx.le, mul_div_cancel₀ _ hα.ne']

/-- For any `ε > 0`, there exist `δ > 0` and `t₀ ≥ 4` such that for all `n, r, s, t` with
`t ≥ s ≥ n + 1`, `r ≥ 2`, `n ≥ 2`, `t ≥ (max r n) ^ (3 + ε)`, and `t ≥ t₀`, the strengthened
inequalities (17'), (18), and (19) hold (with `p = paramP ε t` and `w = paramW t`). -/
theorem exists_params_inequalities {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ t₀ : ℕ, 4 ≤ t₀ ∧
      ∀ n r s t : ℕ,
        s ≤ t → n + 1 ≤ s → 2 ≤ r → 2 ≤ n →
        ((max r n : ℕ) : ℝ) ^ (3 + ε) ≤ (t : ℝ) → t₀ ≤ t →
        let p := paramP ε t
        let w := paramW t
        max (Real.exp (-(p * w / 3)) + 2 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)))
            (Real.exp (-(p * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ))))) *
              (2 : ℝ) ^ ((t : ℝ) ^ δ) +
          3 * (s : ℝ) * Real.exp (-(p * (t : ℝ) / 3)) +
          3 * p + 67 * p ^ 3 * (s : ℝ) * (t : ℝ) + 2 * p ^ 2 * (t : ℝ) < 1 ∧
        10 * p * (t : ℝ) + 4 * w < (t : ℝ) / 4 ∧
        Real.exp (Real.exp (Real.log (t : ℝ) - p * (t : ℝ) / 3)) < 2 := by
  let a := paramA ε
  have ha_gt : (2 : ℝ) / 3 < a := two_thirds_lt_paramA hε
  have ha_le34 : a ≤ 3 / 4 := paramA_le_three_fourths ε
  have ha_lefrac : a ≤ (2 + ε / 2) / (3 + ε / 2) := paramA_le_frac ε
  -- Exponent for `p * t / max r n`:
  let β : ℝ := (ε / 2) / ((3 + ε / 2) * (3 + ε))
  have hβ_pos : 0 < β := by
    dsimp [β]; positivity
  have hβ_le : β ≤ 1 - a - 1 / (3 + ε) := by
    have h1 : 1 / (3 + ε / 2) ≤ 1 - a := by
      have : 1 - (2 + ε / 2) / (3 + ε / 2) = 1 / (3 + ε / 2) := by
        field_simp; ring
      linarith
    have h2 : 1 / (3 + ε / 2) - 1 / (3 + ε) = β := by
      dsimp [β]; field_simp; ring
    linarith
  -- Choose `δ = min (1 / 40) (β / 2) > 0`.
  let δ : ℝ := min (1 / 40) (β / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_1_40 : δ ≤ 1 / 40 := min_le_left _ _
  have hδ_le_β2 : δ ≤ β / 2 := min_le_right _ _
  -- Positive exponents for the vanishing terms:
  have h3a_pos : 0 < 3 * a - 2 := by linarith
  have h2a_pos : 0 < 2 * a - 1 := by linarith
  have ha_pos : 0 < a := by linarith
  -- Eventual bounds on `x : ℝ` as `x → ∞`:
  -- 1. `2 ^ (x ^ δ) ≤ exp (x ^ (1/40))` and `x ^ (1/20) / 6 ≥ x ^ (1/40)` eventually.
  have hev_pw : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (-(x ^ ((1 : ℝ) / 20) / 3)) * (2 : ℝ) ^ (x ^ δ) < 1 / 16 := by
    have h1 : Filter.Tendsto (fun x : ℝ => Real.exp (-(1 / 6 * x ^ ((1 : ℝ) / 20))))
        Filter.atTop (nhds 0) :=
      tendsto_exp_neg_rpow_mul (by norm_num) (by norm_num)
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp (-(1 / 6 * x ^ ((1 : ℝ) / 20))) < 1 / 16 :=
      h1.eventually (gt_mem_nhds (by norm_num))
    have h3 : Filter.Tendsto (fun x : ℝ => x ^ (-((1 : ℝ) / 40))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_zero (by norm_num)
    have h4 : ∀ᶠ x : ℝ in Filter.atTop, x ^ (-((1 : ℝ) / 40)) < 1 / 6 :=
      h3.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), h2, h4] with x hx1 hexp hrat
    have hxpos : 0 < x := by linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h2e
    have h2pow : (2 : ℝ) ^ (x ^ δ) ≤ Real.exp (x ^ ((1 : ℝ) / 40)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.2
      calc Real.log 2 * x ^ δ ≤ 1 * x ^ δ :=
            mul_le_mul_of_nonneg_right hlog2 (Real.rpow_pos_of_pos hxpos _).le
        _ = x ^ δ := one_mul _
        _ ≤ x ^ ((1 : ℝ) / 40) := Real.rpow_le_rpow_of_exponent_le hx1 hδ_le_1_40
    have hcmp : x ^ ((1 : ℝ) / 40) ≤ 1 / 6 * x ^ ((1 : ℝ) / 20) := by
      have hsplit : x ^ ((1 : ℝ) / 40) = x ^ (-((1 : ℝ) / 40)) * x ^ ((1 : ℝ) / 20) := by
        rw [← Real.rpow_add hxpos]; norm_num
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hrat.le (Real.rpow_pos_of_pos hxpos _).le
    calc Real.exp (-(x ^ ((1 : ℝ) / 20) / 3)) * (2 : ℝ) ^ (x ^ δ)
        ≤ Real.exp (-(x ^ ((1 : ℝ) / 20) / 3)) * Real.exp (x ^ ((1 : ℝ) / 40)) :=
          mul_le_mul_of_nonneg_left h2pow (Real.exp_pos _).le
      _ = Real.exp (-(x ^ ((1 : ℝ) / 20) / 3) + x ^ ((1 : ℝ) / 40)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 / 6 * x ^ ((1 : ℝ) / 20))) := by
          apply Real.exp_le_exp.2; linarith
      _ < 1 / 16 := hexp
  -- 2. `2 * x * exp (-(x^(1/4) / 3)) * 2^(x^δ) < 1 / 16`.
  have hev_pt1 : ∀ᶠ x : ℝ in Filter.atTop,
      2 * x * Real.exp (-(x ^ ((1 : ℝ) / 4) / 3)) * (2 : ℝ) ^ (x ^ δ) < 1 / 16 := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(1 / 6 * x ^ ((1 : ℝ) / 4))))
        Filter.atTop (nhds 0) :=
      tendsto_poly_mul_exp_neg_rpow (by norm_num) (by norm_num)
    have h2 : ∀ᶠ x : ℝ in Filter.atTop,
        x ^ (1 : ℝ) * Real.exp (-(1 / 6 * x ^ ((1 : ℝ) / 4))) < 1 / 32 :=
      h1.eventually (gt_mem_nhds (by norm_num))
    have h3 : Filter.Tendsto (fun x : ℝ => x ^ (-((9 : ℝ) / 40))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_zero (by norm_num)
    have h4 : ∀ᶠ x : ℝ in Filter.atTop, x ^ (-((9 : ℝ) / 40)) < 1 / 6 :=
      h3.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), h2, h4] with x hx1 hexp hrat
    have hxpos : 0 < x := by linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h2e
    have h2pow : (2 : ℝ) ^ (x ^ δ) ≤ Real.exp (x ^ ((1 : ℝ) / 40)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.2
      calc Real.log 2 * x ^ δ ≤ 1 * x ^ δ :=
            mul_le_mul_of_nonneg_right hlog2 (Real.rpow_pos_of_pos hxpos _).le
        _ = x ^ δ := one_mul _
        _ ≤ x ^ ((1 : ℝ) / 40) := Real.rpow_le_rpow_of_exponent_le hx1 hδ_le_1_40
    have hcmp : x ^ ((1 : ℝ) / 40) ≤ 1 / 6 * x ^ ((1 : ℝ) / 4) := by
      have hsplit : x ^ ((1 : ℝ) / 40) = x ^ (-((9 : ℝ) / 40)) * x ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hxpos]; norm_num
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hrat.le (Real.rpow_pos_of_pos hxpos _).le
    rw [Real.rpow_one] at hexp
    calc 2 * x * Real.exp (-(x ^ ((1 : ℝ) / 4) / 3)) * (2 : ℝ) ^ (x ^ δ)
        ≤ 2 * x * (Real.exp (-(x ^ ((1 : ℝ) / 4) / 3)) * Real.exp (x ^ ((1 : ℝ) / 40))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2pow (Real.exp_pos _).le) (by positivity)
      _ = 2 * (x * Real.exp (-(x ^ ((1 : ℝ) / 4) / 3) + x ^ ((1 : ℝ) / 40))) := by
          rw [← Real.exp_add]; ring
      _ ≤ 2 * (x * Real.exp (-(1 / 6 * x ^ ((1 : ℝ) / 4)))) := by
          gcongr; linarith
      _ < 1 / 16 := by linarith
  -- 3. `exp (-(x ^ β / 8)) * 2 ^ (x ^ δ) < 1 / 8`.
  have hev_r : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (-(x ^ β / 8)) * (2 : ℝ) ^ (x ^ δ) < 1 / 8 := by
    have h1 : Filter.Tendsto (fun x : ℝ => Real.exp (-(1 / 16 * x ^ β)))
        Filter.atTop (nhds 0) :=
      tendsto_exp_neg_rpow_mul hβ_pos (by norm_num)
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp (-(1 / 16 * x ^ β)) < 1 / 8 :=
      h1.eventually (gt_mem_nhds (by norm_num))
    have h3 : Filter.Tendsto (fun x : ℝ => x ^ (-(β / 2))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_zero (by linarith)
    have h4 : ∀ᶠ x : ℝ in Filter.atTop, x ^ (-(β / 2)) < 1 / 16 :=
      h3.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), h2, h4] with x hx1 hexp hrat
    have hxpos : 0 < x := by linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h2e
    have h2pow : (2 : ℝ) ^ (x ^ δ) ≤ Real.exp (x ^ (β / 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.2
      calc Real.log 2 * x ^ δ ≤ 1 * x ^ δ :=
            mul_le_mul_of_nonneg_right hlog2 (Real.rpow_pos_of_pos hxpos _).le
        _ = x ^ δ := one_mul _
        _ ≤ x ^ (β / 2) := Real.rpow_le_rpow_of_exponent_le hx1 hδ_le_β2
    have hcmp : x ^ (β / 2) ≤ 1 / 16 * x ^ β := by
      have hsplit : x ^ (β / 2) = x ^ (-(β / 2)) * x ^ β := by
        rw [← Real.rpow_add hxpos]; ring_nf
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hrat.le (Real.rpow_pos_of_pos hxpos _).le
    calc Real.exp (-(x ^ β / 8)) * (2 : ℝ) ^ (x ^ δ)
        ≤ Real.exp (-(x ^ β / 8)) * Real.exp (x ^ (β / 2)) :=
          mul_le_mul_of_nonneg_left h2pow (Real.exp_pos _).le
      _ = Real.exp (-(x ^ β / 8) + x ^ (β / 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 / 16 * x ^ β)) := by apply Real.exp_le_exp.2; linarith
      _ < 1 / 8 := hexp
  -- 4. `3 * x * exp (-(x^(1/4) / 3)) < 1 / 8`.
  have hev_pt2 : ∀ᶠ x : ℝ in Filter.atTop,
      3 * x * Real.exp (-(x ^ ((1 : ℝ) / 4) / 3)) < 1 / 8 := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(1 / 3 * x ^ ((1 : ℝ) / 4))))
        Filter.atTop (nhds 0) :=
      tendsto_poly_mul_exp_neg_rpow (by norm_num) (by norm_num)
    filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 24 by norm_num))] with x hx
    rw [Real.rpow_one] at hx
    have : 1 / 3 * x ^ ((1 : ℝ) / 4) = x ^ ((1 : ℝ) / 4) / 3 := by ring
    rw [this] at hx
    linarith
  -- 5. `3 * x^(-a) < 1 / 8`, `67 * x^(-(3a-2)) < 1 / 8`, `2 * x^(-(2a-1)) < 1 / 8`.
  have hev_p : ∀ᶠ x : ℝ in Filter.atTop, 3 * x ^ (-a) < 1 / 8 := by
    filter_upwards [(tendsto_rpow_neg_zero ha_pos).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 24 by norm_num))] with x hx
    linarith
  have hev_p3 : ∀ᶠ x : ℝ in Filter.atTop, 67 * x ^ (-(3 * a - 2)) < 1 / 8 := by
    filter_upwards [(tendsto_rpow_neg_zero h3a_pos).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (8 * 67) by norm_num))] with x hx
    linarith
  have hev_p2 : ∀ᶠ x : ℝ in Filter.atTop, 2 * x ^ (-(2 * a - 1)) < 1 / 8 := by
    filter_upwards [(tendsto_rpow_neg_zero h2a_pos).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))] with x hx
    linarith
  -- 6. For (18): `10 * x^(-a) < 1 / 8` and `4 * x^(-1/5) < 1 / 8`.
  have hev_18a : ∀ᶠ x : ℝ in Filter.atTop, 10 * x ^ (-a) < 1 / 8 := by
    filter_upwards [(tendsto_rpow_neg_zero ha_pos).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 80 by norm_num))] with x hx
    linarith
  have hev_18b : ∀ᶠ x : ℝ in Filter.atTop, 4 * x ^ (-(1 : ℝ) / 5) < 1 / 8 := by
    have h := (tendsto_rpow_neg_zero (α := (1 : ℝ) / 5) (by norm_num)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num))
    filter_upwards [h] with x hx
    have : -(1 : ℝ) / 5 = -((1 : ℝ) / 5) := by ring
    rw [this]; linarith
  -- 7. For (19): `x * exp (-(x^(1/4) / 3)) < log 2`.
  have hev_19 : ∀ᶠ x : ℝ in Filter.atTop,
      x * Real.exp (-(x ^ ((1 : ℝ) / 4) / 3)) < Real.log 2 := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(1 / 3 * x ^ ((1 : ℝ) / 4))))
        Filter.atTop (nhds 0) :=
      tendsto_poly_mul_exp_neg_rpow (by norm_num) (by norm_num)
    filter_upwards [h1.eventually (gt_mem_nhds (Real.log_pos (show (1 : ℝ) < 2 by norm_num)))]
      with x hx
    rw [Real.rpow_one] at hx
    have : 1 / 3 * x ^ ((1 : ℝ) / 4) = x ^ ((1 : ℝ) / 4) / 3 := by ring
    rwa [this] at hx
  -- Combine all eventual bounds into a single threshold `X₀`.
  have hall := hev_pw.and (hev_pt1.and (hev_r.and (hev_pt2.and
    (hev_p.and (hev_p3.and (hev_p2.and (hev_18a.and (hev_18b.and
      (hev_19.and (Filter.eventually_ge_atTop (4 : ℝ)))))))))))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨X₀, hX₀⟩ := hall
  refine ⟨δ, hδ_pos, max 4 (Nat.ceil X₀), le_max_left _ _, ?_⟩
  intro n r s t hst hns hr2 hn2 htr ht0
  have hx_ge : X₀ ≤ (t : ℝ) := by
    have : Nat.ceil X₀ ≤ t := le_trans (le_max_right _ _) ht0
    exact le_trans (Nat.le_ceil X₀) (by exact_mod_cast this)
  obtain ⟨hpw, hpt1, hrm, hpt2, hp, hp3, hp2, h18a, h18b, h19, ht4⟩ := hX₀ (t : ℝ) hx_ge
  have htpos : (0 : ℝ) < (t : ℝ) := by linarith
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by linarith
  have hs_le_t : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  dsimp only
  -- Common `rpow` identities for `p = t ^ (-a)` and `w = t ^ (4/5)`:
  have hpt_eq : paramP ε t * (t : ℝ) = (t : ℝ) ^ (1 - a) := by
    unfold paramP
    calc (t : ℝ) ^ (-a) * (t : ℝ) = (t : ℝ) ^ (-a) * (t : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (t : ℝ) ^ (-a + 1) := (Real.rpow_add htpos _ _).symm
      _ = (t : ℝ) ^ (1 - a) := by ring_nf
  have hpt_ge : (t : ℝ) ^ ((1 : ℝ) / 4) ≤ paramP ε t * (t : ℝ) := by
    rw [hpt_eq]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hpw_ge : (t : ℝ) ^ ((1 : ℝ) / 20) ≤ paramP ε t * paramW t := by
    unfold paramP paramW
    rw [← Real.rpow_add htpos]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hmax_pos : (0 : ℝ) < ((max r n : ℕ) : ℝ) := by
    have : 2 ≤ max r n := le_trans hr2 (le_max_left _ _)
    exact_mod_cast (show 0 < max r n by omega)
  have hmax_le : ((max r n : ℕ) : ℝ) ≤ (t : ℝ) ^ (1 / (3 + ε)) := by
    have hpos3 : (0 : ℝ) < 3 + ε := by linarith
    calc ((max r n : ℕ) : ℝ) = (((max r n : ℕ) : ℝ) ^ (3 + ε)) ^ (1 / (3 + ε)) := by
          rw [← Real.rpow_mul hmax_pos.le, mul_one_div_cancel hpos3.ne', Real.rpow_one]
      _ ≤ (t : ℝ) ^ (1 / (3 + ε)) :=
          Real.rpow_le_rpow (Real.rpow_pos_of_pos hmax_pos _).le htr (by positivity)
  have hptr_ge : (t : ℝ) ^ β ≤ paramP ε t * (t : ℝ) / ((max r n : ℕ) : ℝ) := by
    rw [hpt_eq]
    calc (t : ℝ) ^ β ≤ (t : ℝ) ^ (1 - a - 1 / (3 + ε)) :=
          Real.rpow_le_rpow_of_exponent_le ht1 hβ_le
      _ = (t : ℝ) ^ (1 - a) / (t : ℝ) ^ (1 / (3 + ε)) := Real.rpow_sub htpos _ _
      _ ≤ (t : ℝ) ^ (1 - a) / ((max r n : ℕ) : ℝ) := by
          exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos htpos _).le hmax_pos hmax_le
  refine ⟨?_, ?_, ?_⟩
  · -- Inequality (17')
    have hterm1a : Real.exp (-(paramP ε t * paramW t / 3)) * (2 : ℝ) ^ ((t : ℝ) ^ δ) < 1 / 16 := by
      refine lt_of_le_of_lt ?_ hpw
      gcongr
    have hterm1b :
        2 * (s : ℝ) * Real.exp (-(paramP ε t * (t : ℝ) / 3)) * (2 : ℝ) ^ ((t : ℝ) ^ δ) <
          1 / 16 := by
      refine lt_of_le_of_lt ?_ hpt1
      gcongr
    have hterm1 :
        (Real.exp (-(paramP ε t * paramW t / 3)) +
          2 * (s : ℝ) * Real.exp (-(paramP ε t * (t : ℝ) / 3))) *
            (2 : ℝ) ^ ((t : ℝ) ^ δ) < 1 / 8 := by
      rw [add_mul]; linarith
    have hterm2 :
        Real.exp (-(paramP ε t * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)))) *
          (2 : ℝ) ^ ((t : ℝ) ^ δ) < 1 / 8 := by
      refine lt_of_le_of_lt ?_ hrm
      have hdiv : (t : ℝ) ^ β / 8 ≤
          paramP ε t * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)) := by
        rw [show paramP ε t * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ)) =
            (paramP ε t * (t : ℝ) / ((max r n : ℕ) : ℝ)) / 8 by ring]
        linarith
      gcongr
    have hmax_lt :
        max (Real.exp (-(paramP ε t * paramW t / 3)) +
              2 * (s : ℝ) * Real.exp (-(paramP ε t * (t : ℝ) / 3)))
            (Real.exp (-(paramP ε t * (t : ℝ) / (8 * ((max r n : ℕ) : ℝ))))) *
              (2 : ℝ) ^ ((t : ℝ) ^ δ) < 1 / 8 := by
      rw [max_mul_of_nonneg _ _ (Real.rpow_pos_of_pos (by norm_num) _).le]
      exact max_lt hterm1 hterm2
    have hterm3 : 3 * (s : ℝ) * Real.exp (-(paramP ε t * (t : ℝ) / 3)) < 1 / 8 := by
      refine lt_of_le_of_lt ?_ hpt2
      gcongr
    have hterm4 : 3 * paramP ε t < 1 / 8 := hp
    have hterm5 : 67 * paramP ε t ^ 3 * (s : ℝ) * (t : ℝ) < 1 / 8 := by
      refine lt_of_le_of_lt ?_ hp3
      have hpow : paramP ε t ^ 3 * (t : ℝ) * (t : ℝ) = (t : ℝ) ^ (-(3 * a - 2)) := by
        unfold paramP
        calc ((t : ℝ) ^ (-a)) ^ 3 * (t : ℝ) * (t : ℝ)
            = (t : ℝ) ^ ((-a) * (3 : ℕ)) * (t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (1 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le, Real.rpow_one]
          _ = (t : ℝ) ^ ((-a) * (3 : ℕ) + 1 + 1) := by
              rw [← Real.rpow_add htpos, ← Real.rpow_add htpos]
          _ = (t : ℝ) ^ (-(3 * a - 2)) := by norm_num; ring_nf
      have hp0 : 0 ≤ paramP ε t := (paramP_pos (by omega)).le
      calc 67 * paramP ε t ^ 3 * (s : ℝ) * (t : ℝ)
          ≤ 67 * paramP ε t ^ 3 * (t : ℝ) * (t : ℝ) := by gcongr
        _ = 67 * (paramP ε t ^ 3 * (t : ℝ) * (t : ℝ)) := by ring
        _ = 67 * (t : ℝ) ^ (-(3 * a - 2)) := by rw [hpow]
    have hterm6 : 2 * paramP ε t ^ 2 * (t : ℝ) < 1 / 8 := by
      refine lt_of_le_of_lt ?_ hp2
      have hpow : paramP ε t ^ 2 * (t : ℝ) = (t : ℝ) ^ (-(2 * a - 1)) := by
        unfold paramP
        calc ((t : ℝ) ^ (-a)) ^ 2 * (t : ℝ)
            = (t : ℝ) ^ ((-a) * (2 : ℕ)) * (t : ℝ) ^ (1 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le, Real.rpow_one]
          _ = (t : ℝ) ^ ((-a) * (2 : ℕ) + 1) := (Real.rpow_add htpos _ _).symm
          _ = (t : ℝ) ^ (-(2 * a - 1)) := by norm_num; ring_nf
      rw [mul_assoc, hpow]
    linarith
  · -- Inequality (18): `10 * p * t + 4 * w < t / 4`
    have hw_eq : paramW t = (t : ℝ) ^ (-(1 : ℝ) / 5) * (t : ℝ) := by
      unfold paramW
      calc (t : ℝ) ^ ((4 : ℝ) / 5) = (t : ℝ) ^ (-(1 : ℝ) / 5 + 1) := by norm_num
        _ = (t : ℝ) ^ (-(1 : ℝ) / 5) * (t : ℝ) ^ (1 : ℝ) := Real.rpow_add htpos _ _
        _ = (t : ℝ) ^ (-(1 : ℝ) / 5) * (t : ℝ) := by rw [Real.rpow_one]
    have h1 : 10 * paramP ε t * (t : ℝ) < (1 / 8) * (t : ℝ) :=
      mul_lt_mul_of_pos_right h18a htpos
    have h2 : 4 * paramW t < (1 / 8) * (t : ℝ) := by
      rw [hw_eq, ← mul_assoc]
      exact mul_lt_mul_of_pos_right h18b htpos
    linarith
  · -- Inequality (19): `exp (exp (log t - p * t / 3)) < 2`
    have hinner : Real.exp (Real.log (t : ℝ) - paramP ε t * (t : ℝ) / 3) < Real.log 2 := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log htpos]
      refine lt_of_le_of_lt ?_ h19
      gcongr
    calc Real.exp (Real.exp (Real.log (t : ℝ) - paramP ε t * (t : ℝ) / 3))
        < Real.exp (Real.log 2) := Real.exp_lt_exp.2 hinner
      _ = 2 := Real.exp_log (by norm_num)

end Papers.lipics_mfcs_2019_37
