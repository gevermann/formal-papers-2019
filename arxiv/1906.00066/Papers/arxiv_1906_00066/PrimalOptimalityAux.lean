module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Wei, Karthikeyan Natesan Ramamurthy,
   Flavio du Pin Calmon, "Optimized Score Transformation for Consistent Fair Classification",
   Journal of Machine Learning Research 22 (2021) 1-78 / arXiv:1906.00066 (v3),
   https://arxiv.org/abs/1906.00066. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_00066.DualSurrogate
public import Papers.arxiv_1906_00066.ChernoffAndKL

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Auxiliary Score-Transformation Divergence Bounds (Lemmas 22–24)

This module formalizes the three auxiliary real-analytic lemmas from `arXiv:1906.00066v3` /
JMLR 22 (2021) Appendix `sec:consistency:primalOptProofs` (`20-1143.tex:2104-2186`) used to prove
Lemma 16 (`lem:primalConsistency1`) and Theorem 5 (`thm:primalOpt`):

- **Lemma 22 (`lem:primalConsistency3`, `20-1143.tex:2106-2132`)**: uniform log-ratio supremum
  identities for `rStar μ r` and `1 - rStar μ r` achieved at `μ = 1` and `μ = -1`.
- **Lemma 23 (`lem:primalConsistency4`, `20-1143.tex:2134-2167`)**: upper bound
  `r * log(r/r̂) + log 2` and repaired sharp lower bound `-6141 / 10000` (with rational series proof
  at `t₀ = 70236 / 100000`; `20-1143.tex`'s `-0.6140` is refuted in `ErrataCounterexamples.lean`).
- **Lemma 24 (`lem:primalConsistency5`, `20-1143.tex:2169-2186`)**: global domination
  `barD r r̂ ≤ binaryKLDiv r r̂ + 2`.
- Quantitative modulus bound `barD_le_binaryKLDiv_add_sqrt`: proves
  `barD r r̂ ≤ binaryKLDiv r r̂ + 2 * |r - r̂| + √|r - r̂|`, yielding explicit convergence in
  probability of `E[barD(r(X), r̂(X))]` from Assumption 7 (`ass:rhatKL`).

## Main declarations

- `Papers.arxiv_1906_00066.barD`: symmetric divergence-like bound `barD r r̂`.
- `Papers.arxiv_1906_00066.lem_primalConsistency3_left`,
  `Papers.arxiv_1906_00066.lem_primalConsistency3_right`,
  `Papers.arxiv_1906_00066.barD_upper_of_rStar`: Lemma 22 (`lem:primalConsistency3`).
- `Papers.arxiv_1906_00066.lem_primalConsistency4_left`,
  `Papers.arxiv_1906_00066.lem_primalConsistency4_right`: Lemma 23 (`lem:primalConsistency4`,
  repaired constant `-6141 / 10000`).
- `Papers.arxiv_1906_00066.lem_primalConsistency5`: Lemma 24 (`lem:primalConsistency5`).
- `Papers.arxiv_1906_00066.barD_le_binaryKLDiv_add_sqrt`: explicit Pinsker-modulus bound for
  `barD`.
-/

public section

namespace Papers.arxiv_1906_00066

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

/-! ### Auxiliary Divergence `barD` -/
section BarDDef

/-- Auxiliary symmetrized log-ratio divergence `D̄(r ‖ r̂)` (`20-1143.tex:2072`). -/
noncomputable def barD (r rHat : ℝ) : ℝ :=
  r * |Real.log ((1 - √(1 - r)) / (1 - √(1 - rHat)))| +
    (1 - r) * |Real.log ((1 - √r) / (1 - √rHat))|

/-- Definitional expansion of `barD`. -/
lemma barD_def (r rHat : ℝ) :
    barD r rHat =
      r * |Real.log ((1 - √(1 - r)) / (1 - √(1 - rHat)))| +
        (1 - r) * |Real.log ((1 - √r) / (1 - √rHat))| := by
  unfold barD; rfl

/-- Nonnegativity of `barD` for $r \in [0, 1]$. -/
theorem barD_nonneg {r : ℝ} (hr : r ∈ Icc 0 1) (rHat : ℝ) : 0 ≤ barD r rHat := by
  rw [barD_def]
  have h1 : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
  exact add_nonneg (mul_nonneg hr.1 (abs_nonneg _)) (mul_nonneg h1 (abs_nonneg _))

/-- Complement symmetry `barD (1 - r) (1 - rHat) = barD r rHat`. -/
theorem barD_one_sub (r rHat : ℝ) : barD (1 - r) (1 - rHat) = barD r rHat := by
  rw [barD_def, barD_def]
  have h1 : 1 - (1 - r) = r := by ring
  have h2 : 1 - (1 - rHat) = rHat := by ring
  rw [h1, h2]; ring

/-- Diagonal vanishing `barD r r = 0`. -/
@[simp] theorem barD_self (r : ℝ) : barD r r = 0 := by
  rw [barD_def]
  have hdiv : ∀ u : ℝ, Real.log (u / u) = 0 := fun u ↦ by
    by_cases hu : u = 0
    · simp [hu]
    · simp [div_self hu]
  simp [hdiv]

/-- Measurability of `(1 - √(1 - ·))` and `barD`. -/
theorem measurable_barD : Measurable (Function.uncurry barD) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦
      p.1 * |Real.log ((1 - √(1 - p.1)) / (1 - √(1 - p.2)))| +
        (1 - p.1) * |Real.log ((1 - √p.1) / (1 - √p.2))|) := by
    fun_prop
  have heq : Function.uncurry barD = fun p : ℝ × ℝ ↦
      p.1 * |Real.log ((1 - √(1 - p.1)) / (1 - √(1 - p.2)))| +
        (1 - p.1) * |Real.log ((1 - √p.1) / (1 - √p.2))| := by
    funext ⟨_, _⟩; exact barD_def _ _
  exact heq ▸ hm

end BarDDef

/-! ### Lemma 22 (`lem:primalConsistency3`) -/
section Lemma22

private noncomputable def sqrtOneSubDenom (μ t : ℝ) : ℝ :=
  (1 + μ + √((1 - μ) ^ 2 + 4 * t ^ 2 * μ)) / (1 + t)

private lemma discr_sqrtOneSub_pos {μ t : ℝ} (hμ : μ ≠ 1) (ht : t ∈ Ico 0 1) :
    0 < (1 - μ) ^ 2 + 4 * t ^ 2 * μ := by
  rcases le_or_gt 0 μ with hμ0 | hμ0
  · have hsq : 0 < (1 - μ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hμ))
    have h4 : 0 ≤ 4 * t ^ 2 * μ := by positivity
    linarith
  · have ht2 : t ^ 2 < 1 := by
      have : t ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ ht.2 ht.1 two_ne_zero
      simpa using this
    have h4 : 4 * μ < 4 * t ^ 2 * μ := by nlinarith [hμ0]
    have hid : (1 - μ) ^ 2 + 4 * μ = (1 + μ) ^ 2 := by ring
    nlinarith [sq_nonneg (1 + μ)]

private lemma add_sqrt_discr_pos (μ : ℝ) {t : ℝ} (ht : t ∈ Ico 0 1) :
    0 < 1 + μ + √((1 - μ) ^ 2 + 4 * t ^ 2 * μ) := by
  rcases lt_trichotomy μ (-1) with hlt | rfl | hgt
  · have ht2 : 1 - t ^ 2 > 0 := by nlinarith [ht.1, ht.2]
    have hdiscr : (1 + μ) ^ 2 < (1 - μ) ^ 2 + 4 * t ^ 2 * μ := by
      have : (1 - μ) ^ 2 + 4 * t ^ 2 * μ - (1 + μ) ^ 2 = -4 * μ * (1 - t ^ 2) := by ring
      nlinarith
    have hlt_sq : -(1 + μ) < √((1 - μ) ^ 2 + 4 * t ^ 2 * μ) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ -(1 + μ))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith
  · have hpos : 0 < (1 - (-1 : ℝ)) ^ 2 + 4 * t ^ 2 * (-1) := discr_sqrtOneSub_pos (by norm_num) ht
    have hsqrt : 0 < √((1 - (-1 : ℝ)) ^ 2 + 4 * t ^ 2 * (-1)) := Real.sqrt_pos.mpr hpos
    linarith
  · have : 0 < 1 + μ := by linarith
    have : 0 ≤ √((1 - μ) ^ 2 + 4 * t ^ 2 * μ) := Real.sqrt_nonneg _
    linarith

private lemma sqrtOneSubDenom_pos (μ : ℝ) {t : ℝ} (ht : t ∈ Ico 0 1) :
    0 < sqrtOneSubDenom μ t :=
  div_pos (add_sqrt_discr_pos μ ht) (by linarith [ht.1])

private lemma sqrtOneSubDenom_one {t : ℝ} (ht : t ∈ Ico 0 1) :
    sqrtOneSubDenom 1 t = 2 := by
  rw [sqrtOneSubDenom, sub_self, zero_pow two_ne_zero, zero_add, mul_one]
  have hsq : √(4 * t ^ 2) = 2 * t := by
    rw [show 4 * t ^ 2 = (2 * t) ^ 2 by ring, Real.sqrt_sq (by linarith [ht.1])]
  rw [hsq]
  have hden : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
  field_simp [hden]; ring

private lemma rStar_eq_reparam (μ : ℝ) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    rStar μ r = 2 * (1 - √(1 - r)) / sqrtOneSubDenom μ (√(1 - r)) := by
  have hr_mem : r ∈ Icc 0 1 := ⟨hr.1.le, hr.2⟩
  set t : ℝ := √(1 - r)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_lt : t < 1 := by
    calc t = √(1 - r) := rfl
      _ < √1 := Real.sqrt_lt_sqrt (sub_nonneg.mpr hr.2) (by linarith [hr.1])
      _ = 1 := Real.sqrt_one
  have ht_mem : t ∈ Ico 0 1 := ⟨ht_nonneg, ht_lt⟩
  have ht_sq : t ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.mpr hr.2)
  have hdiscr_eq : (1 + μ) ^ 2 - 4 * r * μ = (1 - μ) ^ 2 + 4 * t ^ 2 * μ := by
    linear_combination -4 * μ * ht_sq
  have hadd_pos : 0 < 1 + μ + √((1 + μ) ^ 2 - 4 * r * μ) := by
    rw [hdiscr_eq]; exact add_sqrt_discr_pos μ ht_mem
  have hr_eq := rStar_eq_div_add_sqrt hr_mem hadd_pos.ne'
  rw [hr_eq, hdiscr_eq, sqrtOneSubDenom]
  have h1t : 1 + t ≠ 0 := by linarith
  have hr_id : r = (1 - t) * (1 + t) := by linarith [ht_sq]
  rw [hr_id]
  field_simp [h1t]

private lemma rStar_one_eq {r : ℝ} (hr : r ∈ Icc 0 1) : rStar 1 r = 1 - √(1 - r) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp [rStar_zero_right]
  · rw [rStar_eq_reparam 1 ⟨hr0, hr.2⟩]
    have ht_lt : √(1 - r) < 1 :=
      (Real.sqrt_lt_sqrt (sub_nonneg.mpr hr.2) (by linarith [hr0])).trans_eq Real.sqrt_one
    rw [sqrtOneSubDenom_one ⟨Real.sqrt_nonneg _, ht_lt⟩]
    ring

private lemma sqrtOneSubDenom_antitoneOn (μ : ℝ) : AntitoneOn (sqrtOneSubDenom μ) (Ico 0 1) := by
  by_cases hμ1 : μ = 1
  · subst hμ1
    intro t₁ ht₁ t₂ ht₂ _
    rw [sqrtOneSubDenom_one ht₁, sqrtOneSubDenom_one ht₂]
  have hdiff_discr : ∀ t : ℝ, HasDerivAt (fun s ↦ (1 - μ) ^ 2 + 4 * s ^ 2 * μ) (8 * t * μ) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using (hasDerivAt_pow 2 t)
    have h2 := ((h1.const_mul 4).mul_const μ).const_add ((1 - μ) ^ 2)
    exact h2.congr_deriv (by ring)
  have hcont : ContinuousOn (sqrtOneSubDenom μ) (Ico 0 1) := by
    intro t ht
    have hden_cont : ContinuousAt (fun s : ℝ ↦ 1 + s) t :=
      (continuousAt_const.add continuousAt_id)
    refine (ContinuousAt.div ?_ hden_cont (by dsimp; linarith [ht.1])).continuousWithinAt
    refine continuousAt_const.add ?_
    exact Real.continuous_sqrt.continuousAt.comp (hdiff_discr t).continuousAt
  refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hcont ?_ ?_
  · rw [interior_Ico]
    intro t ht
    have ht_mem : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hpos := discr_sqrtOneSub_pos hμ1 ht_mem
    have hd_sqrt := (hasDerivAt_sqrt hpos.ne').comp t (hdiff_discr t)
    have hd_num : HasDerivAt (fun s ↦ 1 + μ + √((1 - μ) ^ 2 + 4 * s ^ 2 * μ))
        (4 * t * μ / √((1 - μ) ^ 2 + 4 * t ^ 2 * μ)) t := by
      refine (hd_sqrt.const_add (1 + μ)).congr_deriv ?_
      ring
    have hd := hd_num.div ((hasDerivAt_id' t).const_add 1) (by linarith [ht.1])
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro t ht
    have ht_mem : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hpos := discr_sqrtOneSub_pos hμ1 ht_mem
    set D : ℝ := √((1 - μ) ^ 2 + 4 * t ^ 2 * μ)
    have hD_pos : 0 < D := Real.sqrt_pos.mpr hpos
    have hD_sq : D ^ 2 = (1 - μ) ^ 2 + 4 * t ^ 2 * μ := Real.sq_sqrt hpos.le
    have hd_sqrt := (hasDerivAt_sqrt hpos.ne').comp t (hdiff_discr t)
    have hd_num : HasDerivAt (fun s ↦ 1 + μ + √((1 - μ) ^ 2 + 4 * s ^ 2 * μ)) (4 * t * μ / D) t :=
      (hd_sqrt.const_add (1 + μ)).congr_deriv (by ring)
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have hd_raw := hd_num.div ((hasDerivAt_id' t).const_add (1 : ℝ)) h1t
    have hd : HasDerivAt (sqrtOneSubDenom μ)
        ((4 * t * μ / D * (1 + t) - (1 + μ + √((1 - μ) ^ 2 + 4 * t ^ 2 * μ)) * 1) /
          (1 + t) ^ 2) t := hd_raw
    rw [hd.deriv]
    have halg : ((4 * t * μ / D) * (1 + t) - (1 + μ + D) * 1) / (1 + t) ^ 2 =
        ((4 * t * μ - (1 - μ) ^ 2) - (1 + μ) * D) / (D * (1 + t) ^ 2) := by
      field_simp [hD_pos.ne', h1t]
      linear_combination -hD_sq
    rw [halg]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have hid_sq : ((1 + μ) * D) ^ 2 - (4 * t * μ - (1 - μ) ^ 2) ^ 2 =
        4 * μ * (1 - μ) ^ 2 * (1 + t) ^ 2 := by
      linear_combination ((1 + μ) ^ 2) * hD_sq
    rcases le_or_gt 0 μ with hμ0 | hμ0
    · have h4 : 0 ≤ 4 * μ * (1 - μ) ^ 2 * (1 + t) ^ 2 := by positivity
      have hsq_le : (4 * t * μ - (1 - μ) ^ 2) ^ 2 ≤ ((1 + μ) * D) ^ 2 := by linarith
      have habs := abs_le_of_sq_le_sq' hsq_le (mul_nonneg (by linarith) hD_pos.le)
      linarith [habs.2]
    · have h4 : 4 * μ * (1 - μ) ^ 2 * (1 + t) ^ 2 ≤ 0 := by
        have hpos_sq : 0 ≤ (1 - μ) ^ 2 * (1 + t) ^ 2 := by positivity
        nlinarith [hμ0]
      have hsq_le : ((1 + μ) * D) ^ 2 ≤ (-(4 * t * μ - (1 - μ) ^ 2)) ^ 2 := by
        have hsq' : (-(4 * t * μ - (1 - μ) ^ 2)) ^ 2 = (4 * t * μ - (1 - μ) ^ 2) ^ 2 := neg_sq _
        linarith
      have hneg_rhs : 0 ≤ -(4 * t * μ - (1 - μ) ^ 2) := by nlinarith [ht.1, hμ0, sq_nonneg (1 - μ)]
      have habs := abs_le_of_sq_le_sq' hsq_le hneg_rhs
      linarith [habs.2]

/-- Pointwise upper bound in Lemma 22 for $r^*/r^*$. -/
theorem abs_log_rStar_div_le {r rHat : ℝ} (hr : r ∈ Ioc 0 1) (hrHat : rHat ∈ Ioc 0 1) (μ : ℝ) :
    |Real.log (rStar μ r / rStar μ rHat)| ≤
      |Real.log ((1 - √(1 - r)) / (1 - √(1 - rHat)))| := by
  suffices hle : ∀ a b : ℝ, a ∈ Ioc 0 1 → b ∈ Ioc 0 1 → b ≤ a → ∀ ν : ℝ,
      |Real.log (rStar ν a / rStar ν b)| ≤
        |Real.log ((1 - √(1 - a)) / (1 - √(1 - b)))| by
    rcases le_total rHat r with hba | hab
    · exact hle r rHat hr hrHat hba μ
    · rw [← abs_neg (Real.log (rStar μ r / rStar μ rHat)), ← Real.log_inv, inv_div]
      have h := hle rHat r hrHat hr hab μ
      rwa [← abs_neg (Real.log ((1 - √(1 - r)) / (1 - √(1 - rHat)))),
        ← Real.log_inv, inv_div]
  intro a b ha hb hba ν
  set ta : ℝ := √(1 - a)
  set tb : ℝ := √(1 - b)
  have hta_mem : ta ∈ Ico 0 1 := ⟨Real.sqrt_nonneg _,
    (Real.sqrt_lt_sqrt (sub_nonneg.mpr ha.2) (by linarith [ha.1])).trans_eq Real.sqrt_one⟩
  have htb_mem : tb ∈ Ico 0 1 := ⟨Real.sqrt_nonneg _,
    (Real.sqrt_lt_sqrt (sub_nonneg.mpr hb.2) (by linarith [hb.1])).trans_eq Real.sqrt_one⟩
  have htab : ta ≤ tb := Real.sqrt_le_sqrt (by linarith)
  have hden_le : sqrtOneSubDenom ν tb ≤ sqrtOneSubDenom ν ta :=
    sqrtOneSubDenom_antitoneOn ν hta_mem htb_mem htab
  have hden_a_pos := sqrtOneSubDenom_pos ν hta_mem
  have hden_b_pos := sqrtOneSubDenom_pos ν htb_mem
  have ha_pos : 0 < 1 - ta := sub_pos.mpr hta_mem.2
  have hb_pos : 0 < 1 - tb := sub_pos.mpr htb_mem.2
  have hr_b_pos : 0 < rStar ν b := by rw [rStar_eq_reparam ν hb]; positivity
  have hr_mono : 1 ≤ rStar ν a / rStar ν b := by
    rw [one_le_div hr_b_pos]
    rcases eq_or_lt_of_le hba with rfl | hlt
    · exact le_rfl
    · exact (rStar_strictMono_right ν hb.1.le hlt ha.2).le
  have hratio_le : rStar ν a / rStar ν b ≤ (1 - ta) / (1 - tb) := by
    rw [rStar_eq_reparam ν ha, rStar_eq_reparam ν hb]
    have hid : (2 * (1 - ta) / sqrtOneSubDenom ν ta) /
        (2 * (1 - tb) / sqrtOneSubDenom ν tb) =
        ((1 - ta) / (1 - tb)) * (sqrtOneSubDenom ν tb / sqrtOneSubDenom ν ta) := by
      field_simp [hden_a_pos.ne', hden_b_pos.ne', hb_pos.ne']
    rw [hid]
    exact mul_le_of_le_one_right (div_nonneg ha_pos.le hb_pos.le)
      ((div_le_one hden_a_pos).mpr hden_le)
  rw [abs_of_nonneg (Real.log_nonneg hr_mono),
    abs_of_nonneg (Real.log_nonneg ((one_le_div hb_pos).mpr (by linarith)))]
  exact Real.log_le_log (one_pos.trans_le hr_mono) hratio_le

/-- Pointwise upper bound in Lemma 22 for $(1 - r^*)/(1 - r^*)$. -/
theorem abs_log_one_sub_rStar_div_le {r rHat : ℝ} (hr : r ∈ Ico 0 1) (hrHat : rHat ∈ Ico 0 1)
    (μ : ℝ) :
    |Real.log ((1 - rStar μ r) / (1 - rStar μ rHat))| ≤ |Real.log ((1 - √r) / (1 - √rHat))| := by
  have hr' : 1 - r ∈ Ioc 0 1 := ⟨sub_pos.mpr hr.2, by linarith [hr.1]⟩
  have hrHat' : 1 - rHat ∈ Ioc 0 1 := ⟨sub_pos.mpr hrHat.2, by linarith [hrHat.1]⟩
  have h := abs_log_rStar_div_le hr' hrHat' (-μ)
  rw [rStar_neg_one_sub, rStar_neg_one_sub] at h
  simpa [sub_sub_cancel] using h

/-- **Lemma 22 (left identity, `lem:primalConsistency3`)**: for $r, \hat{r} \in (0, 1]$,
$\sup_{\mu} |\log(r^*(\mu; r) / r^*(\mu; \hat{r}))| =
|\log((1 - \sqrt{1 - r}) / (1 - \sqrt{1 - \hat{r}}))|$. -/
theorem lem_primalConsistency3_left {r rHat : ℝ} (hr : r ∈ Ioc 0 1) (hrHat : rHat ∈ Ioc 0 1) :
    (⨆ μ : ℝ, |Real.log (rStar μ r / rStar μ rHat)|) =
      |Real.log ((1 - √(1 - r)) / (1 - √(1 - rHat)))| := by
  have hbd : BddAbove (range fun μ : ℝ ↦ |Real.log (rStar μ r / rStar μ rHat)|) :=
    ⟨_, by rintro _ ⟨μ, rfl⟩; exact abs_log_rStar_div_le hr hrHat μ⟩
  refine le_antisymm (ciSup_le (abs_log_rStar_div_le hr hrHat)) ?_
  have h1 := le_ciSup hbd 1
  rwa [rStar_one_eq ⟨hr.1.le, hr.2⟩, rStar_one_eq ⟨hrHat.1.le, hrHat.2⟩] at h1

/-- **Lemma 22 (right identity, `lem:primalConsistency3`)**: for $r, \hat{r} \in [0, 1)$,
$\sup_{\mu} |\log((1 - r^*(\mu; r)) / (1 - r^*(\mu; \hat{r})))| =
|\log((1 - \sqrt{r}) / (1 - \sqrt{\hat{r}}))|$. -/
theorem lem_primalConsistency3_right {r rHat : ℝ} (hr : r ∈ Ico 0 1) (hrHat : rHat ∈ Ico 0 1) :
    (⨆ μ : ℝ, |Real.log ((1 - rStar μ r) / (1 - rStar μ rHat))|) =
      |Real.log ((1 - √r) / (1 - √rHat))| := by
  have hbd : BddAbove (range fun μ : ℝ ↦ |Real.log ((1 - rStar μ r) / (1 - rStar μ rHat))|) :=
    ⟨_, by rintro _ ⟨μ, rfl⟩; exact abs_log_one_sub_rStar_div_le hr hrHat μ⟩
  refine le_antisymm (ciSup_le (abs_log_one_sub_rStar_div_le hr hrHat)) ?_
  have hm1 := le_ciSup hbd (-1)
  have h1r : 1 - rStar (-1) r = 1 - √r := by
    have hr' : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hr.2.le, by linarith [hr.1]⟩
    have h' := rStar_neg_one_sub (1 : ℝ) (1 - r)
    rw [sub_sub_cancel] at h'
    have h1 := rStar_one_eq hr'
    rw [sub_sub_cancel] at h1
    linarith
  have h1rH : 1 - rStar (-1) rHat = 1 - √rHat := by
    have hrH' : 1 - rHat ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hrHat.2.le, by linarith [hrHat.1]⟩
    have h' := rStar_neg_one_sub (1 : ℝ) (1 - rHat)
    rw [sub_sub_cancel] at h'
    have h1 := rStar_one_eq hrH'
    rw [sub_sub_cancel] at h1
    linarith
  rwa [h1r, h1rH] at hm1

/-- Pointwise domination by `barD` for all $\mu \in \mathbb{R}$ when $(r, \hat{r}) \in [0, 1]^2$
satisfies absolute continuity ($\hat{r} = 0 \implies r = 0$ and $\hat{r} = 1 \implies r = 1$). -/
theorem abs_sub_log_rStar_le_barD {r rHat : ℝ} (hr : r ∈ Icc 0 1) (hrHat : rHat ∈ Icc 0 1)
    (h0 : rHat = 0 → r = 0) (h1 : rHat = 1 → r = 1) (μ : ℝ) :
    |r * Real.log (rStar μ r / rStar μ rHat) +
        (1 - r) * Real.log ((1 - rStar μ r) / (1 - rStar μ rHat))| ≤ barD r rHat := by
  have htri : |r * Real.log (rStar μ r / rStar μ rHat) +
        (1 - r) * Real.log ((1 - rStar μ r) / (1 - rStar μ rHat))| ≤
      r * |Real.log (rStar μ r / rStar μ rHat)| +
        (1 - r) * |Real.log ((1 - rStar μ r) / (1 - rStar μ rHat))| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hr.1]
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.2)]
  refine htri.trans (add_le_add ?_ ?_)
  · rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · simp
    · have hrHat0 : 0 < rHat := lt_of_le_of_ne hrHat.1 fun heq ↦ hr0.ne' (h0 heq.symm)
      exact mul_le_mul_of_nonneg_left
        (abs_log_rStar_div_le ⟨hr0, hr.2⟩ ⟨hrHat0, hrHat.2⟩ μ) hr.1
  · rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · simp
    · have hrHat1 : rHat < 1 := lt_of_le_of_ne hrHat.2 fun heq ↦ hr1.ne (h1 heq)
      exact mul_le_mul_of_nonneg_left
        (abs_log_one_sub_rStar_div_le ⟨hr.1, hr1⟩ ⟨hrHat.1, hrHat1⟩ μ) (sub_nonneg.mpr hr.2)

end Lemma22

/-! ### Lemma 23 (`lem:primalConsistency4`) & Rational Log Certificate -/
section Lemma23

private lemma log_one_add_div_one_sub_lower {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5) ≤ Real.log ((1 + x) / (1 - x)) := by
  let f : ℝ → ℝ := fun s ↦ Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5)
  have hf_diff : ∀ s ∈ Ico (0 : ℝ) 1,
      HasDerivAt f (2 * s ^ 6 / (1 - s ^ 2)) s := fun s hs ↦ by
    have h1p : 0 < 1 + s := by linarith [hs.1]
    have h1m : 0 < 1 - s := sub_pos.mpr hs.2
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := by
      simpa only [add_comm] using (hasDerivAt_id' s).const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s :=
      ((hasDerivAt_id' s).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hd_num := hd1.div hd2 h1m.ne'
    have hd_log : HasDerivAt (fun t ↦ Real.log ((1 + t) / (1 - t))) (2 / (1 - s ^ 2)) s := by
      have hd_log0 := hd_num.log (div_pos h1p h1m).ne'
      have h1ns : (1 : ℝ) - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      refine hd_log0.congr_deriv ?_
      change ((1 * (1 - s) - (1 + s) * -1) / (1 - s) ^ 2) / ((1 + s) / (1 - s)) = 2 / (1 - s ^ 2)
      field_simp [h1p.ne', h1m.ne', h1ns]; ring
    have hd_poly : HasDerivAt (fun t ↦ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5))
        (2 * (1 + s ^ 2 + s ^ 4)) s := by
      have hp3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (s ^ 2) s := by
        simpa using ((hasDerivAt_pow 3 s).div_const 3).congr_deriv (by ring)
      have hp5 : HasDerivAt (fun t : ℝ ↦ t ^ 5 / 5) (s ^ 4) s := by
        simpa using ((hasDerivAt_pow 5 s).div_const 5).congr_deriv (by ring)
      exact (((hasDerivAt_id' s).add hp3).add hp5).const_mul 2
    refine (hd_log.sub hd_poly).congr_deriv ?_
    have hne : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    field_simp [hne]; ring
  have hf0 : f 0 = 0 := by simp [f]
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · have hmono : 0 ≤ f x := by
      have hcont : ContinuousOn f (Icc 0 x) := fun s hs ↦
        (hf_diff s ⟨hs.1, hs.2.trans_lt hx1⟩).continuousAt.continuousWithinAt
      have hnonneg : ∀ s ∈ Ioo 0 x, 0 ≤ 2 * s ^ 6 / (1 - s ^ 2) := fun s hs ↦ by
        have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2.trans hx1]
        positivity
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f (fun s ↦ 2 * s ^ 6 / (1 - s ^ 2))
        hx_pos hcont (fun s hs ↦ hf_diff s ⟨hs.1.le, hs.2.trans hx1⟩)
      have hc_nn : 0 ≤ 2 * c ^ 6 / (1 - c ^ 2) := hnonneg c hc
      have hdiv : 0 ≤ (f x - f 0) / (x - 0) := hmv.symm ▸ hc_nn
      have hsub := mul_nonneg hdiv hx_pos.le
      rw [sub_zero, div_mul_cancel₀ _ hx_pos.ne', hf0, sub_zero] at hsub
      exact hsub
    dsimp [f] at hmono; linarith

private lemma log_one_add_div_one_sub_upper {x c : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c) (hc1 : c < 1) :
    Real.log ((1 + x) / (1 - x)) ≤
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * (1 - c ^ 2))) := by
  let g : ℝ → ℝ := fun s ↦
    2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / (7 * (1 - c ^ 2))) - Real.log ((1 + s) / (1 - s))
  have hc_pos : 0 < 1 - c ^ 2 := by nlinarith [hx0.trans hxc, hc1]
  have hg_diff : ∀ s ∈ Icc (0 : ℝ) c,
      HasDerivAt g (2 * s ^ 6 * (1 / (1 - c ^ 2) - 1 / (1 - s ^ 2))) s := fun s hs ↦ by
    have hs1 : s < 1 := hs.2.trans_lt hc1
    have h1p : 0 < 1 + s := by linarith [hs.1]
    have h1m : 0 < 1 - s := sub_pos.mpr hs1
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := by
      simpa only [add_comm] using (hasDerivAt_id' s).const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s :=
      ((hasDerivAt_id' s).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hd_num := hd1.div hd2 h1m.ne'
    have hd_log : HasDerivAt (fun t ↦ Real.log ((1 + t) / (1 - t))) (2 / (1 - s ^ 2)) s := by
      have hd_log0 := hd_num.log (div_pos h1p h1m).ne'
      have h1ns : (1 : ℝ) - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      refine hd_log0.congr_deriv ?_
      change ((1 * (1 - s) - (1 + s) * -1) / (1 - s) ^ 2) / ((1 + s) / (1 - s)) = 2 / (1 - s ^ 2)
      field_simp [h1p.ne', h1m.ne', h1ns]; ring
    have hd_poly : HasDerivAt
        (fun t ↦ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - c ^ 2))))
        (2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 / (1 - c ^ 2))) s := by
      have hp3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (s ^ 2) s := by
        simpa using ((hasDerivAt_pow 3 s).div_const 3).congr_deriv (by ring)
      have hp5 : HasDerivAt (fun t : ℝ ↦ t ^ 5 / 5) (s ^ 4) s := by
        simpa using ((hasDerivAt_pow 5 s).div_const 5).congr_deriv (by ring)
      have hp7 : HasDerivAt (fun t : ℝ ↦ t ^ 7 / (7 * (1 - c ^ 2)))
          (s ^ 6 / (1 - c ^ 2)) s := by
        have h := (hasDerivAt_pow 7 s).div_const (7 * (1 - c ^ 2))
        exact h.congr_deriv (by field_simp [hc_pos.ne']; ring)
      exact ((((hasDerivAt_id' s).add hp3).add hp5).add hp7).const_mul 2
    refine (hd_poly.sub hd_log).congr_deriv ?_
    have hns : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs1]
    field_simp [hc_pos.ne', hns]; ring
  have hg0 : g 0 = 0 := by simp [g]
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · have hcont : ContinuousOn g (Icc 0 x) := fun s hs ↦
      (hg_diff s ⟨hs.1, hs.2.trans hxc⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope g
      (fun s ↦ 2 * s ^ 6 * (1 / (1 - c ^ 2) - 1 / (1 - s ^ 2)))
      hx_pos hcont (fun s hs ↦ hg_diff s ⟨hs.1.le, hs.2.le.trans hxc⟩)
    have hξ1 : ξ < 1 := (hξ.2.le.trans hxc).trans_lt hc1
    have h1ξ : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ1]
    have hle_sq : 1 - c ^ 2 ≤ 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2.le.trans hxc]
    have hinv : 1 / (1 - ξ ^ 2) ≤ 1 / (1 - c ^ 2) :=
      one_div_le_one_div_of_le hc_pos hle_sq
    have hd_nn : 0 ≤ 2 * ξ ^ 6 * (1 / (1 - c ^ 2) - 1 / (1 - ξ ^ 2)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hinv)
    have hdiv : 0 ≤ (g x - g 0) / (x - 0) := hmv.symm ▸ hd_nn
    have hsub := mul_nonneg hdiv hx_pos.le
    rw [sub_zero, div_mul_cancel₀ _ hx_pos.ne', hg0, sub_zero] at hsub
    dsimp [g] at hsub; linarith

/-- Explicit rational bounds on `log (1 / (1 - 70236 / 100000))` used for both the repaired
Lemma 23 (`lem:primalConsistency4`) constant `-6141 / 10000` and the refutation of `-0.6140`. -/
theorem log_inv_one_sub_t0_bounds :
    let t₀ : ℝ := 70236 / 100000
    (1211869 / 1000000 : ℝ) ≤ Real.log (1 / (1 - t₀)) ∧
      Real.log (1 / (1 - t₀)) ≤ 1211871 / 1000000 := by
  intro t₀
  let x₁ : ℝ := 1 / 7
  let x₂ : ℝ := 15013 / 491237
  have hx1_eq : (1 + x₁) / (1 - x₁) = 4 / 3 := by norm_num [x₁]
  have hx2_eq : (1 + x₂) / (1 - x₂) = 253125 / 238112 := by norm_num [x₂]
  have hdecomp : 1 / (1 - t₀) = ((1 + x₁) / (1 - x₁)) ^ 4 * ((1 + x₂) / (1 - x₂)) := by
    rw [hx1_eq, hx2_eq]; norm_num [t₀]
  have hlog : Real.log (1 / (1 - t₀)) =
      4 * Real.log ((1 + x₁) / (1 - x₁)) + Real.log ((1 + x₂) / (1 - x₂)) := by
    rw [hdecomp, Real.log_mul (by norm_num [x₁]) (by norm_num [x₂]), Real.log_pow]
    ring
  rw [hlog]
  have h1_lo := log_one_add_div_one_sub_lower (x := x₁) (by norm_num [x₁]) (by norm_num [x₁])
  have h2_lo := log_one_add_div_one_sub_lower (x := x₂) (by norm_num [x₂]) (by norm_num [x₂])
  have h1_hi := log_one_add_div_one_sub_upper (x := x₁) (c := x₁)
    (by norm_num [x₁]) le_rfl (by norm_num [x₁])
  have h2_hi := log_one_add_div_one_sub_upper (x := x₂) (c := x₂)
    (by norm_num [x₂]) le_rfl (by norm_num [x₂])
  have hlo_num : (1211869 / 1000000 : ℝ) ≤
      4 * (2 * (x₁ + x₁ ^ 3 / 3 + x₁ ^ 5 / 5)) + 2 * (x₂ + x₂ ^ 3 / 3 + x₂ ^ 5 / 5) := by
    norm_num [x₁, x₂]
  have hhi_num : 4 * (2 * (x₁ + x₁ ^ 3 / 3 + x₁ ^ 5 / 5 + x₁ ^ 7 / (7 * (1 - x₁ ^ 2)))) +
      2 * (x₂ + x₂ ^ 3 / 3 + x₂ ^ 5 / 5 + x₂ ^ 7 / (7 * (1 - x₂ ^ 2))) ≤
      (1211871 / 1000000 : ℝ) := by
    norm_num [x₁, x₂]
  exact ⟨by linarith, by linarith⟩

/-- Lower bound for Lemma 23 in terms of $t = \sqrt{1 - r} \in [0, 1]$:
$-6141 / 10000 \le (1 - t^2) \log(1 - t)$ (taking $0 \log 0 = 0$ at $t = 1$). -/
theorem one_sub_sq_mul_log_one_sub_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (-6141 / 10000 : ℝ) ≤ (1 - t ^ 2) * Real.log (1 - t) := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · norm_num
  rcases le_or_gt t (1 / 3) with ht_small | ht_big
  · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
    have hlog : -Real.log (1 - t) ≤ t / (1 - t) := by
      rw [← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)).trans_eq (by
        field_simp [h1t_pos.ne']; ring)
    have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
    have hmul : -((1 - t ^ 2) * Real.log (1 - t)) ≤ t * (1 + t) := by
      calc -((1 - t ^ 2) * Real.log (1 - t))
          = (1 - t ^ 2) * (-Real.log (1 - t)) := by ring
        _ ≤ (1 - t ^ 2) * (t / (1 - t)) := mul_le_mul_of_nonneg_left hlog h1t2
        _ = t * (1 + t) := by field_simp [h1t_pos.ne']; ring
    have hquad : t * (1 + t) ≤ 4 / 9 := by nlinarith
    linarith
  · set h : ℝ → ℝ := fun s ↦ (1 - s ^ 2) * Real.log (1 - s)
    set h' : ℝ → ℝ := fun s ↦ -2 * s * Real.log (1 - s) - (1 + s)
    set h'' : ℝ → ℝ := fun s ↦ -2 * Real.log (1 - s) + (3 * s - 1) / (1 - s)
    have hd1 : ∀ s ∈ Ico (1 / 3 : ℝ) 1, HasDerivAt h (h' s) s := fun s hs ↦ by
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      have hd_poly : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * s) s :=
        ((hasDerivAt_pow 2 s).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hd_log : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - s)) s :=
        (((hasDerivAt_id' s).const_sub (1 : ℝ)).log h1s.ne').congr_deriv (by ring)
      refine (hd_poly.mul hd_log).congr_deriv ?_
      dsimp [h']; field_simp [h1s.ne']; ring
    have hd2 : ∀ s ∈ Ico (1 / 3 : ℝ) 1, HasDerivAt h' (h'' s) s := fun s hs ↦ by
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      have hd_lin : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) s := by
        simpa using ((hasDerivAt_id' s).const_mul (-2)).congr_deriv (by ring)
      have hd_log : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - s)) s :=
        (((hasDerivAt_id' s).const_sub (1 : ℝ)).log h1s.ne').congr_deriv (by ring)
      have hd_1p : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 s :=
        (hasDerivAt_id' s).const_add (1 : ℝ)
      refine ((hd_lin.mul hd_log).sub hd_1p).congr_deriv ?_
      dsimp [h'']; field_simp [h1s.ne']; ring
    have h'_mono : MonotoneOn h' (Ico (1 / 3 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico (1 / 3) 1) ?_ ?_ ?_
      · exact fun s hs ↦ (hd2 s hs).continuousAt.continuousWithinAt
      · rw [interior_Ico]
        exact fun s hs ↦ (hd2 s ⟨hs.1.le, hs.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Ico]
        intro s hs
        rw [(hd2 s ⟨hs.1.le, hs.2⟩).deriv]
        have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
        have h1s_lt : 1 - s < 1 := by linarith [hs.1]
        have hlog_neg : Real.log (1 - s) < 0 := Real.log_neg h1s_pos h1s_lt
        have h3s : 0 ≤ (3 * s - 1) / (1 - s) := div_nonneg (by linarith [hs.1]) h1s_pos.le
        dsimp [h'']; linarith
    set t₀ : ℝ := 70236 / 100000
    have ht₀_mem : t₀ ∈ Ico (1 / 3 : ℝ) 1 := by norm_num [t₀]
    have ht_mem : t ∈ Ico (1 / 3 : ℝ) 1 := ⟨ht_big.le, ht_lt⟩
    have h_tangent : h t₀ + h' t₀ * (t - t₀) ≤ h t := by
      rcases lt_trichotomy t t₀ with hlt | rfl | hgt
      · have hcont : ContinuousOn h (Icc t t₀) := fun s hs ↦
          (hd1 s ⟨ht_mem.1.trans hs.1, hs.2.trans_lt ht₀_mem.2⟩).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope h h' hlt hcont
          (fun s hs ↦ hd1 s ⟨ht_mem.1.trans hs.1.le, hs.2.le.trans_lt ht₀_mem.2⟩)
        have hc_le : h' c ≤ h' t₀ :=
          h'_mono ⟨ht_mem.1.trans hc.1.le, hc.2.trans ht₀_mem.2⟩ ht₀_mem hc.2.le
        have hslope : (h t₀ - h t) / (t₀ - t) ≤ h' t₀ := hmv ▸ hc_le
        have hmul := (div_le_iff₀ (sub_pos.mpr hlt)).mp hslope
        linarith
      · ring_nf; exact le_rfl
      · have hcont : ContinuousOn h (Icc t₀ t) := fun s hs ↦
          (hd1 s ⟨ht₀_mem.1.trans hs.1, hs.2.trans_lt ht_mem.2⟩).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope h h' hgt hcont
          (fun s hs ↦ hd1 s ⟨ht₀_mem.1.trans hs.1.le, hs.2.le.trans_lt ht_mem.2⟩)
        have hc_ge : h' t₀ ≤ h' c :=
          h'_mono ht₀_mem ⟨ht₀_mem.1.trans hc.1.le, hc.2.trans ht_mem.2⟩ hc.1.le
        have hslope : h' t₀ ≤ (h t - h t₀) / (t - t₀) := hmv ▸ hc_ge
        have hmul := (le_div_iff₀ (sub_pos.mpr hgt)).mp hslope
        linarith
    obtain ⟨hL_lo, hL_hi⟩ := log_inv_one_sub_t0_bounds
    have ht₀_neg_log : -Real.log (1 - t₀) = Real.log (1 / (1 - t₀)) := by
      rw [one_div, Real.log_inv]
    have h_t0_ge : -(1 - t₀ ^ 2) * (1211871 / 1000000 : ℝ) ≤ h t₀ := by
      have h1t₀ : 0 ≤ 1 - t₀ ^ 2 := by norm_num [t₀]
      have hEq : h t₀ = -(1 - t₀ ^ 2) * Real.log (1 / (1 - t₀)) := by
        dsimp [h]; rw [← ht₀_neg_log]; ring
      rw [hEq]
      nlinarith
    have hp_lo : 2 * t₀ * (1211869 / 1000000 : ℝ) - (1 + t₀) ≤ h' t₀ := by
      have hEq : h' t₀ = 2 * t₀ * Real.log (1 / (1 - t₀)) - (1 + t₀) := by
        dsimp [h']; rw [← ht₀_neg_log]; ring
      rw [hEq]
      have ht₀_nn : 0 ≤ 2 * t₀ := by norm_num [t₀]
      nlinarith
    have hp_hi : h' t₀ ≤ 2 * t₀ * (1211871 / 1000000 : ℝ) - (1 + t₀) := by
      have hEq : h' t₀ = 2 * t₀ * Real.log (1 / (1 - t₀)) - (1 + t₀) := by
        dsimp [h']; rw [← ht₀_neg_log]; ring
      rw [hEq]
      have ht₀_nn : 0 ≤ 2 * t₀ := by norm_num [t₀]
      nlinarith
    have hhp_neg : h' t₀ ≤ 0 := hp_hi.trans (by norm_num [t₀])
    rcases le_or_gt t t₀ with hle | hlt
    · have hprod : 0 ≤ h' t₀ * (t - t₀) :=
        mul_nonneg_of_nonpos_of_nonpos hhp_neg (sub_nonpos.mpr hle)
      have h_t0_num : (-6141 / 10000 : ℝ) ≤ h t₀ := h_t0_ge.trans' (by norm_num [t₀])
      calc (-6141 / 10000 : ℝ)
          ≤ h t₀ := h_t0_num
        _ ≤ h t₀ + h' t₀ * (t - t₀) := le_add_of_nonneg_right hprod
        _ ≤ h t := h_tangent
    · have hprod : h' t₀ * (1 - t₀) ≤ h' t₀ * (t - t₀) :=
        mul_le_mul_of_nonpos_left (by linarith) hhp_neg
      have hprod2 : (2 * t₀ * (1211869 / 1000000 : ℝ) - (1 + t₀)) * (1 - t₀) ≤
          h' t₀ * (1 - t₀) :=
        mul_le_mul_of_nonneg_right hp_lo (by norm_num [t₀])
      have h_val : (-6141 / 10000 : ℝ) ≤ h t₀ + h' t₀ * (1 - t₀) := by
        have hnum : (-6141 / 10000 : ℝ) ≤
            -(1 - t₀ ^ 2) * (1211871 / 1000000 : ℝ) +
              (2 * t₀ * (1211869 / 1000000 : ℝ) - (1 + t₀)) * (1 - t₀) := by
          norm_num [t₀]
        exact hnum.trans (add_le_add h_t0_ge hprod2)
      calc (-6141 / 10000 : ℝ)
          ≤ h t₀ + h' t₀ * (1 - t₀) := h_val
        _ ≤ h t₀ + h' t₀ * (t - t₀) := add_le_add le_rfl hprod
        _ ≤ h t := h_tangent

/-- **Lemma 23 (left bounds, `lem:primalConsistency4`, repaired lower bound)**:
For $r, \hat{r} \in [0, 1]$ with $\hat{r} = 0 \implies r = 0$,
$-6141 / 10000 \le r \log((1 - \sqrt{1 - r}) / (1 - \sqrt{1 - \hat{r}}))
\le r \log(r / \hat{r}) + \log 2$.
(See `ErrataCounterexamples.lean` for refutation of `20-1143.tex`'s `-0.6140`.) -/
theorem lem_primalConsistency4_left {r rHat : ℝ} (hr : r ∈ Icc 0 1) (hrHat : rHat ∈ Icc 0 1)
    (h0 : rHat = 0 → r = 0) :
    (-6141 / 10000 : ℝ) ≤ r * Real.log ((1 - √(1 - r)) / (1 - √(1 - rHat))) ∧
      r * Real.log ((1 - √(1 - r)) / (1 - √(1 - rHat))) ≤ r * Real.log (r / rHat) + Real.log 2 := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · refine ⟨by norm_num, ?_⟩
    simp only [zero_mul, zero_add]
    exact (Real.log_pos one_lt_two).le
  have hrHat0 : 0 < rHat := lt_of_le_of_ne hrHat.1 fun h ↦ hr0.ne' (h0 h.symm)
  set u : ℝ := √(1 - r)
  set v : ℝ := √(1 - rHat)
  have hu_mem : u ∈ Ico 0 1 := ⟨Real.sqrt_nonneg _,
    (Real.sqrt_lt_sqrt (sub_nonneg.mpr hr.2) (by linarith)).trans_eq Real.sqrt_one⟩
  have hv_mem : v ∈ Ico 0 1 := ⟨Real.sqrt_nonneg _,
    (Real.sqrt_lt_sqrt (sub_nonneg.mpr hrHat.2) (by linarith)).trans_eq Real.sqrt_one⟩
  have hu_pos : 0 < 1 - u := sub_pos.mpr hu_mem.2
  have hv_pos : 0 < 1 - v := sub_pos.mpr hv_mem.2
  have hdiv_ge : 1 - u ≤ (1 - u) / (1 - v) := le_div_self hu_pos.le hv_pos (by linarith [hv_mem.1])
  have hlog_ge : Real.log (1 - u) ≤ Real.log ((1 - u) / (1 - v)) :=
    Real.log_le_log hu_pos hdiv_ge
  have hr_eq : r = 1 - u ^ 2 := by
    have : u ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.mpr hr.2); linarith
  have hrHat_eq : rHat = 1 - v ^ 2 := by
    have : v ^ 2 = 1 - rHat := Real.sq_sqrt (sub_nonneg.mpr hrHat.2); linarith
  have hlo : (-6141 / 10000 : ℝ) ≤ r * Real.log ((1 - u) / (1 - v)) := by
    calc (-6141 / 10000 : ℝ)
        ≤ (1 - u ^ 2) * Real.log (1 - u) := one_sub_sq_mul_log_one_sub_ge hu_mem.1 hu_mem.2.le
      _ = r * Real.log (1 - u) := by rw [← hr_eq]
      _ ≤ r * Real.log ((1 - u) / (1 - v)) := mul_le_mul_of_nonneg_left hlog_ge hr.1
  have h1u_pos : 0 < 1 + u := by linarith [hu_mem.1]
  have h1v_pos : 0 < 1 + v := by linarith [hv_mem.1]
  have hid : (1 - u) / (1 - v) = (r / rHat) * ((1 + v) / (1 + u)) := by
    rw [hr_eq, hrHat_eq,
      show 1 - u ^ 2 = (1 - u) * (1 + u) by ring,
      show 1 - v ^ 2 = (1 - v) * (1 + v) by ring]
    field_simp [hu_pos.ne', hv_pos.ne', h1u_pos.ne', h1v_pos.ne']
  have hfac_le : (1 + v) / (1 + u) ≤ 2 := by
    rw [div_le_iff₀ h1u_pos]
    linarith [hu_mem.1, hv_mem.2]
  have hlog_id : Real.log ((1 - u) / (1 - v)) =
      Real.log (r / rHat) + Real.log ((1 + v) / (1 + u)) := by
    rw [hid, Real.log_mul (div_pos hr0 hrHat0).ne' (div_pos h1v_pos h1u_pos).ne']
  have hlog_fac : Real.log ((1 + v) / (1 + u)) ≤ Real.log 2 :=
    Real.log_le_log (div_pos h1v_pos h1u_pos) hfac_le
  have hhi : r * Real.log ((1 - u) / (1 - v)) ≤ r * Real.log (r / rHat) + Real.log 2 := by
    rw [hlog_id, mul_add]
    have h1 : r * Real.log ((1 + v) / (1 + u)) ≤ r * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog_fac hr.1
    have h2 : r * Real.log 2 ≤ Real.log 2 :=
      mul_le_of_le_one_left (Real.log_pos one_lt_two).le hr.2
    linarith
  exact ⟨hlo, hhi⟩

/-- **Lemma 23 (right bounds, `lem:primalConsistency4`, repaired lower bound)**:
For $r, \hat{r} \in [0, 1]$ with $\hat{r} = 1 \implies r = 1$,
$-6141 / 10000 \le (1 - r) \log((1 - \sqrt{r}) / (1 - \sqrt{\hat{r}}))
\le (1 - r) \log((1 - r) / (1 - \hat{r})) + \log 2$. -/
theorem lem_primalConsistency4_right {r rHat : ℝ} (hr : r ∈ Icc 0 1) (hrHat : rHat ∈ Icc 0 1)
    (h1 : rHat = 1 → r = 1) :
    (-6141 / 10000 : ℝ) ≤ (1 - r) * Real.log ((1 - √r) / (1 - √rHat)) ∧
      (1 - r) * Real.log ((1 - √r) / (1 - √rHat)) ≤
        (1 - r) * Real.log ((1 - r) / (1 - rHat)) + Real.log 2 := by
  have hr' : 1 - r ∈ Icc 0 1 := ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩
  have hrHat' : 1 - rHat ∈ Icc 0 1 := ⟨sub_nonneg.mpr hrHat.2, by linarith [hrHat.1]⟩
  have h0' : 1 - rHat = 0 → 1 - r = 0 := fun heq ↦ by
    have : rHat = 1 := by linarith
    have := h1 this; linarith
  have h := lem_primalConsistency4_left hr' hrHat' h0'
  simpa [sub_sub_cancel] using h

end Lemma23

/-! ### Lemma 24 (`lem:primalConsistency5`) & Small-KL Modulus Bound -/
section Lemma24

private lemma neg_mul_log_div_le_exp_neg_one {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1)
    (h0 : q = 0 → p = 0) :
    -Real.exp (-1) ≤ p * Real.log (p / q) := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · rw [zero_mul, Left.neg_nonpos_iff]; exact (Real.exp_pos (-1)).le
  have hq0 : 0 < q := lt_of_le_of_ne hq.1 fun h ↦ hp0.ne' (h0 h.symm)
  set u : ℝ := p / q
  have hu : 0 < u := div_pos hp0 hq0
  have hlog : Real.log (1 / (Real.exp 1 * u)) ≤ 1 / (Real.exp 1 * u) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos (Real.exp_pos 1) hu))
  have hid : Real.log (1 / (Real.exp 1 * u)) = -(1 + Real.log u) := by
    rw [one_div, Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hu.ne', Real.log_exp]
  rw [hid] at hlog
  have hu_le : -(u * Real.log u) ≤ Real.exp (-1) := by
    have hmul : u * (-(1 + Real.log u)) ≤ u * (1 / (Real.exp 1 * u) - 1) :=
      mul_le_mul_of_nonneg_left hlog hu.le
    have hrhs : u * (1 / (Real.exp 1 * u) - 1) = Real.exp (-1) - u := by
      rw [Real.exp_neg]
      field_simp [hu.ne', (Real.exp_pos 1).ne']
    linarith
  have hp_eq : p * Real.log (p / q) = q * (u * Real.log u) := by
    dsimp [u]; field_simp [hq0.ne']
  have hmul_q : q * (-(u * Real.log u)) ≤ q * Real.exp (-1) :=
    mul_le_mul_of_nonneg_left hu_le hq.1
  have hq_exp : q * Real.exp (-1) ≤ Real.exp (-1) :=
    mul_le_of_le_one_left (Real.exp_pos (-1)).le hq.2
  linarith

/-- **Lemma 24 (`lem:primalConsistency5`, `20-1143.tex:2169-2186`)**: for $r, \hat{r} \in [0, 1]$
satisfying absolute continuity ($\hat{r} = 0 \implies r = 0$ and $\hat{r} = 1 \implies r = 1$),
$\bar{D}(r \Vert \hat{r}) \le D_{\mathrm{KL}}(r \Vert \hat{r}) + 2$. -/
theorem lem_primalConsistency5 {r rHat : ℝ} (hr : r ∈ Icc 0 1) (hrHat : rHat ∈ Icc 0 1)
    (h0 : rHat = 0 → r = 0) (h1 : rHat = 1 → r = 1) :
    barD r rHat ≤ InformationTheory.binaryKLDiv r rHat + 2 := by
  have hexp_ge : (163 / 60 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    exact hs
  have hexp_lt : Real.exp (-1 : ℝ) < 37 / 100 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    linarith
  obtain ⟨hL_lo, hL_hi⟩ := lem_primalConsistency4_left hr hrHat h0
  obtain ⟨hR_lo, hR_hi⟩ := lem_primalConsistency4_right hr hrHat h1
  have hkl_L := neg_mul_log_div_le_exp_neg_one hr hrHat h0
  have hr' : 1 - r ∈ Icc 0 1 := ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩
  have hrHat' : 1 - rHat ∈ Icc 0 1 := ⟨sub_nonneg.mpr hrHat.2, by linarith [hrHat.1]⟩
  have h0' : 1 - rHat = 0 → 1 - r = 0 := fun h ↦ by have := h1 (by linarith); linarith
  have hkl_R := neg_mul_log_div_le_exp_neg_one hr' hrHat' h0'
  have hL_abs : r * |Real.log ((1 - √(1 - r)) / (1 - √(1 - rHat)))| ≤
      r * Real.log (r / rHat) + 1 := by
    have h : |r * Real.log ((1 - √(1 - r)) / (1 - √(1 - rHat)))| ≤ r * Real.log (r / rHat) + 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rwa [abs_mul, abs_of_nonneg hr.1] at h
  have hR_abs : (1 - r) * |Real.log ((1 - √r) / (1 - √rHat))| ≤
      (1 - r) * Real.log ((1 - r) / (1 - rHat)) + 1 := by
    have h : |(1 - r) * Real.log ((1 - √r) / (1 - √rHat))| ≤
        (1 - r) * Real.log ((1 - r) / (1 - rHat)) + 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rwa [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.2)] at h
  rw [barD_def, InformationTheory.binaryKLDiv_def]
  linarith

private lemma abs_log_div_le_abs_sub_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.log (a / b)| ≤ |a - b| := by
  suffices h : ∀ u v : ℝ, 1 ≤ v → v ≤ u → Real.log (u / v) ≤ u - v by
    rcases le_total b a with hba | hab
    · have ha_pos : 0 < a := by linarith
      have hb_pos : 0 < b := by linarith
      rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hb_pos).mpr hba)),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      exact h a b hb hba
    · have ha_pos : 0 < a := by linarith
      have hb_pos : 0 < b := by linarith
      rw [← abs_neg (Real.log (a / b)), ← Real.log_inv, inv_div, abs_sub_comm a b,
        abs_of_nonneg (Real.log_nonneg ((one_le_div ha_pos).mpr hab)),
        abs_of_nonneg (sub_nonneg.mpr hab)]
      exact h b a ha hab
  intro u v hv hvu
  have hv_pos : 0 < v := by linarith
  have hu_pos : 0 < u := by linarith
  calc Real.log (u / v)
      ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
    _ = (u - v) / v := by field_simp [hv_pos.ne']
    _ ≤ u - v := div_le_self (sub_nonneg.mpr hvu) hv

private lemma abs_sqrt_sub_le_sqrt_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |√a - √b| ≤ √|a - b| := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  suffices h : ∀ u v : ℝ, 0 ≤ v → v ≤ u → (√u - √v) ^ 2 ≤ u - v by
    rcases le_total b a with hba | hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      exact h a b hb hba
    · rw [sub_sq_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact h b a ha hab
  intro u v hv hvu
  have hsv : √v ≤ √u := Real.sqrt_le_sqrt hvu
  have hsq_eq : (√u - √v) ^ 2 = (u - v) - 2 * √v * (√u - √v) := by
    rw [sub_sq, Real.sq_sqrt (hv.trans hvu), Real.sq_sqrt hv]
    nlinarith [Real.sqrt_nonneg v, Real.sq_sqrt hv, Real.sq_sqrt (hv.trans hvu)]
  have hnonneg : 0 ≤ 2 * √v * (√u - √v) :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg v)) (sub_nonneg.mpr hsv)
  linarith

private lemma left_term_le_abs_log_div_add_sqrt {r rHat : ℝ} (hr : r ∈ Icc 0 1)
    (hrHat : rHat ∈ Icc 0 1) (h0 : rHat = 0 → r = 0) :
    r * |Real.log ((1 - √(1 - r)) / (1 - √(1 - rHat)))| ≤
      r * |Real.log (r / rHat)| + r * √|r - rHat| := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp
  have hrHat0 : 0 < rHat := lt_of_le_of_ne hrHat.1 fun h ↦ hr0.ne' (h0 h.symm)
  set u : ℝ := √(1 - r)
  set v : ℝ := √(1 - rHat)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
  have hu_lt : u < 1 :=
    (Real.sqrt_lt_sqrt (sub_nonneg.mpr hr.2) (by linarith)).trans_eq Real.sqrt_one
  have hv_lt : v < 1 :=
    (Real.sqrt_lt_sqrt (sub_nonneg.mpr hrHat.2) (by linarith)).trans_eq Real.sqrt_one
  have hid : (1 - u) / (1 - v) = (r / rHat) * ((1 + v) / (1 + u)) := by
    have hr_eq : r = 1 - u ^ 2 := by linarith [Real.sq_sqrt (sub_nonneg.mpr hr.2)]
    have hrHat_eq : rHat = 1 - v ^ 2 := by linarith [Real.sq_sqrt (sub_nonneg.mpr hrHat.2)]
    rw [hr_eq, hrHat_eq,
      show 1 - u ^ 2 = (1 - u) * (1 + u) by ring,
      show 1 - v ^ 2 = (1 - v) * (1 + v) by ring]
    have h1mu : 1 - u ≠ 0 := (sub_pos.mpr hu_lt).ne'
    have h1mv : 1 - v ≠ 0 := (sub_pos.mpr hv_lt).ne'
    have h1pv : 1 + v ≠ 0 := by linarith
    have h1pu : 1 + u ≠ 0 := by linarith
    field_simp [h1mu, h1mv, h1pv, h1pu]
  have hlog : Real.log ((1 - u) / (1 - v)) =
      Real.log (r / rHat) + Real.log ((1 + v) / (1 + u)) := by
    rw [hid, Real.log_mul (div_pos hr0 hrHat0).ne' (div_pos (by linarith) (by linarith)).ne']
  have habs_fac : |Real.log ((1 + v) / (1 + u))| ≤ √|r - rHat| := by
    calc |Real.log ((1 + v) / (1 + u))|
        ≤ |(1 + v) - (1 + u)| := abs_log_div_le_abs_sub_of_one_le (by linarith) (by linarith)
      _ = |v - u| := by ring_nf
      _ ≤ √|(1 - rHat) - (1 - r)| :=
          abs_sqrt_sub_le_sqrt_abs_sub (sub_nonneg.mpr hrHat.2) (sub_nonneg.mpr hr.2)
      _ = √|r - rHat| := by rw [show (1 - rHat) - (1 - r) = r - rHat by ring]
  have habs : |Real.log ((1 - u) / (1 - v))| ≤ |Real.log (r / rHat)| + √|r - rHat| := by
    rw [hlog]; exact (abs_add_le _ _).trans (add_le_add le_rfl habs_fac)
  exact (mul_le_mul_of_nonneg_left habs hr.1).trans_eq (mul_add _ _ _)

/-- Explicit small-KL modulus bound for `barD`: for all $r, \hat{r} \in [0, 1]$ satisfying
absolute continuity ($\hat{r} = 0 \implies r = 0$ and $\hat{r} = 1 \implies r = 1$),
$\bar{D}(r \Vert \hat{r}) \le D_{\mathrm{KL}}(r \Vert \hat{r}) + 2 |r - \hat{r}| +
\sqrt{|r - \hat{r}|}$. -/
theorem barD_le_binaryKLDiv_add_sqrt {r rHat : ℝ} (hr : r ∈ Icc 0 1) (hrHat : rHat ∈ Icc 0 1)
    (h0 : rHat = 0 → r = 0) (h1 : rHat = 1 → r = 1) :
    barD r rHat ≤ InformationTheory.binaryKLDiv r rHat + 2 * |r - rHat| + √|r - rHat| := by
  have hL := left_term_le_abs_log_div_add_sqrt hr hrHat h0
  have hr' : 1 - r ∈ Icc 0 1 := ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩
  have hrHat' : 1 - rHat ∈ Icc 0 1 := ⟨sub_nonneg.mpr hrHat.2, by linarith [hrHat.1]⟩
  have h0' : 1 - rHat = 0 → 1 - r = 0 := fun h ↦ by have := h1 (by linarith); linarith
  have hR_raw := left_term_le_abs_log_div_add_sqrt hr' hrHat' h0'
  have hR : (1 - r) * |Real.log ((1 - √r) / (1 - √rHat))| ≤
      (1 - r) * |Real.log ((1 - r) / (1 - rHat))| + (1 - r) * √|r - rHat| := by
    have hsub_eq : |(1 - r) - (1 - rHat)| = |r - rHat| := by
      rw [show (1 - r) - (1 - rHat) = -(r - rHat) by ring, abs_neg]
    rw [hsub_eq] at hR_raw
    simpa only [sub_sub_cancel] using hR_raw
  have hsqrt_sum : r * √|r - rHat| + (1 - r) * √|r - rHat| = √|r - rHat| := by ring
  have hkl_sum : r * |Real.log (r / rHat)| + (1 - r) * |Real.log ((1 - r) / (1 - rHat))| ≤
      InformationTheory.binaryKLDiv r rHat + 2 * |r - rHat| := by
    rw [InformationTheory.binaryKLDiv_def]
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · have hrHat1 : rHat < 1 := lt_of_le_of_ne hrHat.2 fun h ↦ zero_ne_one (h1 h)
      have h1rHat_pos : 0 < 1 - rHat := sub_pos.mpr hrHat1
      have hnonpos : Real.log (1 / (1 - rHat)) ≥ 0 :=
        Real.log_nonneg ((one_le_div h1rHat_pos).mpr (by linarith [hrHat.1]))
      rw [zero_mul, zero_mul, zero_add, zero_add, sub_zero, one_mul, one_mul,
        abs_of_nonneg hnonpos]
      linarith [abs_nonneg (0 - rHat)]
    · rcases eq_or_lt_of_le hr.2 with rfl | hr1
      · have hrHat0 : 0 < rHat := lt_of_le_of_ne hrHat.1 fun h ↦ hr0.ne' (h0 h.symm)
        have hnonneg : 0 ≤ Real.log (1 / rHat) :=
          Real.log_nonneg ((one_le_div hrHat0).mpr hrHat.2)
        rw [sub_self, zero_mul, zero_mul, add_zero, add_zero, one_mul, one_mul,
          abs_of_nonneg hnonneg]
        linarith [abs_nonneg (1 - rHat)]
      · have hrHat0 : 0 < rHat := lt_of_le_of_ne hrHat.1 fun h ↦ hr0.ne' (h0 h.symm)
        have hrHat1 : rHat < 1 := lt_of_le_of_ne hrHat.2 fun h ↦ hr1.ne (h1 h)
        have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
        have h1rHat_pos : 0 < 1 - rHat := sub_pos.mpr hrHat1
        rcases le_total r rHat with hrrH | hrHr
        · have hA_le : Real.log (r / rHat) ≤ 0 :=
            Real.log_nonpos (div_nonneg hr.1 hrHat0.le) ((div_le_one hrHat0).mpr hrrH)
          have hB_ge : 0 ≤ Real.log ((1 - r) / (1 - rHat)) :=
            Real.log_nonneg ((one_le_div h1rHat_pos).mpr (by linarith))
          have hA_bound : -(r * Real.log (r / rHat)) ≤ rHat - r := by
            have hl : -Real.log (r / rHat) = Real.log (rHat / r) := by rw [← Real.log_inv, inv_div]
            have hle : Real.log (rHat / r) ≤ rHat / r - 1 :=
              Real.log_le_sub_one_of_pos (div_pos hrHat0 hr0)
            calc -(r * Real.log (r / rHat))
                = r * Real.log (rHat / r) := by rw [← hl]; ring
              _ ≤ r * (rHat / r - 1) := mul_le_mul_of_nonneg_left hle hr.1
              _ = rHat - r := by field_simp [hr0.ne']
          rw [abs_of_nonpos hA_le, abs_of_nonneg hB_ge, abs_of_nonpos (sub_nonpos.mpr hrrH)]
          linarith
        · have hA_ge : 0 ≤ Real.log (r / rHat) :=
            Real.log_nonneg ((one_le_div hrHat0).mpr hrHr)
          have hB_le : Real.log ((1 - r) / (1 - rHat)) ≤ 0 :=
            Real.log_nonpos (div_nonneg h1r_pos.le h1rHat_pos.le)
              ((div_le_one h1rHat_pos).mpr (by linarith))
          have hB_bound : -((1 - r) * Real.log ((1 - r) / (1 - rHat))) ≤ r - rHat := by
            have hl : -Real.log ((1 - r) / (1 - rHat)) = Real.log ((1 - rHat) / (1 - r)) := by
              rw [← Real.log_inv, inv_div]
            have hle : Real.log ((1 - rHat) / (1 - r)) ≤ (1 - rHat) / (1 - r) - 1 :=
              Real.log_le_sub_one_of_pos (div_pos h1rHat_pos h1r_pos)
            calc -((1 - r) * Real.log ((1 - r) / (1 - rHat)))
                = (1 - r) * Real.log ((1 - rHat) / (1 - r)) := by rw [← hl]; ring
              _ ≤ (1 - r) * ((1 - rHat) / (1 - r) - 1) :=
                  mul_le_mul_of_nonneg_left hle h1r_pos.le
              _ = r - rHat := by field_simp [h1r_pos.ne']; ring
          rw [abs_of_nonneg hA_ge, abs_of_nonpos hB_le, abs_of_nonneg (sub_nonneg.mpr hrHr)]
          linarith
  rw [barD_def]
  linarith

/-- Expectation bound: $\mathbb{E}[\bar{D}(r(X) \Vert \hat{r}(X))]$ is controlled explicitly by
$\mathbb{E}[D_{\mathrm{KL}}(r(X) \Vert \hat{r}(X))]$. -/
theorem integral_barD_le {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {r rHat : 𝒳 → ℝ} (hr_meas : Measurable r) (hrHat_meas : Measurable rHat)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) (hrHat_mem : ∀ x, rHat x ∈ Icc 0 1)
    (h_ac : ∀ x, (rHat x = 0 → r x = 0) ∧ (rHat x = 1 → r x = 1))
    (hkl_int : Integrable (fun ω ↦ InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω))) P) :
    ∫ ω, barD (r (X ω)) (rHat (X ω)) ∂P ≤
      (∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω)) ∂P) +
        2 * √((1 / 2 : ℝ) * ∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω)) ∂P) +
        √(√((1 / 2 : ℝ) * ∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω)) ∂P)) := by
  have hdiff_meas : Measurable (fun ω ↦ rHat (X ω) - r (X ω)) :=
    (hrHat_meas.comp hX).sub (hr_meas.comp hX)
  have habs_int : Integrable (fun ω ↦ |rHat (X ω) - r (X ω)|) P :=
    Integrable.of_bound (continuous_abs.measurable.comp hdiff_meas).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        exact ⟨by linarith [(hrHat_mem (X ω)).1, (hr_mem (X ω)).2],
          by linarith [(hrHat_mem (X ω)).2, (hr_mem (X ω)).1]⟩)
  have hsqrt_int : Integrable (fun ω ↦ √|r (X ω) - rHat (X ω)|) P :=
    Integrable.of_bound
      (Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp
        ((hr_meas.comp hX).sub (hrHat_meas.comp hX)))).aestronglyMeasurable
      1 (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
        rw [one_pow, abs_le]
        exact ⟨by linarith [(hr_mem (X ω)).1, (hrHat_mem (X ω)).2],
          by linarith [(hr_mem (X ω)).2, (hrHat_mem (X ω)).1]⟩)
  have hbar_meas : Measurable (fun ω ↦ barD (r (X ω)) (rHat (X ω))) :=
    measurable_barD.comp ((hr_meas.comp hX).prodMk (hrHat_meas.comp hX))
  have hbar_int : Integrable (fun ω ↦ barD (r (X ω)) (rHat (X ω))) P := by
    refine Integrable.mono' (hkl_int.add (integrable_const (2 : ℝ))) hbar_meas.aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (barD_nonneg (hr_mem (X ω)) _)]
    exact lem_primalConsistency5 (hr_mem (X ω)) (hrHat_mem (X ω))
      (h_ac (X ω)).1 (h_ac (X ω)).2
  have hbar_le : ∫ ω, barD (r (X ω)) (rHat (X ω)) ∂P ≤
      ∫ ω, (InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω)) +
        2 * |r (X ω) - rHat (X ω)| + √|r (X ω) - rHat (X ω)|) ∂P := by
    refine integral_mono hbar_int ?_ fun ω ↦
      barD_le_binaryKLDiv_add_sqrt (hr_mem (X ω)) (hrHat_mem (X ω)) (h_ac (X ω)).1 (h_ac (X ω)).2
    have hneg_abs : (fun ω ↦ |r (X ω) - rHat (X ω)|) = (fun ω ↦ |rHat (X ω) - r (X ω)|) :=
      funext fun ω ↦ abs_sub_comm _ _
    exact (hkl_int.add ((hneg_abs ▸ habs_int).const_mul 2)).add hsqrt_int
  have hsplit : ∫ ω, (InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω)) +
        2 * |r (X ω) - rHat (X ω)| + √|r (X ω) - rHat (X ω)|) ∂P =
      (∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω)) ∂P) +
        2 * (∫ ω, |rHat (X ω) - r (X ω)| ∂P) +
        ∫ ω, √|r (X ω) - rHat (X ω)| ∂P := by
    have hneg_abs : (fun ω ↦ |r (X ω) - rHat (X ω)|) = (fun ω ↦ |rHat (X ω) - r (X ω)|) :=
      funext fun ω ↦ abs_sub_comm _ _
    have habs' : Integrable (fun ω ↦ 2 * |r (X ω) - rHat (X ω)|) P :=
      (hneg_abs ▸ habs_int).const_mul 2
    have heq1 : ∫ ω, (InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω)) +
          2 * |r (X ω) - rHat (X ω)| + √|r (X ω) - rHat (X ω)|) ∂P =
        (∫ ω, (InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω)) +
          2 * |r (X ω) - rHat (X ω)|) ∂P) + ∫ ω, √|r (X ω) - rHat (X ω)| ∂P :=
      integral_add (hkl_int.add habs') hsqrt_int
    have heq2 : ∫ ω, (InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω)) +
          2 * |r (X ω) - rHat (X ω)|) ∂P =
        (∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω)) ∂P) +
          2 * ∫ ω, |r (X ω) - rHat (X ω)| ∂P := by
      rw [integral_add hkl_int habs', integral_const_mul]
    rw [heq1, heq2, hneg_abs]
  have hL1 := integral_abs_sub_le_sqrt_half_integral_binaryKLDiv P hX hr_meas hrHat_meas
    hr_mem hrHat_mem h_ac hkl_int
  -- Cauchy-Schwarz for `√|r - rHat|`: `(∫ √|r - rHat|)^2 ≤ ∫ |r - rHat|`.
  have hjensen_sqrt : ∫ ω, √|r (X ω) - rHat (X ω)| ∂P ≤
      √(∫ ω, |rHat (X ω) - r (X ω)| ∂P) := by
    set μ := ∫ ω, √|r (X ω) - rHat (X ω)| ∂P
    have hnn : 0 ≤ ∫ ω, (√|r (X ω) - rHat (X ω)| - μ) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsq_eq : (fun ω ↦ (√|r (X ω) - rHat (X ω)| - μ) ^ 2) =
        fun ω ↦ |rHat (X ω) - r (X ω)| - 2 * μ * √|r (X ω) - rHat (X ω)| + μ ^ 2 := by
      funext ω
      rw [sub_sq, Real.sq_sqrt (abs_nonneg _), abs_sub_comm]
      ring
    have hval : ∫ ω, (|rHat (X ω) - r (X ω)| - 2 * μ * √|r (X ω) - rHat (X ω)| + μ ^ 2) ∂P =
        (∫ ω, |rHat (X ω) - r (X ω)| ∂P) - 2 * μ * μ + μ ^ 2 := by
      have ha : ∫ ω, (|rHat (X ω) - r (X ω)| - 2 * μ * √|r (X ω) - rHat (X ω)| + μ ^ 2) ∂P =
          (∫ ω, (|rHat (X ω) - r (X ω)| - 2 * μ * √|r (X ω) - rHat (X ω)|) ∂P) +
            ∫ _, μ ^ 2 ∂P :=
        integral_add (habs_int.sub (hsqrt_int.const_mul (2 * μ))) (integrable_const (μ ^ 2))
      have hb : ∫ ω, (|rHat (X ω) - r (X ω)| - 2 * μ * √|r (X ω) - rHat (X ω)|) ∂P =
          (∫ ω, |rHat (X ω) - r (X ω)| ∂P) - 2 * μ * μ := by
        rw [integral_sub habs_int (hsqrt_int.const_mul (2 * μ)), integral_const_mul]
      rw [ha, hb, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hsq_eq, hval] at hnn
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hsqrt_le : ∫ ω, √|r (X ω) - rHat (X ω)| ∂P ≤
      √(√((1 / 2 : ℝ) * ∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat (X ω)) ∂P)) :=
    hjensen_sqrt.trans (Real.sqrt_le_sqrt hL1)
  linarith

/-- Assumption 7 (`ass:rhatKL`) gives `E[barD(r(X), r̂(X))] →^p 0`. -/
theorem tendstoInMeasure_integral_barD_of_kl {Ω Ω_r 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω_r] [MeasurableSpace 𝒳] (P : Measure Ω) [IsProbabilityMeasure P]
    (P_r : Measure Ω_r) {X : Ω → 𝒳} (hX : Measurable X) {r : 𝒳 → ℝ} (hr_meas : Measurable r)
    (hr_mem : ∀ x, r x ∈ Icc 0 1) {rHat : ℕ → Ω_r → 𝒳 → ℝ}
    (hrHat_meas : ∀ n ω_r, Measurable (rHat n ω_r))
    (hrHat_mem : ∀ n ω_r x, rHat n ω_r x ∈ Icc 0 1)
    (h_ac : ∀ n ω_r x, (rHat n ω_r x = 0 → r x = 0) ∧ (rHat n ω_r x = 1 → r x = 1))
    (hkl_int : ∀ n ω_r,
      Integrable (fun ω ↦ InformationTheory.binaryKLDiv (r (X ω)) (rHat n ω_r (X ω))) P)
    (hkl_tendsto : TendstoInMeasure P_r
      (fun n ω_r ↦ ∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat n ω_r (X ω)) ∂P)
      atTop (fun _ ↦ 0)) :
    TendstoInMeasure P_r
      (fun n ω_r ↦ ∫ ω, barD (r (X ω)) (rHat n ω_r (X ω)) ∂P) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm] at hkl_tendsto ⊢
  intro ε hε
  set u : ℝ := min (ε / 4) (min ((ε / 4) ^ 2) ((ε / 4) ^ 4))
  have hu_pos : 0 < u := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hkl_tendsto u hu_pos) (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω_r hω ↦ ?_
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
  have hbar_nn : 0 ≤ ∫ ω, barD (r (X ω)) (rHat n ω_r (X ω)) ∂P :=
    integral_nonneg fun ω ↦ barD_nonneg (hr_mem (X ω)) _
  have hkl_nn : 0 ≤ ∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat n ω_r (X ω)) ∂P :=
    integral_nonneg fun ω ↦ (mul_nonneg zero_le_two (sq_nonneg _)).trans
      (two_mul_sq_le_binaryKLDiv_of_ac (hr_mem (X ω)) (hrHat_mem n ω_r (X ω))
        (h_ac n ω_r (X ω)).1 (h_ac n ω_r (X ω)).2)
  rw [abs_of_nonneg hbar_nn] at hω
  rw [abs_of_nonneg hkl_nn]
  by_contra hlt
  push Not at hlt
  set K : ℝ := ∫ ω, InformationTheory.binaryKLDiv (r (X ω)) (rHat n ω_r (X ω)) ∂P
  have hK1 : K < ε / 4 := hlt.trans_le (min_le_left _ _)
  have hK2 : K < (ε / 4) ^ 2 := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hK3 : K < (ε / 4) ^ 4 := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsq1 : 2 * √((1 / 2 : ℝ) * K) ≤ ε / 2 := by
    have hsqrt : √((1 / 2 : ℝ) * K) ≤ ε / 4 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [hK2]⟩
    linarith
  have hsq2 : √(√((1 / 2 : ℝ) * K)) ≤ ε / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hpow : ((ε / 4) ^ 2) ^ 2 = (ε / 4) ^ 4 := by ring
    nlinarith [hK3]
  have hbd := integral_barD_le P hX hr_meas (hrHat_meas n ω_r) hr_mem (hrHat_mem n ω_r)
    (h_ac n ω_r) (hkl_int n ω_r)
  dsimp only [K] at hK1 hsq1 hsq2
  linarith

end Lemma24

end Papers.arxiv_1906_00066

