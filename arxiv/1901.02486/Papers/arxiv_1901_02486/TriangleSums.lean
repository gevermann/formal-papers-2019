/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, Rémy Sanchis,
   "Agglomeration in a preferential attachment random graph with edge-steps",
   arXiv:1901.02486 (v1), https://arxiv.org/abs/1901.02486. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1901_02486.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Combinatorial Triple Counts and Finite-Series Bounds for Triangles

This module establishes the deterministic triple partitions `T1Set` and `T2Set` and the finite
harmonic and power-law summation inequalities used in Section 4 (`\label{prop:exptriangle}`,
`clus_arxiv.tex:602–777`) of Alves–Ribeiro–Sanchis (`arXiv:1901.02486v1`).

## Main declarations

* `Triples`, `T1Set`, `T2Set`: ordered triples `1 ≤ i < j < k ≤ t` partitioned at threshold
  `t^{3α}` (`\label{eq:t1t2def}`).
* `sum_icc_inv_le_log`, `sum_ico_rpow_neg_le`, `sum_icc_rpow_neg_two_sub_le`: elementary finite
  harmonic and power-law partial-sum bounds.
* `card_T1Set_le`: deterministic upper bound `#𝒯₁(t) ≤ C t^{3α} (log t)^2` (`\label{eq:t1bound}`).
* `sum_T2Set_term0_le`, `sum_T2Set_term1a_le`, `sum_T2Set_term1b_le`, `sum_T2Set_term2_le`:
  triple-sum bounds for `\mathcal{T}_2^0`, `\mathcal{T}_2^1`, and `\mathcal{T}_2^2`
  (`\label{eq:t20bound}`, `\label{eq:t21bound}`, `\label{eq:t22bound}`).

## Source correspondence

Compiled source `clus_arxiv.tex`:
* Section 4 (`eq:t1t2def`, `eq:t1bound`, lines 602–627): `Triples`, `T1Set`, `T2Set`,
  `card_T1Set_le`.
* Section 4 (`eq:t20bound`, `eq:t21bound`, `eq:t22bound`, lines 678–772):
  `sum_T2Set_term0_le`, `sum_T2Set_term1a_le`, `sum_T2Set_term1b_le`, `sum_T2Set_term2_le`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1901_02486

/-! ### Ordered Vertex Triples and Threshold Partition (`\label{eq:t1t2def}`) -/

/-- Ordered vertex triples `(i, j, k)` with `1 ≤ i < j < k ≤ t`. -/
noncomputable def Triples (t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t)).filter fun x ↦
    x.1 < x.2.1 ∧ x.2.1 < x.2.2

/-- Early-vertex triples `1 ≤ i < j < k ≤ t` with `i * j * k ≤ t ^ (3 * alpha p)`
(`\label{eq:t1t2def}`). -/
noncomputable def T1Set (p : ℝ) (t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Triples t).filter fun x ↦
    (x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ) ≤ (t : ℝ) ^ (3 * alpha p)

/-- Late-vertex triples `1 ≤ i < j < k ≤ t` with `t ^ (3 * alpha p) < i * j * k`
(`\label{eq:t1t2def}`). -/
noncomputable def T2Set (p : ℝ) (t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Triples t).filter fun x ↦
    (t : ℝ) ^ (3 * alpha p) < (x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)

theorem triples_def (t : ℕ) :
    Triples t = ((Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t)).filter fun x ↦
      x.1 < x.2.1 ∧ x.2.1 < x.2.2 := by
  simp [Triples]

theorem t1Set_def (p : ℝ) (t : ℕ) :
    T1Set p t = (Triples t).filter fun x ↦
      (x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ) ≤ (t : ℝ) ^ (3 * alpha p) := by
  simp [T1Set]

theorem t2Set_def (p : ℝ) (t : ℕ) :
    T2Set p t = (Triples t).filter fun x ↦
      (t : ℝ) ^ (3 * alpha p) < (x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ) := by
  simp [T2Set]

/-! ### Elementary Power-Law and Harmonic Finite-Sum Bounds -/

/-- Concavity step inequality `q * b ^ (q - 1) * (b - a) ≤ b ^ q - a ^ q` for `0 < q < 1` and
`0 < a < b`. -/
private lemma rpow_step_concave {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hab : a < b) :
    q * b ^ (q - 1) * (b - a) ≤ b ^ q - a ^ q := by
  have hb : 0 < b := ha.trans hab
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have ham := Real.geom_mean_le_arith_mean2_weighted hq0.le h1q.le
    (div_nonneg ha.le hb.le) zero_le_one (add_sub_cancel q 1)
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow ha.le hb.le] at ham
  have hmul := mul_le_mul_of_nonneg_right ham (Real.rpow_pos_of_pos hb q).le
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hb q).ne'] at hmul
  have hb_eq : b ^ q = b * b ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by ring]
    rw [Real.rpow_add hb, Real.rpow_one]
  have hrhs : (q * (a / b) + (1 - q)) * b ^ q = b ^ q - q * b ^ (q - 1) * (b - a) := by
    calc (q * (a / b) + (1 - q)) * b ^ q
        = q * ((a / b * b) * b ^ (q - 1)) + (1 - q) * (b * b ^ (q - 1)) := by
          rw [add_mul, hb_eq]; ring
      _ = q * a * b ^ (q - 1) + (1 - q) * b * b ^ (q - 1) := by
          rw [div_mul_cancel₀ _ hb.ne']; ring
      _ = b * b ^ (q - 1) - q * b ^ (q - 1) * (b - a) := by ring
      _ = b ^ q - q * b ^ (q - 1) * (b - a) := by rw [← hb_eq]
  linarith

/-- Negative-exponent step inequality `q * b ^ (-q - 1) * (b - a) ≤ a ^ (-q) - b ^ (-q)` for
`0 < q < 1` and `0 < a < b`. -/
private lemma rpow_step_neg {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hab : a < b) :
    q * b ^ (-q - 1) * (b - a) ≤ a ^ (-q) - b ^ (-q) := by
  have hb : 0 < b := ha.trans hab
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have ham := Real.geom_mean_le_arith_mean2_weighted hq0.le h1q.le
    (div_nonneg ha.le hb.le) zero_le_one (add_sub_cancel q 1)
  rw [Real.one_rpow, mul_one, mul_one] at ham
  have hstep1 : q * (1 - a / b) ≤ 1 - (a / b) ^ q := by linarith
  have hab_le1 : (a / b) ^ q ≤ 1 :=
    Real.rpow_le_one (div_nonneg ha.le hb.le) ((div_le_one hb).mpr hab.le) hq0.le
  have hba_ge1 : 1 ≤ (b / a) ^ q :=
    Real.one_le_rpow ((one_le_div ha).mpr hab.le) hq0.le
  have hprod : (a / b) ^ q * (b / a) ^ q = 1 := by
    rw [← Real.mul_rpow (div_nonneg ha.le hb.le) (div_nonneg hb.le ha.le)]
    have h1 : (a / b) * (b / a) = 1 := by field_simp [ha.ne', hb.ne']
    rw [h1, Real.one_rpow]
  have hstep2 : 1 - (a / b) ^ q ≤ (b / a) ^ q - 1 := by
    have hfac : 1 - (a / b) ^ q = (a / b) ^ q * ((b / a) ^ q - 1) := by linarith
    rw [hfac]
    exact mul_le_of_le_one_left (by linarith) hab_le1
  have hmul := mul_le_mul_of_nonneg_right (hstep1.trans hstep2) (Real.rpow_pos_of_pos hb (-q)).le
  rw [Real.div_rpow hb.le ha.le, Real.rpow_neg hb.le] at hmul
  rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le]
  have hb_eq : b ^ (-q - 1) = (b ^ q)⁻¹ * b⁻¹ := by
    rw [show (-q - 1 : ℝ) = -q + -1 by ring, Real.rpow_add hb, Real.rpow_neg hb.le,
      Real.rpow_neg_one]
  have hlhs : q * (1 - a / b) * (b ^ q)⁻¹ = q * b ^ (-q - 1) * (b - a) := by
    rw [hb_eq]
    field_simp [hb.ne']
  have hrhs : (b ^ q / a ^ q - 1) * (b ^ q)⁻¹ = (a ^ q)⁻¹ - (b ^ q)⁻¹ := by
    have hbq_ne : b ^ q ≠ 0 := (Real.rpow_pos_of_pos hb q).ne'
    field_simp [hbq_ne]
  linarith

/-- Harmonic partial sum bound `∑ k ∈ Finset.Icc 1 t, (k : ℝ) ^ (-1 : ℝ) ≤ (1 + 2 / Real.log 2) *
Real.log (t : ℝ)` for `2 ≤ t`. -/
lemma sum_icc_inv_le_log {t : ℕ} (ht : 2 ≤ t) :
    ∑ k ∈ Finset.Icc 1 t, (k : ℝ) ^ (-1 : ℝ) ≤ (1 + 2 / Real.log 2) * Real.log (t : ℝ) := by
  have ht1 : 1 ≤ t := by omega
  have hico : ∑ k ∈ Finset.Ico 1 t, (1 : ℝ) / (k : ℝ) ≤ Real.log (t : ℝ) + 1 := by
    induction ht1 with
    | refl => simp
    | @step m hm ih =>
      rw [Finset.sum_Ico_succ_top hm]
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      push_cast
      by_cases hm_eq : m = 1
      · subst hm_eq; norm_num
        exact Real.log_nonneg (by norm_num)
      · have hm2_nat : 2 ≤ m := by omega
        have hm2 : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm2_nat
        have hsub : (0 : ℝ) < (m : ℝ) - 1 := by linarith
        have hlog1 : 1 / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log ((m : ℝ) - 1) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hsub hm0)
          rw [Real.log_div hsub.ne' hm0.ne'] at h
          have : 1 - ((m : ℝ) - 1) / (m : ℝ) = 1 / (m : ℝ) := by field_simp; ring
          linarith
        have hlog2 : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) :=
          Real.log_le_log hm0 (by linarith)
        have hstrong : ∀ r : ℕ, 2 ≤ r →
            ∑ k ∈ Finset.Ico 1 r, (1 : ℝ) / (k : ℝ) ≤ Real.log ((r : ℝ) - 1) + 1 := by
          intro r hr
          induction hr with
          | refl => simp; norm_num
          | @step q hq ihq =>
            have hq1 : 1 ≤ q := Nat.le_of_succ_le hq
            rw [Finset.sum_Ico_succ_top hq1]
            have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
            have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq
            have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
            have hd : 1 / (q : ℝ) ≤ Real.log (q : ℝ) - Real.log ((q : ℝ) - 1) := by
              have h := Real.log_le_sub_one_of_pos (div_pos hqm1 hq0)
              rw [Real.log_div hqm1.ne' hq0.ne'] at h
              have : 1 - ((q : ℝ) - 1) / (q : ℝ) = 1 / (q : ℝ) := by field_simp; ring
              linarith
            push_cast at ihq ⊢
            have : (q : ℝ) + 1 - 1 = (q : ℝ) := by ring
            rw [this]
            linarith
        linarith [hstrong m hm2_nat]
  have hsplit : Finset.Icc 1 t = insert t (Finset.Ico 1 t) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have ht_not : t ∉ Finset.Ico 1 t := by simp
  have ht_inv_le : (t : ℝ) ^ (-1 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg_one, inv_le_one_iff₀]
    exact Or.inr (Nat.one_le_cast.mpr (by omega))
  have hsum_le : ∑ k ∈ Finset.Icc 1 t, (k : ℝ) ^ (-1 : ℝ) ≤ Real.log (t : ℝ) + 2 := by
    rw [hsplit, Finset.sum_insert ht_not]
    have hcongr : ∑ k ∈ Finset.Ico 1 t, (k : ℝ) ^ (-1 : ℝ) =
        ∑ k ∈ Finset.Ico 1 t, (1 : ℝ) / (k : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.rpow_neg_one, one_div]
    linarith [hcongr ▸ hico]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogt : Real.log 2 ≤ Real.log (t : ℝ) :=
    Real.log_le_log zero_lt_two (Nat.cast_le.mpr ht)
  have h2_le : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (t : ℝ) := by
    calc (2 : ℝ) = (2 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
      _ ≤ (2 / Real.log 2) * Real.log (t : ℝ) :=
          mul_le_mul_of_nonneg_left hlogt (by positivity)
  linarith [show (1 + 2 / Real.log 2) * Real.log (t : ℝ) =
    Real.log (t : ℝ) + (2 / Real.log 2) * Real.log (t : ℝ) by ring]

/-- Increasing power-law partial sum bound `∑ s ∈ Finset.Ico 1 t, (s : ℝ) ^ (-p) ≤
(1 + 1 / (1 - p)) * (t : ℝ) ^ (1 - p)` for `0 < p < 1` and `1 ≤ t`. -/
lemma sum_ico_rpow_neg_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Ico 1 t, (s : ℝ) ^ (-p) ≤ (1 + 1 / (1 - p)) * (t : ℝ) ^ (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1p_lt1 : 1 - p < 1 := by linarith
  have hico2 : ∀ m : ℕ, 2 ≤ m →
      ∑ s ∈ Finset.Ico 2 m, (s : ℝ) ^ (-p) ≤
        (1 / (1 - p)) * (((m : ℝ) - 1) ^ (1 - p) - 1) := by
    intro m hm
    induction hm with
    | refl => simp; norm_num
    | @step k hk ih =>
      have hk2 : 2 ≤ k := hk
      rw [Finset.sum_Ico_succ_top hk2]
      have hk_real : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk2
      have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hstep := rpow_step_concave h1p h1p_lt1 hkm1 (by linarith : (k : ℝ) - 1 < (k : ℝ))
      rw [show (1 - p) - 1 = -p by ring, sub_sub_cancel, mul_one] at hstep
      have hdiv : (k : ℝ) ^ (-p) ≤
          (1 / (1 - p)) * ((k : ℝ) ^ (1 - p) - ((k : ℝ) - 1) ^ (1 - p)) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ h1p]
        linarith
      push_cast at ih ⊢
      have : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
      rw [this]
      linarith
  rcases Nat.eq_or_lt_of_le ht with rfl | ht2
  · simp only [Finset.Ico_self, Finset.sum_empty, Nat.cast_one, Real.one_rpow, mul_one]
    positivity
  · have hsplit : Finset.Ico 1 t = insert 1 (Finset.Ico 2 t) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h1_not : (1 : ℕ) ∉ Finset.Ico 2 t := by simp
    rw [hsplit, Finset.sum_insert h1_not, Nat.cast_one, Real.one_rpow]
    have ht_ge1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
    have h1_le : (1 : ℝ) ≤ (t : ℝ) ^ (1 - p) := Real.one_le_rpow ht_ge1 h1p.le
    have htm1_le : ((t : ℝ) - 1) ^ (1 - p) - 1 ≤ (t : ℝ) ^ (1 - p) := by
      have : ((t : ℝ) - 1) ^ (1 - p) ≤ (t : ℝ) ^ (1 - p) :=
        Real.rpow_le_rpow (by linarith) (by linarith) h1p.le
      linarith
    have h2_bound := (hico2 t ht2).trans
      (mul_le_mul_of_nonneg_left htm1_le (by positivity))
    linarith [show (1 + 1 / (1 - p)) * (t : ℝ) ^ (1 - p) =
      (t : ℝ) ^ (1 - p) + (1 / (1 - p)) * (t : ℝ) ^ (1 - p) by ring]

/-- Tail power-law sum bound `∑ k ∈ Finset.Icc k₀ t, (k : ℝ) ^ (-(2 - p)) ≤
(1 + 1 / (1 - p)) * (k₀ : ℝ) ^ (-(1 - p))` for `0 < p < 1` and `1 ≤ k₀`. -/
lemma sum_icc_rpow_neg_two_sub_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (t : ℕ) :
    ∑ k ∈ Finset.Icc k₀ t, (k : ℝ) ^ (-(2 - p)) ≤
      (1 + 1 / (1 - p)) * (k₀ : ℝ) ^ (-(1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1p_lt1 : 1 - p < 1 := by linarith
  by_cases hkt : t < k₀
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hkt_le : k₀ ≤ t := by omega
    have htail : ∀ m : ℕ, k₀ ≤ m →
        ∑ k ∈ Finset.Icc (k₀ + 1) m, (k : ℝ) ^ (-(2 - p)) ≤
          (1 / (1 - p)) * ((k₀ : ℝ) ^ (-(1 - p)) - (m : ℝ) ^ (-(1 - p))) := by
      intro m hm
      induction hm with
      | refl =>
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        simp
      | @step r hr ih =>
        have hkr : k₀ ≤ r := hr
        have hsplit_r : Finset.Icc (k₀ + 1) (r + 1) = insert (r + 1) (Finset.Icc (k₀ + 1) r) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hr_not : r + 1 ∉ Finset.Icc (k₀ + 1) r := by simp
        rw [hsplit_r, Finset.sum_insert hr_not]
        have hr1 : 1 ≤ r := hk₀.trans hkr
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
        have hstep := rpow_step_neg h1p h1p_lt1 hr_pos (by linarith : (r : ℝ) < (r : ℝ) + 1)
        rw [show -(1 - p) - 1 = -(2 - p) by ring, add_sub_cancel_left, mul_one] at hstep
        have hdiv : ((r : ℝ) + 1) ^ (-(2 - p)) ≤
            (1 / (1 - p)) * ((r : ℝ) ^ (-(1 - p)) - ((r : ℝ) + 1) ^ (-(1 - p))) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ h1p]
          linarith
        push_cast at ih ⊢
        linarith
    have hsplit : Finset.Icc k₀ t = insert k₀ (Finset.Icc (k₀ + 1) t) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hk₀_not : k₀ ∉ Finset.Icc (k₀ + 1) t := by simp
    rw [hsplit, Finset.sum_insert hk₀_not]
    have hk₀_le : (k₀ : ℝ) ^ (-(2 - p)) ≤ (k₀ : ℝ) ^ (-(1 - p)) :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk₀) (by linarith)
    have ht_nonneg : 0 ≤ (t : ℝ) ^ (-(1 - p)) := Real.rpow_nonneg (Nat.cast_nonneg t) _
    have hdiff : (k₀ : ℝ) ^ (-(1 - p)) - (t : ℝ) ^ (-(1 - p)) ≤ (k₀ : ℝ) ^ (-(1 - p)) := by
      linarith
    have htail_bound := (htail t hkt_le).trans
      (mul_le_mul_of_nonneg_left hdiff (by positivity))
    linarith [show (1 + 1 / (1 - p)) * (k₀ : ℝ) ^ (-(1 - p)) =
      (k₀ : ℝ) ^ (-(1 - p)) + (1 / (1 - p)) * (k₀ : ℝ) ^ (-(1 - p)) by ring]

/-! ### Deterministic Bound on `#𝒯₁(t)` (`\label{eq:t1bound}`) -/

/-- Deterministic bound `#(T1Set p t) ≤ (1 + 2 / Real.log 2) ^ 2 * t ^ (3 * alpha p) *
(Real.log t) ^ 2` for `2 ≤ t` (`\label{eq:t1bound}`, `clus_arxiv.tex:620–627`). -/
theorem card_T1Set_le (p : ℝ) {t : ℕ} (ht : 2 ≤ t) :
    ((T1Set p t).card : ℝ) ≤
      (1 + 2 / Real.log 2) ^ 2 * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 2 := by
  let B : ℝ := (t : ℝ) ^ (3 * alpha p)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos ht_pos _
  let Dom : Finset (Σ _i : ℕ, Σ _j : ℕ, ℕ) :=
    (Finset.Icc 1 t).sigma fun i ↦
      (Finset.Icc 1 t).sigma fun j ↦
        Finset.Icc 1 (Nat.floor (B / ((i : ℝ) * (j : ℝ))))
  let embed : ℕ × ℕ × ℕ → Σ _i : ℕ, Σ _j : ℕ, ℕ := fun x ↦ ⟨x.1, ⟨x.2.1, x.2.2⟩⟩
  have hinj : Set.InjOn embed (T1Set p t) := by
    intro x _ y _ hxy
    cases x with | mk x1 x2 =>
    cases x2 with | mk x2 x3 =>
    cases y with | mk y1 y2 =>
    cases y2 with | mk y2 y3 =>
    simp only [embed, Sigma.mk.injEq, heq_eq_eq] at hxy
    rcases hxy with ⟨rfl, rfl, rfl⟩
    rfl
  have hmaps : Set.MapsTo embed (T1Set p t) Dom := by
    intro x hx
    simp only [T1Set, Triples, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hx
    rcases hx with ⟨⟨⟨hi, hj, hk⟩, _, _⟩, hprod⟩
    have hi_pos : (0 : ℝ) < x.1 := Nat.cast_pos.mpr hi.1
    have hj_pos : (0 : ℝ) < x.2.1 := Nat.cast_pos.mpr hj.1
    have hk_le : (x.2.2 : ℝ) ≤ B / ((x.1 : ℝ) * (x.2.1 : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hi_pos hj_pos)]
      linarith [show (x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ) =
        (x.2.2 : ℝ) * ((x.1 : ℝ) * (x.2.1 : ℝ)) by ring]
    simp only [Dom, embed, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc]
    exact ⟨hi, hj, hk.1, Nat.le_floor hk_le⟩
  have hcard_nat : (T1Set p t).card ≤ Dom.card :=
    Finset.card_le_card_of_injOn embed hmaps hinj
  have hdom_card : (Dom.card : ℝ) =
      ∑ i ∈ Finset.Icc 1 t, ∑ j ∈ Finset.Icc 1 t,
        ((Nat.floor (B / ((i : ℝ) * (j : ℝ))) : ℕ) : ℝ) := by
    simp only [Dom, Finset.card_sigma, Nat.cast_sum, Nat.card_Icc, add_tsub_cancel_right]
  have hsum_le : (Dom.card : ℝ) ≤
      B * (∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-1 : ℝ)) ^ 2 := by
    rw [hdom_card]
    calc ∑ i ∈ Finset.Icc 1 t, ∑ j ∈ Finset.Icc 1 t,
          ((Nat.floor (B / ((i : ℝ) * (j : ℝ))) : ℕ) : ℝ)
        ≤ ∑ i ∈ Finset.Icc 1 t, ∑ j ∈ Finset.Icc 1 t, B / ((i : ℝ) * (j : ℝ)) := by
          refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
          have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1
          have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
          exact Nat.floor_le (by positivity)
      _ = B * (∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-1 : ℝ)) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.rpow_neg_one, Real.rpow_neg_one]
          ring
  have hharm := sum_icc_inv_le_log ht
  have hharm_nonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-1 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg i) _
  have hsq_le : (∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-1 : ℝ)) ^ 2 ≤
      ((1 + 2 / Real.log 2) * Real.log (t : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hharm_nonneg hharm 2
  calc ((T1Set p t).card : ℝ) ≤ (Dom.card : ℝ) := Nat.cast_le.mpr hcard_nat
    _ ≤ B * ((1 + 2 / Real.log 2) * Real.log (t : ℝ)) ^ 2 :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hsq_le hB_pos.le)
    _ = (1 + 2 / Real.log 2) ^ 2 * B * (Real.log (t : ℝ)) ^ 2 := by ring

/-! ### Triple-Sum Bounds over `T2Set p t` (`\label{eq:t20bound}`, `\label{eq:t21bound}`,
`\label{eq:t22bound}`) -/

/-- Triple sum bound for `\mathcal{T}_2^0` (`\label{eq:t20bound}`, `clus_arxiv.tex:678–696`):
`∑ x ∈ T2Set p t, (x.1 * x.2.1 * x.2.2) ^ (-(2 - p)) ≤
(1 + 1 / (1 - p)) * (1 + 2 / Real.log 2) ^ 2 * t ^ (-3 * alpha p * (1 - p)) * (Real.log t) ^ 2`. -/
theorem sum_T2Set_term0_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t) :
    ∑ x ∈ T2Set p t, ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (-(2 - p)) ≤
      (1 + 1 / (1 - p)) * (1 + 2 / Real.log 2) ^ 2 *
        (t : ℝ) ^ (-3 * alpha p * (1 - p)) * (Real.log (t : ℝ)) ^ 2 := by
  let B : ℝ := (t : ℝ) ^ (3 * alpha p)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos ht_pos _
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let k₀ : ℕ → ℕ → ℕ := fun i j ↦ max 1 (Nat.floor (B / ((i : ℝ) * (j : ℝ))) + 1)
  let Dom : Finset (Σ _i : ℕ, Σ _j : ℕ, ℕ) :=
    (Finset.Icc 1 t).sigma fun i ↦
      (Finset.Icc 1 t).sigma fun j ↦
        Finset.Icc (k₀ i j) t
  let embed : ℕ × ℕ × ℕ → Σ _i : ℕ, Σ _j : ℕ, ℕ := fun x ↦ ⟨x.1, ⟨x.2.1, x.2.2⟩⟩
  have hinj : Set.InjOn embed (T2Set p t) := by
    intro x _ y _ hxy
    cases x with | mk x1 x2 =>
    cases x2 with | mk x2 x3 =>
    cases y with | mk y1 y2 =>
    cases y2 with | mk y2 y3 =>
    simp only [embed, Sigma.mk.injEq, heq_eq_eq] at hxy
    rcases hxy with ⟨rfl, rfl, rfl⟩
    rfl
  have hmaps : Set.MapsTo embed (T2Set p t) Dom := by
    intro x hx
    simp only [T2Set, Triples, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hx
    rcases hx with ⟨⟨⟨hi, hj, hk⟩, _, _⟩, hprod⟩
    have hi_pos : (0 : ℝ) < x.1 := Nat.cast_pos.mpr hi.1
    have hj_pos : (0 : ℝ) < x.2.1 := Nat.cast_pos.mpr hj.1
    have hk_gt : B / ((x.1 : ℝ) * (x.2.1 : ℝ)) < (x.2.2 : ℝ) := by
      rw [div_lt_iff₀ (mul_pos hi_pos hj_pos)]
      linarith [show (x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ) =
        (x.2.2 : ℝ) * ((x.1 : ℝ) * (x.2.1 : ℝ)) by ring]
    have hk_ge : k₀ x.1 x.2.1 ≤ x.2.2 := by
      dsimp [k₀]
      refine max_le hk.1 ?_
      have hfloor_lt : Nat.floor (B / ((x.1 : ℝ) * (x.2.1 : ℝ))) < x.2.2 :=
        (Nat.floor_lt (by positivity)).mpr hk_gt
      omega
    simp only [Dom, embed, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc]
    exact ⟨hi, hj, hk_ge, hk.2⟩
  let g : (Σ _i : ℕ, Σ _j : ℕ, ℕ) → ℝ := fun z ↦
    ((z.1 : ℝ) * (z.2.1 : ℝ) * (z.2.2 : ℝ)) ^ (-(2 - p))
  have hsum_dom : ∑ x ∈ T2Set p t, ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (-(2 - p)) ≤
      ∑ z ∈ Dom, g z :=
    Finset.sum_le_sum_of_injOn embed hinj (Finset.image_subset_iff.mpr hmaps) (fun _ _ ↦ le_rfl)
      (fun z _ _ ↦ Real.rpow_nonneg (by positivity) _)
  have hdom_eq : ∑ z ∈ Dom, g z =
      ∑ i ∈ Finset.Icc 1 t, ∑ j ∈ Finset.Icc 1 t,
        (i : ℝ) ^ (-(2 - p)) * (j : ℝ) ^ (-(2 - p)) *
          ∑ k ∈ Finset.Icc (k₀ i j) t, (k : ℝ) ^ (-(2 - p)) := by
    simp only [Dom, g, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  have hinner : ∀ i ∈ Finset.Icc 1 t, ∀ j ∈ Finset.Icc 1 t,
      (i : ℝ) ^ (-(2 - p)) * (j : ℝ) ^ (-(2 - p)) *
        ∑ k ∈ Finset.Icc (k₀ i j) t, (k : ℝ) ^ (-(2 - p)) ≤
      (1 + 1 / (1 - p)) * (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
        (i : ℝ) ^ (-1 : ℝ) * (j : ℝ) ^ (-1 : ℝ) := by
    intro i hi j hj
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
    have hk₀1 : 1 ≤ k₀ i j := le_max_left 1 _
    have hk₀_gt : B / ((i : ℝ) * (j : ℝ)) < (k₀ i j : ℝ) := by
      have h1 : B / ((i : ℝ) * (j : ℝ)) < (Nat.floor (B / ((i : ℝ) * (j : ℝ))) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 : ((Nat.floor (B / ((i : ℝ) * (j : ℝ))) + 1 : ℕ) : ℝ) ≤ (k₀ i j : ℝ) :=
        Nat.cast_le.mpr (le_max_right 1 _)
      push_cast at h2
      linarith
    have hk₀_pow : (k₀ i j : ℝ) ^ (-(1 - p)) ≤ (B / ((i : ℝ) * (j : ℝ))) ^ (-(1 - p)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hk₀_gt.le (by linarith)
    have hk₀_eq : (B / ((i : ℝ) * (j : ℝ))) ^ (-(1 - p)) =
        (t : ℝ) ^ (-3 * alpha p * (1 - p)) * (i : ℝ) ^ (1 - p) * (j : ℝ) ^ (1 - p) := by
      rw [Real.div_rpow hB_pos.le (by positivity), Real.mul_rpow hi_pos.le hj_pos.le,
        div_eq_mul_inv, mul_inv, ← Real.rpow_neg hi_pos.le, ← Real.rpow_neg hj_pos.le]
      dsimp [B]
      rw [← Real.rpow_mul ht_pos.le]
      ring
    have htail := (sum_icc_rpow_neg_two_sub_le hp0 hp1 hk₀1 t).trans
      (mul_le_mul_of_nonneg_left (hk₀_pow.trans_eq hk₀_eq) (by positivity))
    calc (i : ℝ) ^ (-(2 - p)) * (j : ℝ) ^ (-(2 - p)) *
          ∑ k ∈ Finset.Icc (k₀ i j) t, (k : ℝ) ^ (-(2 - p))
        ≤ (i : ℝ) ^ (-(2 - p)) * (j : ℝ) ^ (-(2 - p)) *
            ((1 + 1 / (1 - p)) * (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
              (i : ℝ) ^ (1 - p) * (j : ℝ) ^ (1 - p)) :=
          mul_le_mul_of_nonneg_left (htail.trans_eq (by ring)) (by positivity)
      _ = (1 + 1 / (1 - p)) * (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
            ((i : ℝ) ^ (-(2 - p)) * (i : ℝ) ^ (1 - p)) *
            ((j : ℝ) ^ (-(2 - p)) * (j : ℝ) ^ (1 - p)) := by ring
      _ = (1 + 1 / (1 - p)) * (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
            (i : ℝ) ^ (-1 : ℝ) * (j : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hi_pos, ← Real.rpow_add hj_pos]
          norm_num
  have hharm := sum_icc_inv_le_log ht
  have hharm_nonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-1 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg i) _
  have hsq_le : (∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-1 : ℝ)) ^ 2 ≤
      ((1 + 2 / Real.log 2) * Real.log (t : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hharm_nonneg hharm 2
  calc ∑ x ∈ T2Set p t, ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (-(2 - p))
      ≤ ∑ i ∈ Finset.Icc 1 t, ∑ j ∈ Finset.Icc 1 t,
          (i : ℝ) ^ (-(2 - p)) * (j : ℝ) ^ (-(2 - p)) *
            ∑ k ∈ Finset.Icc (k₀ i j) t, (k : ℝ) ^ (-(2 - p)) := hdom_eq ▸ hsum_dom
    _ ≤ ∑ i ∈ Finset.Icc 1 t, ∑ j ∈ Finset.Icc 1 t,
          (1 + 1 / (1 - p)) * (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
            (i : ℝ) ^ (-1 : ℝ) * (j : ℝ) ^ (-1 : ℝ) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hinner i hi j hj
    _ = (1 + 1 / (1 - p)) * (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
          (∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-1 : ℝ)) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ (1 + 1 / (1 - p)) * (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
          ((1 + 2 / Real.log 2) * Real.log (t : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = (1 + 1 / (1 - p)) * (1 + 2 / Real.log 2) ^ 2 *
          (t : ℝ) ^ (-3 * alpha p * (1 - p)) * (Real.log (t : ℝ)) ^ 2 := by ring

/-- Helper: `∑ k ∈ Finset.Icc 1 t, (k : ℝ) ^ (-p) ≤ (2 + 1 / (1 - p)) * (t : ℝ) ^ (1 - p)`
for `0 < p < 1` and `2 ≤ t`. -/
private lemma sum_icc_rpow_neg_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t) :
    ∑ k ∈ Finset.Icc 1 t, (k : ℝ) ^ (-p) ≤ (2 + 1 / (1 - p)) * (t : ℝ) ^ (1 - p) := by
  have hsplit : Finset.Icc 1 t = insert t (Finset.Ico 1 t) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have ht_not : t ∉ Finset.Ico 1 t := by simp
  have ht_le : (t : ℝ) ^ (-p) ≤ (t : ℝ) ^ (1 - p) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by linarith)
  rw [hsplit, Finset.sum_insert ht_not]
  have hico := sum_ico_rpow_neg_le hp0 hp1 (by omega : 1 ≤ t)
  linarith [show (2 + 1 / (1 - p)) * (t : ℝ) ^ (1 - p) =
    (t : ℝ) ^ (1 - p) + (1 + 1 / (1 - p)) * (t : ℝ) ^ (1 - p) by ring]

/-- Triple sum bound for `\mathcal{T}_2^1`, first term (`\label{eq:t21bound}`,
`clus_arxiv.tex:734–740`):
`∑ x ∈ T2Set p t, (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-1 : ℝ)`. -/
theorem sum_T2Set_term1a_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t) :
    ∑ x ∈ T2Set p t,
        (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-1 : ℝ) ≤
      (1 + 2 / Real.log 2) ^ 2 * (2 + 1 / (1 - p)) *
        (t : ℝ) ^ (-3 * alpha p * (1 - p)) * (t : ℝ) ^ (1 - p) * (Real.log (t : ℝ)) ^ 2 := by
  let B : ℝ := (t : ℝ) ^ (3 * alpha p)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos ht_pos _
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hsub : T2Set p t ⊆ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) := by
    intro x hx
    simp only [T2Set, Triples, Finset.mem_filter] at hx
    exact hx.1.1
  have hpt : ∀ x ∈ T2Set p t,
      (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-1 : ℝ) ≤
        (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
          (x.1 : ℝ) ^ (-1 : ℝ) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-p) := by
    intro x hx
    simp only [T2Set, Triples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨⟨hi, hj, hk⟩, _, _⟩, hprod⟩
    have hi_pos : (0 : ℝ) < x.1 := Nat.cast_pos.mpr hi.1
    have hj_pos : (0 : ℝ) < x.2.1 := Nat.cast_pos.mpr hj.1
    have hk_pos : (0 : ℝ) < x.2.2 := Nat.cast_pos.mpr hk.1
    have h1_le : (1 : ℝ) ≤ (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
        ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (1 - p) := by
      have hpow : B ^ (1 - p) ≤ ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (1 - p) :=
        Real.rpow_le_rpow hB_pos.le hprod.le h1p.le
      have hinv : B ^ (-(1 - p)) * B ^ (1 - p) = 1 := by
        rw [← Real.rpow_add hB_pos, neg_add_cancel, Real.rpow_zero]
      have hB_eq : B ^ (-(1 - p)) = (t : ℝ) ^ (-3 * alpha p * (1 - p)) := by
        dsimp [B]; rw [← Real.rpow_mul ht_pos.le]; ring
      calc (1 : ℝ) = B ^ (-(1 - p)) * B ^ (1 - p) := hinv.symm
        _ ≤ B ^ (-(1 - p)) * ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (1 - p) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hB_pos.le _)
        _ = (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
              ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (1 - p) := by rw [hB_eq]
    calc (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-1 : ℝ)
        ≤ ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-1 : ℝ)) *
            ((t : ℝ) ^ (-3 * alpha p * (1 - p)) *
              ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (1 - p)) :=
          le_mul_of_one_le_right (by positivity) h1_le
      _ = (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
            ((x.1 : ℝ) ^ (-(2 - p)) * (x.1 : ℝ) ^ (1 - p)) *
            ((x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (1 - p)) *
            ((x.2.2 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (1 - p)) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
          ring
      _ = (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
            (x.1 : ℝ) ^ (-1 : ℝ) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-p) := by
          rw [← Real.rpow_add hi_pos, ← Real.rpow_add hj_pos, ← Real.rpow_add hk_pos]
          ring_nf
  have hharm := sum_icc_inv_le_log ht
  have hharm_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-1 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg i) _
  have hpow_k := sum_icc_rpow_neg_le hp0 hp1 ht
  have hpow_k_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 t, (k : ℝ) ^ (-p) :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
  calc ∑ x ∈ T2Set p t,
        (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-1 : ℝ)
      ≤ ∑ x ∈ T2Set p t, (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
          (x.1 : ℝ) ^ (-1 : ℝ) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-p) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ x ∈ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t),
          (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
            (x.1 : ℝ) ^ (-1 : ℝ) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-p) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
          (∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-1 : ℝ)) *
          (∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ (-1 : ℝ)) *
          (∑ k ∈ Finset.Icc 1 t, (k : ℝ) ^ (-p)) := by
        rw [Finset.sum_product]
        simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
          ((1 + 2 / Real.log 2) * Real.log (t : ℝ)) *
          ((1 + 2 / Real.log 2) * Real.log (t : ℝ)) *
          ((2 + 1 / (1 - p)) * (t : ℝ) ^ (1 - p)) := by
        refine mul_le_mul ?_ hpow_k hpow_k_nn (by positivity)
        refine mul_le_mul ?_ hharm hharm_nn (by positivity)
        exact mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = (1 + 2 / Real.log 2) ^ 2 * (2 + 1 / (1 - p)) *
          (t : ℝ) ^ (-3 * alpha p * (1 - p)) * (t : ℝ) ^ (1 - p) * (Real.log (t : ℝ)) ^ 2 := by ring

/-- Triple sum bound for `\mathcal{T}_2^1`, second term (`\label{eq:t21bound}`,
`clus_arxiv.tex:734–740`):
`∑ x ∈ T2Set p t, (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-(2 - p))`. -/
theorem sum_T2Set_term1b_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t) :
    ∑ x ∈ T2Set p t,
        (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-(2 - p)) ≤
      (1 + 2 / Real.log 2) ^ 2 * (2 + 1 / (1 - p)) *
        (t : ℝ) ^ (-3 * alpha p * (1 - p)) * (t : ℝ) ^ (1 - p) * (Real.log (t : ℝ)) ^ 2 := by
  let B : ℝ := (t : ℝ) ^ (3 * alpha p)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos ht_pos _
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hsub : T2Set p t ⊆ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) := by
    intro x hx
    simp only [T2Set, Triples, Finset.mem_filter] at hx
    exact hx.1.1
  have hpt : ∀ x ∈ T2Set p t,
      (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-(2 - p)) ≤
        (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
          (x.1 : ℝ) ^ (-1 : ℝ) * (x.2.1 : ℝ) ^ (-p) * (x.2.2 : ℝ) ^ (-1 : ℝ) := by
    intro x hx
    simp only [T2Set, Triples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨⟨hi, hj, hk⟩, _, _⟩, hprod⟩
    have hi_pos : (0 : ℝ) < x.1 := Nat.cast_pos.mpr hi.1
    have hj_pos : (0 : ℝ) < x.2.1 := Nat.cast_pos.mpr hj.1
    have hk_pos : (0 : ℝ) < x.2.2 := Nat.cast_pos.mpr hk.1
    have h1_le : (1 : ℝ) ≤ (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
        ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (1 - p) := by
      have hpow : B ^ (1 - p) ≤ ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (1 - p) :=
        Real.rpow_le_rpow hB_pos.le hprod.le h1p.le
      have hinv : B ^ (-(1 - p)) * B ^ (1 - p) = 1 := by
        rw [← Real.rpow_add hB_pos, neg_add_cancel, Real.rpow_zero]
      have hB_eq : B ^ (-(1 - p)) = (t : ℝ) ^ (-3 * alpha p * (1 - p)) := by
        dsimp [B]; rw [← Real.rpow_mul ht_pos.le]; ring
      calc (1 : ℝ) = B ^ (-(1 - p)) * B ^ (1 - p) := hinv.symm
        _ ≤ B ^ (-(1 - p)) * ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (1 - p) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hB_pos.le _)
        _ = (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
              ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (1 - p) := by rw [hB_eq]
    calc (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-(2 - p))
        ≤ ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-(2 - p))) *
            ((t : ℝ) ^ (-3 * alpha p * (1 - p)) *
              ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (1 - p)) :=
          le_mul_of_one_le_right (by positivity) h1_le
      _ = (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
            ((x.1 : ℝ) ^ (-(2 - p)) * (x.1 : ℝ) ^ (1 - p)) *
            ((x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.1 : ℝ) ^ (1 - p)) *
            ((x.2.2 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (1 - p)) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
          ring
      _ = (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
            (x.1 : ℝ) ^ (-1 : ℝ) * (x.2.1 : ℝ) ^ (-p) * (x.2.2 : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hi_pos, ← Real.rpow_add hj_pos, ← Real.rpow_add hk_pos]
          ring_nf
  have hharm := sum_icc_inv_le_log ht
  have hharm_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-1 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg i) _
  have hpow_j := sum_icc_rpow_neg_le hp0 hp1 ht
  have hpow_j_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ (-p) :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg j) _
  calc ∑ x ∈ T2Set p t,
        (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-(2 - p))
      ≤ ∑ x ∈ T2Set p t, (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
          (x.1 : ℝ) ^ (-1 : ℝ) * (x.2.1 : ℝ) ^ (-p) * (x.2.2 : ℝ) ^ (-1 : ℝ) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ x ∈ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t),
          (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
            (x.1 : ℝ) ^ (-1 : ℝ) * (x.2.1 : ℝ) ^ (-p) * (x.2.2 : ℝ) ^ (-1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
          (∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-1 : ℝ)) *
          (∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ (-p)) *
          (∑ k ∈ Finset.Icc 1 t, (k : ℝ) ^ (-1 : ℝ)) := by
        rw [Finset.sum_product]
        simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (t : ℝ) ^ (-3 * alpha p * (1 - p)) *
          ((1 + 2 / Real.log 2) * Real.log (t : ℝ)) *
          ((2 + 1 / (1 - p)) * (t : ℝ) ^ (1 - p)) *
          ((1 + 2 / Real.log 2) * Real.log (t : ℝ)) := by
        refine mul_le_mul ?_ hharm hharm_nn (by positivity)
        refine mul_le_mul ?_ hpow_j hpow_j_nn (by positivity)
        exact mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = (1 + 2 / Real.log 2) ^ 2 * (2 + 1 / (1 - p)) *
          (t : ℝ) ^ (-3 * alpha p * (1 - p)) * (t : ℝ) ^ (1 - p) * (Real.log (t : ℝ)) ^ 2 := by ring

/-- Triple sum bound for `\mathcal{T}_2^2` (`\label{eq:t22bound}`, `clus_arxiv.tex:767–771`):
`∑ x ∈ T2Set p t, (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-1 : ℝ) ≤
(1 + 1 / (1 - p)) * (1 + 2 / Real.log 2) ^ 2 * (Real.log t) ^ 2`. -/
theorem sum_T2Set_term2_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t) :
    ∑ x ∈ T2Set p t,
        (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-1 : ℝ) ≤
      (1 + 1 / (1 - p)) * (1 + 2 / Real.log 2) ^ 2 * (Real.log (t : ℝ)) ^ 2 := by
  have hsub : T2Set p t ⊆ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) := by
    intro x hx
    simp only [T2Set, Triples, Finset.mem_filter] at hx
    exact hx.1.1
  have hi_sum : ∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-(2 - p)) ≤ 1 + 1 / (1 - p) := by
    have h := sum_icc_rpow_neg_two_sub_le hp0 hp1 le_rfl t
    simpa only [Nat.cast_one, Real.one_rpow, mul_one] using h
  have hi_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-(2 - p)) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg i) _
  have hharm := sum_icc_inv_le_log ht
  have hharm_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ (-1 : ℝ) :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg j) _
  calc ∑ x ∈ T2Set p t,
        (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-1 : ℝ)
      ≤ ∑ x ∈ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 t),
          (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-(2 - p))) *
          (∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ (-1 : ℝ)) *
          (∑ k ∈ Finset.Icc 1 t, (k : ℝ) ^ (-1 : ℝ)) := by
        rw [Finset.sum_product]
        simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (1 + 1 / (1 - p)) *
          ((1 + 2 / Real.log 2) * Real.log (t : ℝ)) *
          ((1 + 2 / Real.log 2) * Real.log (t : ℝ)) := by
        refine mul_le_mul ?_ hharm hharm_nn (by positivity)
        exact mul_le_mul hi_sum hharm hharm_nn (by positivity)
    _ = (1 + 1 / (1 - p)) * (1 + 2 / Real.log 2) ^ 2 * (Real.log (t : ℝ)) ^ 2 := by ring

/-! ### Exponent and Logarithm Uplifting Helpers -/

/-- Exact exponent identity `3 * (1 - p) + (-3 * alpha p * (1 - p)) = 3 * alpha p` for `p ≠ 2`. -/
lemma three_one_sub_p_sub_three_alpha {p : ℝ} (hp : p ≠ 2) :
    3 * (1 - p) + (-3 * alpha p * (1 - p)) = 3 * alpha p := by
  have h1 := one_sub_alpha_mul hp
  have h2p : 2 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  calc 3 * (1 - p) + (-3 * alpha p * (1 - p))
      = 3 * (1 - p) * (1 - alpha p) := by ring
    _ = 3 * (1 - p) * ((1 - alpha p) * (2 - p) / (2 - p)) := by
        rw [mul_div_cancel_right₀ _ h2p]
    _ = 3 * ((1 - p) / (2 - p)) := by rw [h1]; ring
    _ = 3 * alpha p := by rw [alpha_def]

/-- Lower bound `1 - p ≤ 3 * alpha p` for `0 < p < 1`. -/
lemma one_sub_p_le_three_alpha {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 - p ≤ 3 * alpha p := by
  have h2p : 0 < 2 - p := by linarith
  rw [alpha_def, mul_div_assoc', le_div_iff₀ h2p]
  nlinarith

/-- Uplifts `(t : ℝ) ^ a * (Real.log (t : ℝ)) ^ m` to `C * (t : ℝ) ^ (3 * alpha p) *
(Real.log (t : ℝ)) ^ 8` whenever `a ≤ 3 * alpha p`, `m ≤ 8`, and `2 ≤ t`. -/
lemma rpow_mul_log_pow_le_target {p : ℝ} {t m : ℕ} {a : ℝ} (ht : 2 ≤ t)
    (ha : a ≤ 3 * alpha p) (hm : m ≤ 8) :
    (t : ℝ) ^ a * (Real.log (t : ℝ)) ^ m ≤
      (1 / (Real.log 2) ^ (8 - m)) * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
  have ht_ge1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr (by omega)
  have ht_rpow : (t : ℝ) ^ a ≤ (t : ℝ) ^ (3 * alpha p) :=
    Real.rpow_le_rpow_of_exponent_le ht_ge1 ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogt : Real.log 2 ≤ Real.log (t : ℝ) :=
    Real.log_le_log zero_lt_two (Nat.cast_le.mpr ht)
  have hlog_pow : (Real.log 2) ^ (8 - m) ≤ (Real.log (t : ℝ)) ^ (8 - m) :=
    pow_le_pow_left₀ hlog2.le hlogt (8 - m)
  have hlog_m_le : (Real.log (t : ℝ)) ^ m ≤
      (1 / (Real.log 2) ^ (8 - m)) * (Real.log (t : ℝ)) ^ 8 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hlog2 _)]
    calc (Real.log (t : ℝ)) ^ m * (Real.log 2) ^ (8 - m)
        ≤ (Real.log (t : ℝ)) ^ m * (Real.log (t : ℝ)) ^ (8 - m) :=
          mul_le_mul_of_nonneg_left hlog_pow (pow_nonneg (hlog2.le.trans hlogt) m)
      _ = (Real.log (t : ℝ)) ^ (m + (8 - m)) := (pow_add _ _ _).symm
      _ = (Real.log (t : ℝ)) ^ 8 := by rw [Nat.add_sub_of_le hm]
  calc (t : ℝ) ^ a * (Real.log (t : ℝ)) ^ m
      ≤ (t : ℝ) ^ (3 * alpha p) * ((1 / (Real.log 2) ^ (8 - m)) * (Real.log (t : ℝ)) ^ 8) :=
        mul_le_mul ht_rpow hlog_m_le (pow_nonneg (hlog2.le.trans hlogt) m)
          (Real.rpow_nonneg (zero_le_one.trans ht_ge1) _)
    _ = (1 / (Real.log 2) ^ (8 - m)) * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
        ring

end Papers.arxiv_1901_02486
