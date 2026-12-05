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

public import Papers.arxiv_1901_02486.TriangleArrivals

/-!
# Step-Sum Bounds for the Six Triangle Peeling Terms

This module isolates the deterministic step-sum evaluations (`eq:t20bound`–`eq:t22bound`,
`clus_arxiv.tex:662–777`) for the six non-vanishing distinct-step terms in Section 4 of
Alves–Ribeiro–Sanchis (`arXiv:1901.02486v1`), keeping `Triangles.lean` concise and modular.

## Main declarations

* `step_sum_le_prod`: lifts a nonnegative sum over `DistinctSteps t` to the triple product sum.
* `sum_T2_term0_le`, `sum_T2_term1a_le`, `sum_T2_term1b_le`, `sum_T2_term2_le`: bounds of the
  form `≤ K * (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8` for each of the six terms.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph Function BigOperators

namespace Papers.arxiv_1901_02486

/-- Upper bound for `stepBar p t false s u v` (`u, v, s ≥ 1`). -/
lemma stepBar_false_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t)
    {s u v : ℕ} (hs : 1 ≤ s) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    stepBar p t false s u v ≤
      constCp p ^ 2 * (Real.log (t : ℝ)) ^ 2 *
        (u : ℝ) ^ (-cp p) * (v : ℝ) ^ (-cp p) * (s : ℝ) ^ (-p) := by
  have htri : 0 < constCp p := constCp_pos hp0.le hp1.le
  have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  rw [stepBar_def, ite_eq_right Bool.false_ne_true, probEdgeBar_def]
  refine (min_le_right _ _).trans_eq ?_
  rw [div_eq_mul_inv, mul_inv, mul_inv,
    ← Real.rpow_neg hu_pos.le, ← Real.rpow_neg hv_pos.le, ← Real.rpow_neg hs_pos.le]
  ring

/-- Upper bound for `stepBar p t true s u v` (`u, s ≥ 1`). -/
lemma stepBar_true_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t)
    {s u v : ℕ} (hs : 1 ≤ s) (hu : 1 ≤ u) :
    stepBar p t true s u v ≤
      constCp p * Real.log (t : ℝ) * (u : ℝ) ^ (-cp p) * (s : ℝ) ^ (-p / 2) := by
  have htri : 0 < constCp p := constCp_pos hp0.le hp1.le
  have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  simp only [stepBar_def, ↓reduceIte, probVertBar_def]
  refine (min_le_right _ _).trans_eq ?_
  rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hu_pos.le,
    show (-p / 2 : ℝ) = -(p / 2) by ring, ← Real.rpow_neg hs_pos.le]
  ring

/-- Exponent identity `x ^ (-cp p) * x ^ (-cp p) = x ^ (-(2 - p))` for `0 < x`. -/
lemma rpow_neg_cp_mul_neg_cp {p x : ℝ} (hx : 0 < x) :
    x ^ (-cp p) * x ^ (-cp p) = x ^ (-(2 - p)) := by
  rw [← Real.rpow_add hx, cp_def]
  congr 1; ring

/-- Exponent identity `x ^ (-cp p) * x ^ (-p / 2) = x ^ (-1 : ℝ)` for `0 < x`. -/
lemma rpow_neg_cp_mul_neg_half_p {p x : ℝ} (hx : 0 < x) :
    x ^ (-cp p) * x ^ (-p / 2) = x ^ (-1 : ℝ) := by
  rw [← Real.rpow_add hx, cp_def]
  congr 1; ring

/-- Lifts a nonnegative sum over `DistinctSteps t` to the triple product over `Finset.Ico 1 t`. -/
lemma step_sum_le_prod (t : ℕ) (f : ℕ × ℕ × ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) :
    ∑ s ∈ DistinctSteps t, f s ≤
      ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t, f (s₁, s₂, s₃) := by
  have hsub : DistinctSteps t ⊆ (Finset.Ico 1 t) ×ˢ (Finset.Ico 1 t) ×ˢ (Finset.Ico 1 t) := by
    rw [distinctSteps_def]; exact Finset.filter_subset _ _
  calc ∑ s ∈ DistinctSteps t, f s
      ≤ ∑ s ∈ (Finset.Ico 1 t) ×ˢ (Finset.Ico 1 t) ×ˢ (Finset.Ico 1 t), f s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ ↦ hf s)
    _ = ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t,
          ∑ s₃ ∈ Finset.Ico 1 t, f (s₁, s₂, s₃) := by
        simp_rw [Finset.sum_product]

private lemma log_pos_of_two_le {t : ℕ} (ht : 2 ≤ t) : 0 < Real.log (t : ℝ) :=
  (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two (Nat.cast_le.mpr ht))

private lemma l2_pos : 0 < 1 + 2 / Real.log 2 := by
  have := Real.log_pos one_lt_two; positivity

private lemma p1_pos {p : ℝ} (hp1 : p < 1) : 0 < 1 + 1 / (1 - p) := by
  have : 0 < 1 - p := sub_pos.mpr hp1; positivity

private lemma p2_pos {p : ℝ} (hp1 : p < 1) : 0 < 2 + 1 / (1 - p) := by
  have : 0 < 1 - p := sub_pos.mpr hp1; positivity

private lemma mem_t2Set_bounds {p : ℝ} {t : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ T2Set p t) :
    (1 ≤ x.1 ∧ x.1 ≤ t) ∧ (1 ≤ x.2.1 ∧ x.2.1 ≤ t) ∧ (1 ≤ x.2.2 ∧ x.2.2 ≤ t) ∧
      x.1 < x.2.1 ∧ x.2.1 < x.2.2 := by
  rw [t2Set_def, triples_def] at hx
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
  rcases hx with ⟨⟨⟨hi, hj, hk⟩, hij, hjk⟩, _⟩
  exact ⟨hi, hj, hk, hij, hjk⟩

/-- Bound on Term 0 (`false, false, false`, all three edges via edge-steps, `eq:t20bound`). -/
lemma sum_T2_term0_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t) :
    4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
        stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
          stepBar p t false s.2.2 x.1 x.2.2 *
          vertFactorBound p false false false s.1 s.2.1 s.2.2 x.2.1 x.2.2 ≤
      (4 * constCp p ^ 6 * (1 + 1 / (1 - p)) ^ 3 *
          ((1 + 1 / (1 - p)) * (1 + 2 / Real.log 2) ^ 2)) *
        (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
  let L2 : ℝ := 1 + 2 / Real.log 2
  let P1 : ℝ := 1 + 1 / (1 - p)
  let Cp : ℝ := constCp p
  have hL2 : 0 < L2 := l2_pos
  have hP1 : 0 < P1 := p1_pos hp1
  have hCp : 0 < Cp := constCp_pos hp0.le hp1.le
  have ht1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have h_sp_sum := sum_ico_rpow_neg_le hp0 hp1 ht1
  have h_x : ∀ x ∈ T2Set p t,
      (∑ s ∈ DistinctSteps t,
        stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
          stepBar p t false s.2.2 x.1 x.2.2 *
          vertFactorBound p false false false s.1 s.2.1 s.2.2 x.2.1 x.2.2) ≤
      (Cp ^ 6 * P1 ^ 3 * (Real.log (t : ℝ)) ^ 6 * (t : ℝ) ^ (3 * (1 - p))) *
        ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (-(2 - p)) := by
    intro x hx
    obtain ⟨hi, hj, hk, _, _⟩ := mem_t2Set_bounds hx
    have hi_pos : (0 : ℝ) < x.1 := Nat.cast_pos.mpr hi.1
    have hj_pos : (0 : ℝ) < x.2.1 := Nat.cast_pos.mpr hj.1
    have hk_pos : (0 : ℝ) < x.2.2 := Nat.cast_pos.mpr hk.1
    have h_s : ∀ s₁ ∈ Finset.Ico 1 t, ∀ s₂ ∈ Finset.Ico 1 t, ∀ s₃ ∈ Finset.Ico 1 t,
        stepBar p t false s₁ x.1 x.2.1 * stepBar p t false s₂ x.2.1 x.2.2 *
          stepBar p t false s₃ x.1 x.2.2 *
          vertFactorBound p false false false s₁ s₂ s₃ x.2.1 x.2.2 ≤
        (Cp ^ 6 * (Real.log (t : ℝ)) ^ 6 *
          ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (-(2 - p))) *
          ((s₁ : ℝ) ^ (-p) * (s₂ : ℝ) ^ (-p) * (s₃ : ℝ) ^ (-p)) := by
      intro s₁ hs₁ s₂ hs₂ s₃ hs₃
      have b1 := stepBar_false_le hp0 hp1 ht (Finset.mem_Ico.mp hs₁).1 hi.1 hj.1
      have b2 := stepBar_false_le hp0 hp1 ht (Finset.mem_Ico.mp hs₂).1 hj.1 hk.1
      have b3 := stepBar_false_le hp0 hp1 ht (Finset.mem_Ico.mp hs₃).1 hi.1 hk.1
      simp only [vertFactorBound_def]
      rw [mul_one]
      have hijk : ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (-(2 - p)) =
          ((x.1 : ℝ) ^ (-cp p) * (x.1 : ℝ) ^ (-cp p)) *
          ((x.2.1 : ℝ) ^ (-cp p) * (x.2.1 : ℝ) ^ (-cp p)) *
          ((x.2.2 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          rpow_neg_cp_mul_neg_cp hi_pos, rpow_neg_cp_mul_neg_cp hj_pos,
          rpow_neg_cp_mul_neg_cp hk_pos]
      have hsb_nn : ∀ u v s, 0 ≤ stepBar p t false s u v := fun u v s ↦ by
        rw [stepBar_def]; exact probEdgeBar_nonneg _ _ _ _ _
      calc stepBar p t false s₁ x.1 x.2.1 * stepBar p t false s₂ x.2.1 x.2.2 *
            stepBar p t false s₃ x.1 x.2.2
          ≤ (Cp ^ 2 * (Real.log (t : ℝ)) ^ 2 *
              (x.1 : ℝ) ^ (-cp p) * (x.2.1 : ℝ) ^ (-cp p) * (s₁ : ℝ) ^ (-p)) *
            (Cp ^ 2 * (Real.log (t : ℝ)) ^ 2 *
              (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p) * (s₂ : ℝ) ^ (-p)) *
            (Cp ^ 2 * (Real.log (t : ℝ)) ^ 2 *
              (x.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p) * (s₃ : ℝ) ^ (-p)) :=
            mul_le_mul (mul_le_mul b1 b2 (hsb_nn _ _ _)
              (by positivity)) b3 (hsb_nn _ _ _) (by positivity)
        _ = (Cp ^ 6 * (Real.log (t : ℝ)) ^ 6 *
              (((x.1 : ℝ) ^ (-cp p) * (x.1 : ℝ) ^ (-cp p)) *
               ((x.2.1 : ℝ) ^ (-cp p) * (x.2.1 : ℝ) ^ (-cp p)) *
               ((x.2.2 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p)))) *
              ((s₁ : ℝ) ^ (-p) * (s₂ : ℝ) ^ (-p) * (s₃ : ℝ) ^ (-p)) := by dsimp [Cp]; ring
        _ = _ := by rw [← hijk]
    calc ∑ s ∈ DistinctSteps t,
          stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p false false false s.1 s.2.1 s.2.2 x.2.1 x.2.2
        ≤ ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
            stepBar p t false s₁ x.1 x.2.1 * stepBar p t false s₂ x.2.1 x.2.2 *
              stepBar p t false s₃ x.1 x.2.2 *
              vertFactorBound p false false false s₁ s₂ s₃ x.2.1 x.2.2 :=
          step_sum_le_prod t _ fun s ↦ by
            simp only [vertFactorBound_def, stepBar_def]
            exact mul_nonneg (mul_nonneg (mul_nonneg (probEdgeBar_nonneg _ _ _ _ _)
              (probEdgeBar_nonneg _ _ _ _ _)) (probEdgeBar_nonneg _ _ _ _ _)) zero_le_one
      _ ≤ ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
            (Cp ^ 6 * (Real.log (t : ℝ)) ^ 6 *
              ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (-(2 - p))) *
              ((s₁ : ℝ) ^ (-p) * (s₂ : ℝ) ^ (-p) * (s₃ : ℝ) ^ (-p)) :=
          Finset.sum_le_sum fun s₁ hs₁ ↦ Finset.sum_le_sum fun s₂ hs₂ ↦
            Finset.sum_le_sum fun s₃ hs₃ ↦ h_s s₁ hs₁ s₂ hs₂ s₃ hs₃
      _ = (Cp ^ 6 * (Real.log (t : ℝ)) ^ 6 *
            ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (-(2 - p))) *
            (∑ s ∈ Finset.Ico 1 t, (s : ℝ) ^ (-p)) ^ 3 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ (Cp ^ 6 * (Real.log (t : ℝ)) ^ 6 *
            ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (-(2 - p))) *
            (P1 * (t : ℝ) ^ (1 - p)) ^ 3 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
              (Nat.cast_nonneg _) _) h_sp_sum 3) (by positivity)
      _ = (Cp ^ 6 * P1 ^ 3 * (Real.log (t : ℝ)) ^ 6 * (t : ℝ) ^ (3 * (1 - p))) *
            ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (-(2 - p)) := by
          rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ (1 - p)) 3, ← Real.rpow_mul ht_pos.le,
            Nat.cast_ofNat, mul_comm (1 - p) 3]
          ring
  have h_exp_eq : (t : ℝ) ^ (3 * (1 - p)) * (t : ℝ) ^ (-3 * alpha p * (1 - p)) =
      (t : ℝ) ^ (3 * alpha p) := by
    rw [← Real.rpow_add ht_pos, three_one_sub_p_sub_three_alpha (by linarith)]
  calc 4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
        stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
          stepBar p t false s.2.2 x.1 x.2.2 *
          vertFactorBound p false false false s.1 s.2.1 s.2.2 x.2.1 x.2.2
      ≤ 4 * ((Cp ^ 6 * P1 ^ 3 * (Real.log (t : ℝ)) ^ 6 * (t : ℝ) ^ (3 * (1 - p))) *
          ∑ x ∈ T2Set p t, ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) ^ (-(2 - p))) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_four
        exact (Finset.sum_le_sum h_x).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * ((Cp ^ 6 * P1 ^ 3 * (Real.log (t : ℝ)) ^ 6 * (t : ℝ) ^ (3 * (1 - p))) *
          (P1 * L2 ^ 2 * (t : ℝ) ^ (-3 * alpha p * (1 - p)) * (Real.log (t : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sum_T2Set_term0_le hp0 hp1 ht) (by positivity)) zero_le_four
    _ = (4 * Cp ^ 6 * P1 ^ 3 * (P1 * L2 ^ 2)) *
          ((t : ℝ) ^ (3 * (1 - p)) * (t : ℝ) ^ (-3 * alpha p * (1 - p))) *
          (Real.log (t : ℝ)) ^ 8 := by ring
    _ = (4 * Cp ^ 6 * P1 ^ 3 * (P1 * L2 ^ 2)) *
          (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by rw [h_exp_eq]

/-- Bound on Term 1a (`true, false, false`, `(i, j)` via vertex-step, `eq:t21bound`). -/
lemma sum_T2_term1a_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t)
    {Ca1 : ℝ} (hCa1 : 0 < Ca1)
    (h_arr1 : ∀ (t d v : ℕ), 2 ≤ t → d ≤ 5 → 1 ≤ v →
      ∑ s ∈ Finset.Ico 1 t,
        (s : ℝ) ^ (-p / 2) * paMeasure.real {ω | paNumVertices p s ω + d = v + 2} ≤
        Ca1 * (v : ℝ) ^ (-p / 2)) :
    4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
        stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
          stepBar p t false s.2.2 x.1 x.2.2 *
          vertFactorBound p true false false s.1 s.2.1 s.2.2 x.2.1 x.2.2 ≤
      (4 * 6 * Ca1 * constCp p ^ 5 * (1 + 1 / (1 - p)) ^ 2 *
          ((1 + 2 / Real.log 2) ^ 2 * (2 + 1 / (1 - p))) * (1 / Real.log 2)) *
        (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
  let L2 : ℝ := 1 + 2 / Real.log 2
  let P1 : ℝ := 1 + 1 / (1 - p)
  let P2 : ℝ := 2 + 1 / (1 - p)
  let Cp : ℝ := constCp p
  have hL2 : 0 < L2 := l2_pos
  have hP1 : 0 < P1 := p1_pos hp1
  have hP2 : 0 < P2 := p2_pos hp1
  have hCp : 0 < Cp := constCp_pos hp0.le hp1.le
  have ht1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hlogt_pos : 0 < Real.log (t : ℝ) := log_pos_of_two_le ht
  have h_sp_sum := sum_ico_rpow_neg_le hp0 hp1 ht1
  have h_x : ∀ x ∈ T2Set p t,
      (∑ s ∈ DistinctSteps t,
        stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
          stepBar p t false s.2.2 x.1 x.2.2 *
          vertFactorBound p true false false s.1 s.2.1 s.2.2 x.2.1 x.2.2) ≤
      (6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (Real.log (t : ℝ)) ^ 5 * (t : ℝ) ^ (2 * (1 - p))) *
        ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-(2 - p))) := by
    intro x hx
    obtain ⟨hi, hj, hk, _, _⟩ := mem_t2Set_bounds hx
    have hi_pos : (0 : ℝ) < x.1 := Nat.cast_pos.mpr hi.1
    have hj_pos : (0 : ℝ) < x.2.1 := Nat.cast_pos.mpr hj.1
    have hk_pos : (0 : ℝ) < x.2.2 := Nat.cast_pos.mpr hk.1
    have h_s : ∀ s₁ ∈ Finset.Ico 1 t, ∀ s₂ ∈ Finset.Ico 1 t, ∀ s₃ ∈ Finset.Ico 1 t,
        stepBar p t true s₁ x.1 x.2.1 * stepBar p t false s₂ x.2.1 x.2.2 *
          stepBar p t false s₃ x.1 x.2.2 *
          vertFactorBound p true false false s₁ s₂ s₃ x.2.1 x.2.2 ≤
        (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
          ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-(2 - p)))) *
          ((s₁ : ℝ) ^ (-p / 2) *
            vertFactorBound p true false false s₁ s₂ s₃ x.2.1 x.2.2) *
          ((s₂ : ℝ) ^ (-p) * (s₃ : ℝ) ^ (-p)) := by
      intro s₁ hs₁ s₂ hs₂ s₃ hs₃
      have b1 := stepBar_true_le (v := x.2.1) hp0 hp1 ht (Finset.mem_Ico.mp hs₁).1 hi.1
      have b2 := stepBar_false_le hp0 hp1 ht (Finset.mem_Ico.mp hs₂).1 hj.1 hk.1
      have b3 := stepBar_false_le hp0 hp1 ht (Finset.mem_Ico.mp hs₃).1 hi.1 hk.1
      have hv_nn : 0 ≤ vertFactorBound p true false false s₁ s₂ s₃ x.2.1 x.2.2 := by
        rw [vertFactorBound_def]
        exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      calc stepBar p t true s₁ x.1 x.2.1 * stepBar p t false s₂ x.2.1 x.2.2 *
            stepBar p t false s₃ x.1 x.2.2 *
            vertFactorBound p true false false s₁ s₂ s₃ x.2.1 x.2.2
          ≤ ((Cp * Real.log (t : ℝ) * (x.1 : ℝ) ^ (-cp p) * (s₁ : ℝ) ^ (-p / 2)) *
              (Cp ^ 2 * (Real.log (t : ℝ)) ^ 2 *
                (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p) * (s₂ : ℝ) ^ (-p)) *
              (Cp ^ 2 * (Real.log (t : ℝ)) ^ 2 *
                (x.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p) * (s₃ : ℝ) ^ (-p))) *
              vertFactorBound p true false false s₁ s₂ s₃ x.2.1 x.2.2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul b1 b2
                (by rw [stepBar_def]; exact probEdgeBar_nonneg _ _ _ _ _)
                (by positivity)) b3
                (by rw [stepBar_def]; exact probEdgeBar_nonneg _ _ _ _ _)
                (by positivity)) hv_nn
        _ = (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
              (((x.1 : ℝ) ^ (-cp p) * (x.1 : ℝ) ^ (-cp p)) *
               (x.2.1 : ℝ) ^ (-cp p) *
               ((x.2.2 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p)))) *
              ((s₁ : ℝ) ^ (-p / 2) *
                vertFactorBound p true false false s₁ s₂ s₃ x.2.1 x.2.2) *
              ((s₂ : ℝ) ^ (-p) * (s₃ : ℝ) ^ (-p)) := by dsimp [Cp]; ring
        _ = _ := by
            rw [rpow_neg_cp_mul_neg_cp hi_pos, rpow_neg_cp_mul_neg_cp hk_pos]
    have h_s1_arr : ∑ s₁ ∈ Finset.Ico 1 t,
          (s₁ : ℝ) ^ (-p / 2) *
            (∑ d ∈ Finset.Icc 0 5, paMeasure.real {ω | paNumVertices p s₁ ω + d = x.2.1 + 2}) ≤
        6 * (Ca1 * (x.2.1 : ℝ) ^ (-p / 2)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcard6 : ((Finset.Icc 0 5).card : ℝ) = 6 := by simp
      calc ∑ d ∈ Finset.Icc 0 5, ∑ s₁ ∈ Finset.Ico 1 t,
            (s₁ : ℝ) ^ (-p / 2) * paMeasure.real {ω | paNumVertices p s₁ ω + d = x.2.1 + 2}
          ≤ ∑ _d ∈ Finset.Icc 0 5, Ca1 * (x.2.1 : ℝ) ^ (-p / 2) :=
            Finset.sum_le_sum fun d hd ↦ h_arr1 t d x.2.1 ht (Finset.mem_Icc.mp hd).2 hj.1
        _ = 6 * (Ca1 * (x.2.1 : ℝ) ^ (-p / 2)) := by
            simp only [Finset.sum_const, nsmul_eq_mul, hcard6]
    calc ∑ s ∈ DistinctSteps t,
          stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
            stepBar p t false s.2.2 x.1 x.2.2 *
            vertFactorBound p true false false s.1 s.2.1 s.2.2 x.2.1 x.2.2
        ≤ ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
            stepBar p t true s₁ x.1 x.2.1 * stepBar p t false s₂ x.2.1 x.2.2 *
              stepBar p t false s₃ x.1 x.2.2 *
              vertFactorBound p true false false s₁ s₂ s₃ x.2.1 x.2.2 :=
          step_sum_le_prod t _ fun s ↦ by
            simp only [vertFactorBound_def, stepBar_def]
            exact mul_nonneg (mul_nonneg (mul_nonneg (probVertBar_nonneg hp0 hp1 ht _ _)
              (probEdgeBar_nonneg _ _ _ _ _)) (probEdgeBar_nonneg _ _ _ _ _))
              (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      _ ≤ ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
            (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-(2 - p)))) *
              ((s₁ : ℝ) ^ (-p / 2) *
                vertFactorBound p true false false s₁ s₂ s₃ x.2.1 x.2.2) *
              ((s₂ : ℝ) ^ (-p) * (s₃ : ℝ) ^ (-p)) :=
          Finset.sum_le_sum fun s₁ hs₁ ↦ Finset.sum_le_sum fun s₂ hs₂ ↦
            Finset.sum_le_sum fun s₃ hs₃ ↦ h_s s₁ hs₁ s₂ hs₂ s₃ hs₃
      _ = (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
            ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-(2 - p)))) *
            (∑ s₁ ∈ Finset.Ico 1 t, (s₁ : ℝ) ^ (-p / 2) *
              (∑ d ∈ Finset.Icc 0 5,
                paMeasure.real {ω | paNumVertices p s₁ ω + d = x.2.1 + 2})) *
            (∑ s ∈ Finset.Ico 1 t, (s : ℝ) ^ (-p)) ^ 2 := by
          simp only [vertFactorBound_def]
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          have hpull : (∑ s ∈ Finset.Ico 1 t, (s : ℝ) ^ (-p / 2) *
              ((∑ d ∈ Finset.Icc 0 5,
                paMeasure.real {ω | paNumVertices p s ω + d = x.2.1 + 2}) *
                ((∑ i ∈ Finset.Ico 1 t, (i : ℝ) ^ (-p)) *
                  (∑ i ∈ Finset.Ico 1 t, (i : ℝ) ^ (-p))))) =
            (∑ s ∈ Finset.Ico 1 t, (s : ℝ) ^ (-p / 2) *
              (∑ d ∈ Finset.Icc 0 5,
                paMeasure.real {ω | paNumVertices p s ω + d = x.2.1 + 2})) *
              ((∑ i ∈ Finset.Ico 1 t, (i : ℝ) ^ (-p)) *
                (∑ i ∈ Finset.Ico 1 t, (i : ℝ) ^ (-p))) := by
            rw [Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm, ← Finset.sum_mul]
          rw [hpull]
          simp only [sq]
      _ ≤ (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
            ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-(2 - p)))) *
            (6 * (Ca1 * (x.2.1 : ℝ) ^ (-p / 2))) *
            (P1 * (t : ℝ) ^ (1 - p)) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_s1_arr (by positivity))
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
              (Nat.cast_nonneg _) _) h_sp_sum 2) (by positivity) (by positivity)
      _ = (6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (Real.log (t : ℝ)) ^ 5 * (t : ℝ) ^ (2 * (1 - p))) *
            ((x.1 : ℝ) ^ (-(2 - p)) * ((x.2.1 : ℝ) ^ (-cp p) * (x.2.1 : ℝ) ^ (-p / 2)) *
              (x.2.2 : ℝ) ^ (-(2 - p))) := by
          rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ (1 - p)) 2, ← Real.rpow_mul ht_pos.le,
            Nat.cast_ofNat, mul_comm (1 - p) 2]
          ring
      _ = (6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (Real.log (t : ℝ)) ^ 5 * (t : ℝ) ^ (2 * (1 - p))) *
            ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) *
              (x.2.2 : ℝ) ^ (-(2 - p))) := by
          rw [rpow_neg_cp_mul_neg_half_p hj_pos]
  have h_exp_eq : (t : ℝ) ^ (2 * (1 - p)) *
      ((t : ℝ) ^ (-3 * alpha p * (1 - p)) * (t : ℝ) ^ (1 - p)) =
      (t : ℝ) ^ (3 * alpha p) := by
    rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos,
      ← three_one_sub_p_sub_three_alpha (by linarith)]
    congr 1; ring
  calc 4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
        stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
          stepBar p t false s.2.2 x.1 x.2.2 *
          vertFactorBound p true false false s.1 s.2.1 s.2.2 x.2.1 x.2.2
      ≤ 4 * ((6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (Real.log (t : ℝ)) ^ 5 * (t : ℝ) ^ (2 * (1 - p))) *
          ∑ x ∈ T2Set p t,
            (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-(2 - p))) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_four
        exact (Finset.sum_le_sum h_x).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * ((6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (Real.log (t : ℝ)) ^ 5 * (t : ℝ) ^ (2 * (1 - p))) *
          (L2 ^ 2 * P2 * (t : ℝ) ^ (-3 * alpha p * (1 - p)) * (t : ℝ) ^ (1 - p) *
            (Real.log (t : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sum_T2Set_term1b_le hp0 hp1 ht) (by positivity)) zero_le_four
    _ = (4 * 6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (L2 ^ 2 * P2)) *
          (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 7 := by
        calc 4 * ((6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (Real.log (t : ℝ)) ^ 5 *
              (t : ℝ) ^ (2 * (1 - p))) *
              (L2 ^ 2 * P2 * (t : ℝ) ^ (-3 * alpha p * (1 - p)) * (t : ℝ) ^ (1 - p) *
                (Real.log (t : ℝ)) ^ 2))
            = (4 * 6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (L2 ^ 2 * P2)) *
                ((t : ℝ) ^ (2 * (1 - p)) *
                  ((t : ℝ) ^ (-3 * alpha p * (1 - p)) * (t : ℝ) ^ (1 - p))) *
                (Real.log (t : ℝ)) ^ 7 := by ring
          _ = _ := by rw [h_exp_eq]
    _ ≤ (4 * 6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (L2 ^ 2 * P2)) *
          ((1 / (Real.log 2) ^ (8 - 7)) * (t : ℝ) ^ (3 * alpha p) *
            (Real.log (t : ℝ)) ^ 8) := by
        rw [mul_assoc (4 * 6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (L2 ^ 2 * P2))]
        refine mul_le_mul_of_nonneg_left
          (rpow_mul_log_pow_le_target (m := 7) ht le_rfl (by omega)) (by positivity)
    _ = (4 * 6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (L2 ^ 2 * P2) * (1 / Real.log 2)) *
          (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
        rw [show (8 - 7 : ℕ) = 1 from rfl, pow_one]; ring

/-- Bound on Term 1b (`false, true, false` or `false, false, true`, `eq:t21bound`). -/
lemma sum_T2_term1b_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t)
    {Ca1 : ℝ} (hCa1 : 0 < Ca1)
    (h_arr1 : ∀ (t d v : ℕ), 2 ≤ t → d ≤ 5 → 1 ≤ v →
      ∑ s ∈ Finset.Ico 1 t,
        (s : ℝ) ^ (-p / 2) * paMeasure.real {ω | paNumVertices p s ω + d = v + 2} ≤
        Ca1 * (v : ℝ) ^ (-p / 2))
    (b₂ b₃ : Bool) (hcase : (b₂ = true ∧ b₃ = false) ∨ (b₂ = false ∧ b₃ = true)) :
    4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
        stepBar p t false s.1 x.1 x.2.1 * stepBar p t b₂ s.2.1 x.2.1 x.2.2 *
          stepBar p t b₃ s.2.2 x.1 x.2.2 *
          vertFactorBound p false b₂ b₃ s.1 s.2.1 s.2.2 x.2.1 x.2.2 ≤
      (4 * 6 * Ca1 * constCp p ^ 5 * (1 + 1 / (1 - p)) ^ 2 *
          ((1 + 2 / Real.log 2) ^ 2 * (2 + 1 / (1 - p))) * (1 / Real.log 2)) *
        (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
  let L2 : ℝ := 1 + 2 / Real.log 2
  let P1 : ℝ := 1 + 1 / (1 - p)
  let P2 : ℝ := 2 + 1 / (1 - p)
  let Cp : ℝ := constCp p
  have hL2 : 0 < L2 := l2_pos
  have hP1 : 0 < P1 := p1_pos hp1
  have hP2 : 0 < P2 := p2_pos hp1
  have hCp : 0 < Cp := constCp_pos hp0.le hp1.le
  have ht1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hlogt_pos : 0 < Real.log (t : ℝ) := log_pos_of_two_le ht
  have h_sp_sum := sum_ico_rpow_neg_le hp0 hp1 ht1
  have h_x : ∀ x ∈ T2Set p t,
      (∑ s ∈ DistinctSteps t,
        stepBar p t false s.1 x.1 x.2.1 * stepBar p t b₂ s.2.1 x.2.1 x.2.2 *
          stepBar p t b₃ s.2.2 x.1 x.2.2 *
          vertFactorBound p false b₂ b₃ s.1 s.2.1 s.2.2 x.2.1 x.2.2) ≤
      (6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (Real.log (t : ℝ)) ^ 5 * (t : ℝ) ^ (2 * (1 - p))) *
        ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-1 : ℝ)) := by
    intro x hx
    obtain ⟨hi, hj, hk, _, _⟩ := mem_t2Set_bounds hx
    have hi_pos : (0 : ℝ) < x.1 := Nat.cast_pos.mpr hi.1
    have hj_pos : (0 : ℝ) < x.2.1 := Nat.cast_pos.mpr hj.1
    have hk_pos : (0 : ℝ) < x.2.2 := Nat.cast_pos.mpr hk.1
    have h_s1_arr : ∀ r : ℕ, ∑ sr ∈ Finset.Ico 1 t,
          (sr : ℝ) ^ (-p / 2) *
            (∑ d ∈ Finset.Icc 0 5, paMeasure.real {ω | paNumVertices p sr ω + d = x.2.2 + 2}) ≤
        6 * (Ca1 * (x.2.2 : ℝ) ^ (-p / 2)) := by
      intro _
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcard6 : ((Finset.Icc 0 5).card : ℝ) = 6 := by simp
      calc ∑ d ∈ Finset.Icc 0 5, ∑ sr ∈ Finset.Ico 1 t,
            (sr : ℝ) ^ (-p / 2) * paMeasure.real {ω | paNumVertices p sr ω + d = x.2.2 + 2}
          ≤ ∑ _d ∈ Finset.Icc 0 5, Ca1 * (x.2.2 : ℝ) ^ (-p / 2) :=
            Finset.sum_le_sum fun d hd ↦ h_arr1 t d x.2.2 ht (Finset.mem_Icc.mp hd).2 hk.1
        _ = 6 * (Ca1 * (x.2.2 : ℝ) ^ (-p / 2)) := by
            simp only [Finset.sum_const, nsmul_eq_mul, hcard6]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h_s : ∀ s₁ ∈ Finset.Ico 1 t, ∀ s₂ ∈ Finset.Ico 1 t, ∀ s₃ ∈ Finset.Ico 1 t,
          stepBar p t false s₁ x.1 x.2.1 * stepBar p t true s₂ x.2.1 x.2.2 *
            stepBar p t false s₃ x.1 x.2.2 *
            vertFactorBound p false true false s₁ s₂ s₃ x.2.1 x.2.2 ≤
          (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
            ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-cp p))) *
            ((s₂ : ℝ) ^ (-p / 2) *
              vertFactorBound p false true false s₁ s₂ s₃ x.2.1 x.2.2) *
            ((s₁ : ℝ) ^ (-p) * (s₃ : ℝ) ^ (-p)) := by
        intro s₁ hs₁ s₂ hs₂ s₃ hs₃
        have b1 := stepBar_false_le hp0 hp1 ht (Finset.mem_Ico.mp hs₁).1 hi.1 hj.1
        have b2 := stepBar_true_le (v := x.2.2) hp0 hp1 ht (Finset.mem_Ico.mp hs₂).1 hj.1
        have b3 := stepBar_false_le hp0 hp1 ht (Finset.mem_Ico.mp hs₃).1 hi.1 hk.1
        have hv_nn : 0 ≤ vertFactorBound p false true false s₁ s₂ s₃ x.2.1 x.2.2 := by
          rw [vertFactorBound_def]
          exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
        calc stepBar p t false s₁ x.1 x.2.1 * stepBar p t true s₂ x.2.1 x.2.2 *
              stepBar p t false s₃ x.1 x.2.2 *
              vertFactorBound p false true false s₁ s₂ s₃ x.2.1 x.2.2
            ≤ ((Cp ^ 2 * (Real.log (t : ℝ)) ^ 2 *
                  (x.1 : ℝ) ^ (-cp p) * (x.2.1 : ℝ) ^ (-cp p) * (s₁ : ℝ) ^ (-p)) *
                (Cp * Real.log (t : ℝ) * (x.2.1 : ℝ) ^ (-cp p) * (s₂ : ℝ) ^ (-p / 2)) *
                (Cp ^ 2 * (Real.log (t : ℝ)) ^ 2 *
                  (x.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p) * (s₃ : ℝ) ^ (-p))) *
                vertFactorBound p false true false s₁ s₂ s₃ x.2.1 x.2.2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul b1 b2
                  (by rw [stepBar_def]; exact probVertBar_nonneg hp0 hp1 ht _ _)
                  (by positivity)) b3
                  (by rw [stepBar_def]; exact probEdgeBar_nonneg _ _ _ _ _)
                  (by positivity)) hv_nn
          _ = (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
                (((x.1 : ℝ) ^ (-cp p) * (x.1 : ℝ) ^ (-cp p)) *
                 ((x.2.1 : ℝ) ^ (-cp p) * (x.2.1 : ℝ) ^ (-cp p)) *
                 (x.2.2 : ℝ) ^ (-cp p))) *
                ((s₂ : ℝ) ^ (-p / 2) *
                  vertFactorBound p false true false s₁ s₂ s₃ x.2.1 x.2.2) *
                ((s₁ : ℝ) ^ (-p) * (s₃ : ℝ) ^ (-p)) := by dsimp [Cp]; ring
          _ = _ := by
              rw [rpow_neg_cp_mul_neg_cp hi_pos, rpow_neg_cp_mul_neg_cp hj_pos]
      calc ∑ s ∈ DistinctSteps t,
            stepBar p t false s.1 x.1 x.2.1 * stepBar p t true s.2.1 x.2.1 x.2.2 *
              stepBar p t false s.2.2 x.1 x.2.2 *
              vertFactorBound p false true false s.1 s.2.1 s.2.2 x.2.1 x.2.2
          ≤ ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
              stepBar p t false s₁ x.1 x.2.1 * stepBar p t true s₂ x.2.1 x.2.2 *
                stepBar p t false s₃ x.1 x.2.2 *
                vertFactorBound p false true false s₁ s₂ s₃ x.2.1 x.2.2 :=
            step_sum_le_prod t _ fun s ↦ by
              simp only [vertFactorBound_def, stepBar_def]
              exact mul_nonneg (mul_nonneg (mul_nonneg (probEdgeBar_nonneg _ _ _ _ _)
                (probVertBar_nonneg hp0 hp1 ht _ _)) (probEdgeBar_nonneg _ _ _ _ _))
                (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
        _ ≤ ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
              (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
                ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-cp p))) *
                ((s₂ : ℝ) ^ (-p / 2) *
                  vertFactorBound p false true false s₁ s₂ s₃ x.2.1 x.2.2) *
                ((s₁ : ℝ) ^ (-p) * (s₃ : ℝ) ^ (-p)) :=
            Finset.sum_le_sum fun s₁ hs₁ ↦ Finset.sum_le_sum fun s₂ hs₂ ↦
              Finset.sum_le_sum fun s₃ hs₃ ↦ h_s s₁ hs₁ s₂ hs₂ s₃ hs₃
        _ = (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-cp p))) *
              (∑ s₂ ∈ Finset.Ico 1 t, (s₂ : ℝ) ^ (-p / 2) *
                (∑ d ∈ Finset.Icc 0 5,
                  paMeasure.real {ω | paNumVertices p s₂ ω + d = x.2.2 + 2})) *
              (∑ s ∈ Finset.Ico 1 t, (s : ℝ) ^ (-p)) ^ 2 := by
            simp only [vertFactorBound_def]
            simp_rw [mul_assoc, ← Finset.mul_sum]
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul]
            simp only [sq, mul_assoc]
        _ ≤ (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-cp p))) *
              (6 * (Ca1 * (x.2.2 : ℝ) ^ (-p / 2))) *
              (P1 * (t : ℝ) ^ (1 - p)) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (h_s1_arr 0) (by positivity))
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
                (Nat.cast_nonneg _) _) h_sp_sum 2) (by positivity) (by positivity)
        _ = (6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (Real.log (t : ℝ)) ^ 5 * (t : ℝ) ^ (2 * (1 - p))) *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) *
                ((x.2.2 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-p / 2))) := by
            rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ (1 - p)) 2, ← Real.rpow_mul ht_pos.le,
              Nat.cast_ofNat, mul_comm (1 - p) 2]
            ring
        _ = (6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (Real.log (t : ℝ)) ^ 5 * (t : ℝ) ^ (2 * (1 - p))) *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) *
                (x.2.2 : ℝ) ^ (-1 : ℝ)) := by
            rw [rpow_neg_cp_mul_neg_half_p hk_pos]
    · have h_s : ∀ s₁ ∈ Finset.Ico 1 t, ∀ s₂ ∈ Finset.Ico 1 t, ∀ s₃ ∈ Finset.Ico 1 t,
          stepBar p t false s₁ x.1 x.2.1 * stepBar p t false s₂ x.2.1 x.2.2 *
            stepBar p t true s₃ x.1 x.2.2 *
            vertFactorBound p false false true s₁ s₂ s₃ x.2.1 x.2.2 ≤
          (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
            ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-cp p))) *
            ((s₃ : ℝ) ^ (-p / 2) *
              vertFactorBound p false false true s₁ s₂ s₃ x.2.1 x.2.2) *
            ((s₁ : ℝ) ^ (-p) * (s₂ : ℝ) ^ (-p)) := by
        intro s₁ hs₁ s₂ hs₂ s₃ hs₃
        have b1 := stepBar_false_le hp0 hp1 ht (Finset.mem_Ico.mp hs₁).1 hi.1 hj.1
        have b2 := stepBar_false_le hp0 hp1 ht (Finset.mem_Ico.mp hs₂).1 hj.1 hk.1
        have b3 := stepBar_true_le (v := x.2.2) hp0 hp1 ht (Finset.mem_Ico.mp hs₃).1 hi.1
        have hv_nn : 0 ≤ vertFactorBound p false false true s₁ s₂ s₃ x.2.1 x.2.2 := by
          rw [vertFactorBound_def]
          exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
        calc stepBar p t false s₁ x.1 x.2.1 * stepBar p t false s₂ x.2.1 x.2.2 *
              stepBar p t true s₃ x.1 x.2.2 *
              vertFactorBound p false false true s₁ s₂ s₃ x.2.1 x.2.2
            ≤ ((Cp ^ 2 * (Real.log (t : ℝ)) ^ 2 *
                  (x.1 : ℝ) ^ (-cp p) * (x.2.1 : ℝ) ^ (-cp p) * (s₁ : ℝ) ^ (-p)) *
                (Cp ^ 2 * (Real.log (t : ℝ)) ^ 2 *
                  (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p) * (s₂ : ℝ) ^ (-p)) *
                (Cp * Real.log (t : ℝ) * (x.1 : ℝ) ^ (-cp p) * (s₃ : ℝ) ^ (-p / 2))) *
                vertFactorBound p false false true s₁ s₂ s₃ x.2.1 x.2.2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul b1 b2
                  (by rw [stepBar_def]; exact probEdgeBar_nonneg _ _ _ _ _)
                  (by positivity)) b3
                  (by rw [stepBar_def]; exact probVertBar_nonneg hp0 hp1 ht _ _)
                  (by positivity)) hv_nn
          _ = (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
                (((x.1 : ℝ) ^ (-cp p) * (x.1 : ℝ) ^ (-cp p)) *
                 ((x.2.1 : ℝ) ^ (-cp p) * (x.2.1 : ℝ) ^ (-cp p)) *
                 (x.2.2 : ℝ) ^ (-cp p))) *
                ((s₃ : ℝ) ^ (-p / 2) *
                  vertFactorBound p false false true s₁ s₂ s₃ x.2.1 x.2.2) *
                ((s₁ : ℝ) ^ (-p) * (s₂ : ℝ) ^ (-p)) := by dsimp [Cp]; ring
          _ = _ := by
              rw [rpow_neg_cp_mul_neg_cp hi_pos, rpow_neg_cp_mul_neg_cp hj_pos]
      calc ∑ s ∈ DistinctSteps t,
            stepBar p t false s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
              stepBar p t true s.2.2 x.1 x.2.2 *
              vertFactorBound p false false true s.1 s.2.1 s.2.2 x.2.1 x.2.2
          ≤ ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
              stepBar p t false s₁ x.1 x.2.1 * stepBar p t false s₂ x.2.1 x.2.2 *
                stepBar p t true s₃ x.1 x.2.2 *
                vertFactorBound p false false true s₁ s₂ s₃ x.2.1 x.2.2 :=
            step_sum_le_prod t _ fun s ↦ by
              simp only [vertFactorBound_def, stepBar_def]
              exact mul_nonneg (mul_nonneg (mul_nonneg (probEdgeBar_nonneg _ _ _ _ _)
                (probEdgeBar_nonneg _ _ _ _ _)) (probVertBar_nonneg hp0 hp1 ht _ _))
                (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
        _ ≤ ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
              (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
                ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-cp p))) *
                ((s₃ : ℝ) ^ (-p / 2) *
                  vertFactorBound p false false true s₁ s₂ s₃ x.2.1 x.2.2) *
                ((s₁ : ℝ) ^ (-p) * (s₂ : ℝ) ^ (-p)) :=
            Finset.sum_le_sum fun s₁ hs₁ ↦ Finset.sum_le_sum fun s₂ hs₂ ↦
              Finset.sum_le_sum fun s₃ hs₃ ↦ h_s s₁ hs₁ s₂ hs₂ s₃ hs₃
        _ = (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-cp p))) *
              (∑ s₃ ∈ Finset.Ico 1 t, (s₃ : ℝ) ^ (-p / 2) *
                (∑ d ∈ Finset.Icc 0 5,
                  paMeasure.real {ω | paNumVertices p s₃ ω + d = x.2.2 + 2})) *
              (∑ s ∈ Finset.Ico 1 t, (s : ℝ) ^ (-p)) ^ 2 := by
            simp only [vertFactorBound_def]
            simp_rw [mul_assoc, ← Finset.mul_sum]
            rw [Finset.sum_comm]
            have h13 : (∑ s₂ ∈ Finset.Ico 1 t, ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
                (s₃ : ℝ) ^ (-p / 2) * ((∑ d ∈ Finset.Icc 0 5,
                  paMeasure.real {ω | paNumVertices p s₃ ω + d = x.2.2 + 2}) *
                  ((s₁ : ℝ) ^ (-p) * (s₂ : ℝ) ^ (-p)))) =
              ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t, ∑ s₁ ∈ Finset.Ico 1 t,
                (s₃ : ℝ) ^ (-p / 2) * ((∑ d ∈ Finset.Icc 0 5,
                  paMeasure.real {ω | paNumVertices p s₃ ω + d = x.2.2 + 2}) *
                  ((s₁ : ℝ) ^ (-p) * (s₂ : ℝ) ^ (-p))) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            rw [h13]
            simp_rw [← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul]
            simp_rw [← Finset.mul_sum]
            simp only [sq, mul_assoc]
        _ ≤ (Cp ^ 5 * (Real.log (t : ℝ)) ^ 5 *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-cp p))) *
              (6 * (Ca1 * (x.2.2 : ℝ) ^ (-p / 2))) *
              (P1 * (t : ℝ) ^ (1 - p)) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (h_s1_arr 0) (by positivity))
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
                (Nat.cast_nonneg _) _) h_sp_sum 2) (by positivity) (by positivity)
        _ = (6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (Real.log (t : ℝ)) ^ 5 * (t : ℝ) ^ (2 * (1 - p))) *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) *
                ((x.2.2 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-p / 2))) := by
            rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ (1 - p)) 2, ← Real.rpow_mul ht_pos.le,
              Nat.cast_ofNat, mul_comm (1 - p) 2]
            ring
        _ = (6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (Real.log (t : ℝ)) ^ 5 * (t : ℝ) ^ (2 * (1 - p))) *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) *
                (x.2.2 : ℝ) ^ (-1 : ℝ)) := by
            rw [rpow_neg_cp_mul_neg_half_p hk_pos]
  have h_exp_eq : (t : ℝ) ^ (2 * (1 - p)) *
      ((t : ℝ) ^ (-3 * alpha p * (1 - p)) * (t : ℝ) ^ (1 - p)) =
      (t : ℝ) ^ (3 * alpha p) := by
    rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos,
      ← three_one_sub_p_sub_three_alpha (by linarith)]
    congr 1; ring
  calc 4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
        stepBar p t false s.1 x.1 x.2.1 * stepBar p t b₂ s.2.1 x.2.1 x.2.2 *
          stepBar p t b₃ s.2.2 x.1 x.2.2 *
          vertFactorBound p false b₂ b₃ s.1 s.2.1 s.2.2 x.2.1 x.2.2
      ≤ 4 * ((6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (Real.log (t : ℝ)) ^ 5 * (t : ℝ) ^ (2 * (1 - p))) *
          ∑ x ∈ T2Set p t,
            (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-(2 - p)) * (x.2.2 : ℝ) ^ (-1 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_four
        exact (Finset.sum_le_sum h_x).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * ((6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (Real.log (t : ℝ)) ^ 5 * (t : ℝ) ^ (2 * (1 - p))) *
          (L2 ^ 2 * P2 * (t : ℝ) ^ (-3 * alpha p * (1 - p)) * (t : ℝ) ^ (1 - p) *
            (Real.log (t : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sum_T2Set_term1a_le hp0 hp1 ht) (by positivity)) zero_le_four
    _ = (4 * 6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (L2 ^ 2 * P2)) *
          (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 7 := by
        calc 4 * ((6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (Real.log (t : ℝ)) ^ 5 *
              (t : ℝ) ^ (2 * (1 - p))) *
              (L2 ^ 2 * P2 * (t : ℝ) ^ (-3 * alpha p * (1 - p)) * (t : ℝ) ^ (1 - p) *
                (Real.log (t : ℝ)) ^ 2))
            = (4 * 6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (L2 ^ 2 * P2)) *
                ((t : ℝ) ^ (2 * (1 - p)) *
                  ((t : ℝ) ^ (-3 * alpha p * (1 - p)) * (t : ℝ) ^ (1 - p))) *
                (Real.log (t : ℝ)) ^ 7 := by ring
          _ = _ := by rw [h_exp_eq]
    _ ≤ (4 * 6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (L2 ^ 2 * P2)) *
          ((1 / (Real.log 2) ^ (8 - 7)) * (t : ℝ) ^ (3 * alpha p) *
            (Real.log (t : ℝ)) ^ 8) := by
        rw [mul_assoc (4 * 6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (L2 ^ 2 * P2))]
        refine mul_le_mul_of_nonneg_left
          (rpow_mul_log_pow_le_target (m := 7) ht le_rfl (by omega)) (by positivity)
    _ = (4 * 6 * Ca1 * Cp ^ 5 * P1 ^ 2 * (L2 ^ 2 * P2) * (1 / Real.log 2)) *
          (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
        rw [show (8 - 7 : ℕ) = 1 from rfl, pow_one]; ring

/-- Bound on Term 2 (`true, false, true` or `true, true, false`, `eq:t22bound`). -/
lemma sum_T2_term2_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} (ht : 2 ≤ t)
    {Ca2 : ℝ} (hCa2 : 0 < Ca2)
    (h_arr2 : ∀ (t d₁ d₂ j k : ℕ), 2 ≤ t → d₁ ≤ 5 → d₂ ≤ 5 → 1 ≤ j → j < k →
      ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t,
        (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
          paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = j + 2} ∩
            {ω | paNumVertices p s₂ ω + d₂ = k + 2}) ≤
        Ca2 * (j : ℝ) ^ (-p / 2) * (k : ℝ) ^ (-p / 2))
    (b₂ b₃ : Bool) (hcase : (b₂ = false ∧ b₃ = true) ∨ (b₂ = true ∧ b₃ = false)) :
    4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
        stepBar p t true s.1 x.1 x.2.1 * stepBar p t b₂ s.2.1 x.2.1 x.2.2 *
          stepBar p t b₃ s.2.2 x.1 x.2.2 *
          vertFactorBound p true b₂ b₃ s.1 s.2.1 s.2.2 x.2.1 x.2.2 ≤
      (4 * 36 * Ca2 * constCp p ^ 4 * (1 + 1 / (1 - p)) *
          ((1 + 1 / (1 - p)) * (1 + 2 / Real.log 2) ^ 2) * (1 / (Real.log 2) ^ 2)) *
        (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
  let L2 : ℝ := 1 + 2 / Real.log 2
  let P1 : ℝ := 1 + 1 / (1 - p)
  let Cp : ℝ := constCp p
  have hL2 : 0 < L2 := l2_pos
  have hP1 : 0 < P1 := p1_pos hp1
  have hCp : 0 < Cp := constCp_pos hp0.le hp1.le
  have ht1 : 1 ≤ t := by omega
  have hlogt_pos : 0 < Real.log (t : ℝ) := log_pos_of_two_le ht
  have h_sp_sum := sum_ico_rpow_neg_le hp0 hp1 ht1
  have h_x : ∀ x ∈ T2Set p t,
      (∑ s ∈ DistinctSteps t,
        stepBar p t true s.1 x.1 x.2.1 * stepBar p t b₂ s.2.1 x.2.1 x.2.2 *
          stepBar p t b₃ s.2.2 x.1 x.2.2 *
          vertFactorBound p true b₂ b₃ s.1 s.2.1 s.2.2 x.2.1 x.2.2) ≤
      (36 * Ca2 * Cp ^ 4 * P1 * (Real.log (t : ℝ)) ^ 4 * (t : ℝ) ^ (1 - p)) *
        ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-1 : ℝ)) := by
    intro x hx
    obtain ⟨hi, hj, hk, _, hjk⟩ := mem_t2Set_bounds hx
    have hi_pos : (0 : ℝ) < x.1 := Nat.cast_pos.mpr hi.1
    have hj_pos : (0 : ℝ) < x.2.1 := Nat.cast_pos.mpr hj.1
    have hk_pos : (0 : ℝ) < x.2.2 := Nat.cast_pos.mpr hk.1
    have h_s2_arr : ∑ sr₁ ∈ Finset.Ico 1 t, ∑ sr₂ ∈ Finset.Ico 1 t,
          (sr₁ : ℝ) ^ (-p / 2) * (sr₂ : ℝ) ^ (-p / 2) *
            (∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
              paMeasure.real ({ω | paNumVertices p sr₁ ω + d₁ = x.2.1 + 2} ∩
                {ω | paNumVertices p sr₂ ω + d₂ = x.2.2 + 2})) ≤
        36 * (Ca2 * (x.2.1 : ℝ) ^ (-p / 2) * (x.2.2 : ℝ) ^ (-p / 2)) := by
      simp_rw [Finset.mul_sum]
      have hswap1 : ∀ sr₁ : ℕ, (∑ sr₂ ∈ Finset.Ico 1 t, ∑ d₁ ∈ Finset.Icc 0 5,
          ∑ d₂ ∈ Finset.Icc 0 5, (sr₁ : ℝ) ^ (-p / 2) * (sr₂ : ℝ) ^ (-p / 2) *
            paMeasure.real ({ω | paNumVertices p sr₁ ω + d₁ = x.2.1 + 2} ∩
              {ω | paNumVertices p sr₂ ω + d₂ = x.2.2 + 2})) =
        ∑ d₁ ∈ Finset.Icc 0 5, ∑ sr₂ ∈ Finset.Ico 1 t, ∑ d₂ ∈ Finset.Icc 0 5,
          (sr₁ : ℝ) ^ (-p / 2) * (sr₂ : ℝ) ^ (-p / 2) *
            paMeasure.real ({ω | paNumVertices p sr₁ ω + d₁ = x.2.1 + 2} ∩
              {ω | paNumVertices p sr₂ ω + d₂ = x.2.2 + 2}) := fun _ ↦ Finset.sum_comm
      simp_rw [hswap1]
      rw [Finset.sum_comm]
      have hcard6 : ((Finset.Icc 0 5).card : ℝ) = 6 := by simp
      have hswap2 : ∀ d₁ : ℕ,
          (∑ sr₁ ∈ Finset.Ico 1 t, ∑ sr₂ ∈ Finset.Ico 1 t, ∑ d₂ ∈ Finset.Icc 0 5,
            (sr₁ : ℝ) ^ (-p / 2) * (sr₂ : ℝ) ^ (-p / 2) *
              paMeasure.real ({ω | paNumVertices p sr₁ ω + d₁ = x.2.1 + 2} ∩
                {ω | paNumVertices p sr₂ ω + d₂ = x.2.2 + 2})) =
          ∑ d₂ ∈ Finset.Icc 0 5, ∑ sr₁ ∈ Finset.Ico 1 t, ∑ sr₂ ∈ Finset.Ico 1 t,
            (sr₁ : ℝ) ^ (-p / 2) * (sr₂ : ℝ) ^ (-p / 2) *
              paMeasure.real ({ω | paNumVertices p sr₁ ω + d₁ = x.2.1 + 2} ∩
                {ω | paNumVertices p sr₂ ω + d₂ = x.2.2 + 2}) := by
        intro d₁
        calc ∑ sr₁ ∈ Finset.Ico 1 t, ∑ sr₂ ∈ Finset.Ico 1 t, ∑ d₂ ∈ Finset.Icc 0 5,
              (sr₁ : ℝ) ^ (-p / 2) * (sr₂ : ℝ) ^ (-p / 2) *
                paMeasure.real ({ω | paNumVertices p sr₁ ω + d₁ = x.2.1 + 2} ∩
                  {ω | paNumVertices p sr₂ ω + d₂ = x.2.2 + 2})
            = ∑ sr₁ ∈ Finset.Ico 1 t, ∑ d₂ ∈ Finset.Icc 0 5, ∑ sr₂ ∈ Finset.Ico 1 t,
                (sr₁ : ℝ) ^ (-p / 2) * (sr₂ : ℝ) ^ (-p / 2) *
                  paMeasure.real ({ω | paNumVertices p sr₁ ω + d₁ = x.2.1 + 2} ∩
                    {ω | paNumVertices p sr₂ ω + d₂ = x.2.2 + 2}) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_comm
      simp_rw [hswap2]
      calc ∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
            ∑ sr₁ ∈ Finset.Ico 1 t, ∑ sr₂ ∈ Finset.Ico 1 t,
              (sr₁ : ℝ) ^ (-p / 2) * (sr₂ : ℝ) ^ (-p / 2) *
                paMeasure.real ({ω | paNumVertices p sr₁ ω + d₁ = x.2.1 + 2} ∩
                  {ω | paNumVertices p sr₂ ω + d₂ = x.2.2 + 2})
          ≤ ∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
              Ca2 * (x.2.1 : ℝ) ^ (-p / 2) * (x.2.2 : ℝ) ^ (-p / 2) :=
            Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦
              h_arr2 t d₁ d₂ x.2.1 x.2.2 ht (Finset.mem_Icc.mp hd₁).2
                (Finset.mem_Icc.mp hd₂).2 hj.1 hjk
        _ = 36 * (Ca2 * (x.2.1 : ℝ) ^ (-p / 2) * (x.2.2 : ℝ) ^ (-p / 2)) := by
            simp only [Finset.sum_const, nsmul_eq_mul, hcard6]; ring
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h_s : ∀ s₁ ∈ Finset.Ico 1 t, ∀ s₂ ∈ Finset.Ico 1 t, ∀ s₃ ∈ Finset.Ico 1 t,
          stepBar p t true s₁ x.1 x.2.1 * stepBar p t false s₂ x.2.1 x.2.2 *
            stepBar p t true s₃ x.1 x.2.2 *
            vertFactorBound p true false true s₁ s₂ s₃ x.2.1 x.2.2 ≤
          (Cp ^ 4 * (Real.log (t : ℝ)) ^ 4 *
            ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p))) *
            ((s₁ : ℝ) ^ (-p / 2) * (s₃ : ℝ) ^ (-p / 2) *
              vertFactorBound p true false true s₁ s₂ s₃ x.2.1 x.2.2) *
            (s₂ : ℝ) ^ (-p) := by
        intro s₁ hs₁ s₂ hs₂ s₃ hs₃
        have b1 := stepBar_true_le (v := x.2.1) hp0 hp1 ht (Finset.mem_Ico.mp hs₁).1 hi.1
        have b2 := stepBar_false_le hp0 hp1 ht (Finset.mem_Ico.mp hs₂).1 hj.1 hk.1
        have b3 := stepBar_true_le (v := x.2.2) hp0 hp1 ht (Finset.mem_Ico.mp hs₃).1 hi.1
        have hv_nn : 0 ≤ vertFactorBound p true false true s₁ s₂ s₃ x.2.1 x.2.2 := by
          rw [vertFactorBound_def]
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
        calc stepBar p t true s₁ x.1 x.2.1 * stepBar p t false s₂ x.2.1 x.2.2 *
              stepBar p t true s₃ x.1 x.2.2 *
              vertFactorBound p true false true s₁ s₂ s₃ x.2.1 x.2.2
            ≤ ((Cp * Real.log (t : ℝ) * (x.1 : ℝ) ^ (-cp p) * (s₁ : ℝ) ^ (-p / 2)) *
                (Cp ^ 2 * (Real.log (t : ℝ)) ^ 2 *
                  (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p) * (s₂ : ℝ) ^ (-p)) *
                (Cp * Real.log (t : ℝ) * (x.1 : ℝ) ^ (-cp p) * (s₃ : ℝ) ^ (-p / 2))) *
                vertFactorBound p true false true s₁ s₂ s₃ x.2.1 x.2.2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul b1 b2
                  (by rw [stepBar_def]; exact probEdgeBar_nonneg _ _ _ _ _)
                  (by positivity)) b3
                  (by rw [stepBar_def]; exact probVertBar_nonneg hp0 hp1 ht _ _)
                  (by positivity)) hv_nn
          _ = (Cp ^ 4 * (Real.log (t : ℝ)) ^ 4 *
                (((x.1 : ℝ) ^ (-cp p) * (x.1 : ℝ) ^ (-cp p)) *
                 (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p))) *
                ((s₁ : ℝ) ^ (-p / 2) * (s₃ : ℝ) ^ (-p / 2) *
                  vertFactorBound p true false true s₁ s₂ s₃ x.2.1 x.2.2) *
                (s₂ : ℝ) ^ (-p) := by dsimp [Cp]; ring
          _ = _ := by rw [rpow_neg_cp_mul_neg_cp hi_pos]
      calc ∑ s ∈ DistinctSteps t,
            stepBar p t true s.1 x.1 x.2.1 * stepBar p t false s.2.1 x.2.1 x.2.2 *
              stepBar p t true s.2.2 x.1 x.2.2 *
              vertFactorBound p true false true s.1 s.2.1 s.2.2 x.2.1 x.2.2
          ≤ ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
              stepBar p t true s₁ x.1 x.2.1 * stepBar p t false s₂ x.2.1 x.2.2 *
                stepBar p t true s₃ x.1 x.2.2 *
                vertFactorBound p true false true s₁ s₂ s₃ x.2.1 x.2.2 :=
            step_sum_le_prod t _ fun s ↦ by
              simp only [vertFactorBound_def, stepBar_def]
              exact mul_nonneg (mul_nonneg (mul_nonneg (probVertBar_nonneg hp0 hp1 ht _ _)
                (probEdgeBar_nonneg _ _ _ _ _)) (probVertBar_nonneg hp0 hp1 ht _ _))
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
        _ ≤ ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
              (Cp ^ 4 * (Real.log (t : ℝ)) ^ 4 *
                ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p))) *
                ((s₁ : ℝ) ^ (-p / 2) * (s₃ : ℝ) ^ (-p / 2) *
                  vertFactorBound p true false true s₁ s₂ s₃ x.2.1 x.2.2) *
                (s₂ : ℝ) ^ (-p) :=
            Finset.sum_le_sum fun s₁ hs₁ ↦ Finset.sum_le_sum fun s₂ hs₂ ↦
              Finset.sum_le_sum fun s₃ hs₃ ↦ h_s s₁ hs₁ s₂ hs₂ s₃ hs₃
        _ = (Cp ^ 4 * (Real.log (t : ℝ)) ^ 4 *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p))) *
              (∑ s₁ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
                (s₁ : ℝ) ^ (-p / 2) * (s₃ : ℝ) ^ (-p / 2) *
                  (∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
                    paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = x.2.1 + 2} ∩
                      {ω | paNumVertices p s₃ ω + d₂ = x.2.2 + 2}))) *
              (∑ s ∈ Finset.Ico 1 t, (s : ℝ) ^ (-p)) := by
            simp only [vertFactorBound_def]
            simp_rw [mul_assoc, ← Finset.mul_sum]
            have h13 : (∑ s₁ ∈ Finset.Ico 1 t, (s₁ : ℝ) ^ (-p / 2) *
                ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
                  (s₃ : ℝ) ^ (-p / 2) *
                    ((∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
                      paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = x.2.1 + 2} ∩
                        {ω | paNumVertices p s₃ ω + d₂ = x.2.2 + 2})) *
                      (s₂ : ℝ) ^ (-p))) =
              ∑ s₁ ∈ Finset.Ico 1 t, (s₁ : ℝ) ^ (-p / 2) *
                ∑ s₃ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t,
                  (s₃ : ℝ) ^ (-p / 2) *
                    ((∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
                      paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = x.2.1 + 2} ∩
                        {ω | paNumVertices p s₃ ω + d₂ = x.2.2 + 2})) *
                      (s₂ : ℝ) ^ (-p)) :=
              Finset.sum_congr rfl fun _ _ ↦ congr_arg _ Finset.sum_comm
            rw [h13]
            simp_rw [← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul]
            have hpull : (∑ s₁ ∈ Finset.Ico 1 t, (s₁ : ℝ) ^ (-p / 2) *
                ((∑ s₃ ∈ Finset.Ico 1 t, (s₃ : ℝ) ^ (-p / 2) *
                  (∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
                    paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = x.2.1 + 2} ∩
                      {ω | paNumVertices p s₃ ω + d₂ = x.2.2 + 2}))) *
                  (∑ i ∈ Finset.Ico 1 t, (i : ℝ) ^ (-p)))) =
              (∑ s₁ ∈ Finset.Ico 1 t, (s₁ : ℝ) ^ (-p / 2) *
                (∑ s₃ ∈ Finset.Ico 1 t, (s₃ : ℝ) ^ (-p / 2) *
                  (∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
                    paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = x.2.1 + 2} ∩
                      {ω | paNumVertices p s₃ ω + d₂ = x.2.2 + 2})))) *
                (∑ i ∈ Finset.Ico 1 t, (i : ℝ) ^ (-p)) := by
              rw [Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm, ← Finset.sum_mul]
            rw [hpull]
            simp only [mul_assoc]
        _ ≤ (Cp ^ 4 * (Real.log (t : ℝ)) ^ 4 *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p))) *
              (36 * (Ca2 * (x.2.1 : ℝ) ^ (-p / 2) * (x.2.2 : ℝ) ^ (-p / 2))) *
              (P1 * (t : ℝ) ^ (1 - p)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h_s2_arr (by positivity))
              h_sp_sum (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (by positivity)
        _ = (36 * Ca2 * Cp ^ 4 * P1 * (Real.log (t : ℝ)) ^ 4 * (t : ℝ) ^ (1 - p)) *
              ((x.1 : ℝ) ^ (-(2 - p)) *
                ((x.2.1 : ℝ) ^ (-cp p) * (x.2.1 : ℝ) ^ (-p / 2)) *
                ((x.2.2 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-p / 2))) := by ring
        _ = (36 * Ca2 * Cp ^ 4 * P1 * (Real.log (t : ℝ)) ^ 4 * (t : ℝ) ^ (1 - p)) *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) *
                (x.2.2 : ℝ) ^ (-1 : ℝ)) := by
            rw [rpow_neg_cp_mul_neg_half_p hj_pos, rpow_neg_cp_mul_neg_half_p hk_pos]
    · have h_s : ∀ s₁ ∈ Finset.Ico 1 t, ∀ s₂ ∈ Finset.Ico 1 t, ∀ s₃ ∈ Finset.Ico 1 t,
          stepBar p t true s₁ x.1 x.2.1 * stepBar p t true s₂ x.2.1 x.2.2 *
            stepBar p t false s₃ x.1 x.2.2 *
            vertFactorBound p true true false s₁ s₂ s₃ x.2.1 x.2.2 ≤
          (Cp ^ 4 * (Real.log (t : ℝ)) ^ 4 *
            ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p))) *
            ((s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
              vertFactorBound p true true false s₁ s₂ s₃ x.2.1 x.2.2) *
            (s₃ : ℝ) ^ (-p) := by
        intro s₁ hs₁ s₂ hs₂ s₃ hs₃
        have b1 := stepBar_true_le (v := x.2.1) hp0 hp1 ht (Finset.mem_Ico.mp hs₁).1 hi.1
        have b2 := stepBar_true_le (v := x.2.2) hp0 hp1 ht (Finset.mem_Ico.mp hs₂).1 hj.1
        have b3 := stepBar_false_le hp0 hp1 ht (Finset.mem_Ico.mp hs₃).1 hi.1 hk.1
        have hv_nn : 0 ≤ vertFactorBound p true true false s₁ s₂ s₃ x.2.1 x.2.2 := by
          rw [vertFactorBound_def]
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
        calc stepBar p t true s₁ x.1 x.2.1 * stepBar p t true s₂ x.2.1 x.2.2 *
              stepBar p t false s₃ x.1 x.2.2 *
              vertFactorBound p true true false s₁ s₂ s₃ x.2.1 x.2.2
            ≤ ((Cp * Real.log (t : ℝ) * (x.1 : ℝ) ^ (-cp p) * (s₁ : ℝ) ^ (-p / 2)) *
                (Cp * Real.log (t : ℝ) * (x.2.1 : ℝ) ^ (-cp p) * (s₂ : ℝ) ^ (-p / 2)) *
                (Cp ^ 2 * (Real.log (t : ℝ)) ^ 2 *
                  (x.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p) * (s₃ : ℝ) ^ (-p))) *
                vertFactorBound p true true false s₁ s₂ s₃ x.2.1 x.2.2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul b1 b2
                  (by rw [stepBar_def]; exact probVertBar_nonneg hp0 hp1 ht _ _)
                  (by positivity)) b3
                  (by rw [stepBar_def]; exact probEdgeBar_nonneg _ _ _ _ _)
                  (by positivity)) hv_nn
          _ = (Cp ^ 4 * (Real.log (t : ℝ)) ^ 4 *
                (((x.1 : ℝ) ^ (-cp p) * (x.1 : ℝ) ^ (-cp p)) *
                 (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p))) *
                ((s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                  vertFactorBound p true true false s₁ s₂ s₃ x.2.1 x.2.2) *
                (s₃ : ℝ) ^ (-p) := by dsimp [Cp]; ring
          _ = _ := by rw [rpow_neg_cp_mul_neg_cp hi_pos]
      calc ∑ s ∈ DistinctSteps t,
            stepBar p t true s.1 x.1 x.2.1 * stepBar p t true s.2.1 x.2.1 x.2.2 *
              stepBar p t false s.2.2 x.1 x.2.2 *
              vertFactorBound p true true false s.1 s.2.1 s.2.2 x.2.1 x.2.2
          ≤ ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
              stepBar p t true s₁ x.1 x.2.1 * stepBar p t true s₂ x.2.1 x.2.2 *
                stepBar p t false s₃ x.1 x.2.2 *
                vertFactorBound p true true false s₁ s₂ s₃ x.2.1 x.2.2 :=
            step_sum_le_prod t _ fun s ↦ by
              simp only [vertFactorBound_def, stepBar_def]
              exact mul_nonneg (mul_nonneg (mul_nonneg (probVertBar_nonneg hp0 hp1 ht _ _)
                (probVertBar_nonneg hp0 hp1 ht _ _)) (probEdgeBar_nonneg _ _ _ _ _))
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
        _ ≤ ∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t, ∑ s₃ ∈ Finset.Ico 1 t,
              (Cp ^ 4 * (Real.log (t : ℝ)) ^ 4 *
                ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p))) *
                ((s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                  vertFactorBound p true true false s₁ s₂ s₃ x.2.1 x.2.2) *
                (s₃ : ℝ) ^ (-p) :=
            Finset.sum_le_sum fun s₁ hs₁ ↦ Finset.sum_le_sum fun s₂ hs₂ ↦
              Finset.sum_le_sum fun s₃ hs₃ ↦ h_s s₁ hs₁ s₂ hs₂ s₃ hs₃
        _ = (Cp ^ 4 * (Real.log (t : ℝ)) ^ 4 *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p))) *
              (∑ s₁ ∈ Finset.Ico 1 t, ∑ s₂ ∈ Finset.Ico 1 t,
                (s₁ : ℝ) ^ (-p / 2) * (s₂ : ℝ) ^ (-p / 2) *
                  (∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
                    paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = x.2.1 + 2} ∩
                      {ω | paNumVertices p s₂ ω + d₂ = x.2.2 + 2}))) *
              (∑ s ∈ Finset.Ico 1 t, (s : ℝ) ^ (-p)) := by
            simp only [vertFactorBound_def]
            simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul]
            have hpull : (∑ s₁ ∈ Finset.Ico 1 t, (s₁ : ℝ) ^ (-p / 2) *
                ((∑ s₂ ∈ Finset.Ico 1 t, (s₂ : ℝ) ^ (-p / 2) *
                  (∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
                    paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = x.2.1 + 2} ∩
                      {ω | paNumVertices p s₂ ω + d₂ = x.2.2 + 2}))) *
                  (∑ i ∈ Finset.Ico 1 t, (i : ℝ) ^ (-p)))) =
              (∑ s₁ ∈ Finset.Ico 1 t, (s₁ : ℝ) ^ (-p / 2) *
                (∑ s₂ ∈ Finset.Ico 1 t, (s₂ : ℝ) ^ (-p / 2) *
                  (∑ d₁ ∈ Finset.Icc 0 5, ∑ d₂ ∈ Finset.Icc 0 5,
                    paMeasure.real ({ω | paNumVertices p s₁ ω + d₁ = x.2.1 + 2} ∩
                      {ω | paNumVertices p s₂ ω + d₂ = x.2.2 + 2})))) *
                (∑ i ∈ Finset.Ico 1 t, (i : ℝ) ^ (-p)) := by
              rw [Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm, ← Finset.sum_mul]
            rw [hpull]
            simp only [mul_assoc]
        _ ≤ (Cp ^ 4 * (Real.log (t : ℝ)) ^ 4 *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-cp p))) *
              (36 * (Ca2 * (x.2.1 : ℝ) ^ (-p / 2) * (x.2.2 : ℝ) ^ (-p / 2))) *
              (P1 * (t : ℝ) ^ (1 - p)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h_s2_arr (by positivity))
              h_sp_sum (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (by positivity)
        _ = (36 * Ca2 * Cp ^ 4 * P1 * (Real.log (t : ℝ)) ^ 4 * (t : ℝ) ^ (1 - p)) *
              ((x.1 : ℝ) ^ (-(2 - p)) *
                ((x.2.1 : ℝ) ^ (-cp p) * (x.2.1 : ℝ) ^ (-p / 2)) *
                ((x.2.2 : ℝ) ^ (-cp p) * (x.2.2 : ℝ) ^ (-p / 2))) := by ring
        _ = (36 * Ca2 * Cp ^ 4 * P1 * (Real.log (t : ℝ)) ^ 4 * (t : ℝ) ^ (1 - p)) *
              ((x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) *
                (x.2.2 : ℝ) ^ (-1 : ℝ)) := by
            rw [rpow_neg_cp_mul_neg_half_p hj_pos, rpow_neg_cp_mul_neg_half_p hk_pos]
  calc 4 * ∑ x ∈ T2Set p t, ∑ s ∈ DistinctSteps t,
        stepBar p t true s.1 x.1 x.2.1 * stepBar p t b₂ s.2.1 x.2.1 x.2.2 *
          stepBar p t b₃ s.2.2 x.1 x.2.2 *
          vertFactorBound p true b₂ b₃ s.1 s.2.1 s.2.2 x.2.1 x.2.2
      ≤ 4 * ((36 * Ca2 * Cp ^ 4 * P1 * (Real.log (t : ℝ)) ^ 4 * (t : ℝ) ^ (1 - p)) *
          ∑ x ∈ T2Set p t,
            (x.1 : ℝ) ^ (-(2 - p)) * (x.2.1 : ℝ) ^ (-1 : ℝ) * (x.2.2 : ℝ) ^ (-1 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_four
        exact (Finset.sum_le_sum h_x).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * ((36 * Ca2 * Cp ^ 4 * P1 * (Real.log (t : ℝ)) ^ 4 * (t : ℝ) ^ (1 - p)) *
          (P1 * L2 ^ 2 * (Real.log (t : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sum_T2Set_term2_le hp0 hp1 ht) (by positivity)) zero_le_four
    _ = (4 * 36 * Ca2 * Cp ^ 4 * P1 * (P1 * L2 ^ 2)) *
          (t : ℝ) ^ (1 - p) * (Real.log (t : ℝ)) ^ 6 := by ring
    _ ≤ (4 * 36 * Ca2 * Cp ^ 4 * P1 * (P1 * L2 ^ 2)) *
          ((1 / (Real.log 2) ^ (8 - 6)) * (t : ℝ) ^ (3 * alpha p) *
            (Real.log (t : ℝ)) ^ 8) := by
        rw [mul_assoc (4 * 36 * Ca2 * Cp ^ 4 * P1 * (P1 * L2 ^ 2))]
        refine mul_le_mul_of_nonneg_left
          (rpow_mul_log_pow_le_target (m := 6) ht (one_sub_p_le_three_alpha hp0 hp1) (by omega))
          (by positivity)
    _ = (4 * 36 * Ca2 * Cp ^ 4 * P1 * (P1 * L2 ^ 2) * (1 / (Real.log 2) ^ 2)) *
          (t : ℝ) ^ (3 * alpha p) * (Real.log (t : ℝ)) ^ 8 := by
        rw [show (8 - 6 : ℕ) = 2 from rfl]; ring

end Papers.arxiv_1901_02486
