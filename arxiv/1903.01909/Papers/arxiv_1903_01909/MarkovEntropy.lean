module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Daniel Valenzuela,
   Gonzalo Navarro, Simon J. Puglisi, "Lempel-Ziv-like Parsing in Small Space",
   arXiv:1903.01909, https://arxiv.org/abs/1903.01909. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_1903_01909.Encoding

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical Entropy, Information Inequalities, and Markov Sources

This module provides the information-theoretic foundation for Kosolobov, Valenzuela, Navarro,
and Puglisi, "Lempel--Ziv-like Parsing in Small Space" (`arXiv:1903.01909`, Sections 2 & 4):

- Elementary information inequalities: Gibbs' inequality (`gibbs_inequality`), Jensen bounds for
  `log₂` (`sum_logb_two_le`) and `x ↦ log₂(log₂ x + 1)` (`sum_logb_logb_add_one_le`), subadditivity
  of joint discrete entropy (`entropy_subadditive`), and the geometric length-entropy bound
  (`length_entropy_le`).
- Zeroth- and `k`th-order empirical entropy (`empiricalEntropy0`, `empiricalEntropy`) and context
  follower strings (`contextFollowers`).
- `k`th-order Markov processes (`MarkovProcess`, `MarkovProcess.emitProb`,
  `MarkovProcess.condProb`), the Markov suffix-invariance property, and the chain-rule
  factorization over arbitrary parsings.
-/

public section

namespace Papers.arxiv_1903_01909

/-! ## Elementary logarithmic, Gibbs, and Jensen inequalities -/

section InfoInequalities

private theorem log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

/-- Fundamental upper bound `log₂ x ≤ (x - 1) / log 2` for `x > 0`. -/
theorem logb_two_le_div_log_two {x : ℝ} (hx : 0 < x) :
    Real.logb 2 x ≤ (x - 1) / Real.log 2 := by
  rw [Real.logb]
  exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hx) log_two_pos.le

/-- **Gibbs' inequality (nonnegativity of KL divergence)**: for nonnegative weights `w` with sum
`W` and sub-probability distribution `q` (`∑ q ≤ 1`, positive wherever `w > 0`),
`∑ w_i log₂(W / w_i) ≤ ∑ w_i log₂(1 / q_i)`. -/
theorem gibbs_inequality {ι : Type*} (s : Finset ι) (w q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hq : ∀ i ∈ s, 0 ≤ q i) (hsumq : ∑ i ∈ s, q i ≤ 1)
    (hpos : ∀ i ∈ s, 0 < w i → 0 < q i) :
    ∑ i ∈ s, w i * Real.logb 2 ((∑ j ∈ s, w j) / w i) ≤
      ∑ i ∈ s, w i * Real.logb 2 (1 / q i) := by
  set W := ∑ j ∈ s, w j
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg hw
  suffices hdiff : ∑ i ∈ s, (w i * Real.logb 2 (W / w i) - w i * Real.logb 2 (1 / q i)) ≤ 0 by
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hterm : ∀ i ∈ s,
      w i * Real.logb 2 (W / w i) - w i * Real.logb 2 (1 / q i) ≤
        (W * q i - w i) / Real.log 2 := by
    intro i hi
    rcases eq_or_lt_of_le (hw i hi) with hw0 | hwpos
    · rw [← hw0]
      simp only [zero_mul, sub_self, sub_zero]
      exact div_nonneg (mul_nonneg hW_nonneg (hq i hi)) log_two_pos.le
    · have hWpos : 0 < W := lt_of_lt_of_le hwpos (Finset.single_le_sum hw hi)
      have hqpos : 0 < q i := hpos i hi hwpos
      have hratio : 0 < W * q i / w i := by positivity
      have hlog_eq : Real.logb 2 (W / w i) - Real.logb 2 (1 / q i) =
          Real.logb 2 (W * q i / w i) := by
        rw [← Real.logb_div (by positivity) (by positivity)]
        congr 1
        field_simp
      calc w i * Real.logb 2 (W / w i) - w i * Real.logb 2 (1 / q i)
          = w i * (Real.logb 2 (W / w i) - Real.logb 2 (1 / q i)) := by ring
        _ = w i * Real.logb 2 (W * q i / w i) := by rw [hlog_eq]
        _ ≤ w i * ((W * q i / w i - 1) / Real.log 2) :=
            mul_le_mul_of_nonneg_left (logb_two_le_div_log_two hratio) hwpos.le
        _ = (W * q i - w i) / Real.log 2 := by
            field_simp [hwpos.ne', log_two_pos.ne']
  calc ∑ i ∈ s, (w i * Real.logb 2 (W / w i) - w i * Real.logb 2 (1 / q i))
      ≤ ∑ i ∈ s, (W * q i - w i) / Real.log 2 := Finset.sum_le_sum hterm
    _ = (W * (∑ i ∈ s, q i) - W) / Real.log 2 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = W * ((∑ i ∈ s, q i) - 1) / Real.log 2 := by ring
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hW_nonneg (by linarith)) log_two_pos.le

/-- **Jensen's inequality for `log₂`**: for a nonempty finite set `s` and positive values `f`,
`∑_{i ∈ s} log₂(f i) ≤ |s| log₂((∑_{i ∈ s} f i) / |s|)`. -/
theorem sum_logb_two_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    ∑ i ∈ s, Real.logb 2 (f i) ≤
      (s.card : ℝ) * Real.logb 2 ((∑ i ∈ s, f i) / s.card) := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have hsum : 0 < ∑ i ∈ s, f i := Finset.sum_pos hf hs
  set avg := (∑ i ∈ s, f i) / s.card
  have havg : 0 < avg := div_pos hsum hcard
  suffices hdiff : ∑ i ∈ s, (Real.logb 2 (f i) - Real.logb 2 avg) ≤ 0 by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hdiff
    linarith
  calc ∑ i ∈ s, (Real.logb 2 (f i) - Real.logb 2 avg)
      = ∑ i ∈ s, Real.logb 2 (f i / avg) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Real.logb_div (hf i hi).ne' havg.ne']
    _ ≤ ∑ i ∈ s, (f i / avg - 1) / Real.log 2 :=
        Finset.sum_le_sum fun i hi => logb_two_le_div_log_two (div_pos (hf i hi) havg)
    _ = ((∑ i ∈ s, f i) / avg - s.card) / Real.log 2 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
          nsmul_eq_mul, mul_one]
    _ = 0 := by
        have : (∑ i ∈ s, f i) / avg = s.card := by
          simp only [avg]
          field_simp [hsum.ne', hcard.ne']
        rw [this, sub_self, zero_div]

/-- **Jensen's inequality for `x ↦ log₂(log₂ x + 1)`** on `[1, ∞)`. -/
theorem sum_logb_logb_add_one_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    ∑ i ∈ s, Real.logb 2 (Real.logb 2 (f i) + 1) ≤
      (s.card : ℝ) * Real.logb 2 (Real.logb 2 ((∑ i ∈ s, f i) / s.card) + 1) := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have hfpos : ∀ i ∈ s, 0 < f i := fun i hi => lt_of_lt_of_le zero_lt_one (hf i hi)
  have hgpos : ∀ i ∈ s, 0 < Real.logb 2 (f i) + 1 := fun i hi => by
    have h0 : 0 ≤ Real.logb 2 (f i) := Real.logb_nonneg (by norm_num) (hf i hi)
    linarith
  have h1 := sum_logb_two_le hs (fun i => Real.logb 2 (f i) + 1) hgpos
  have h2 := sum_logb_two_le hs f hfpos
  have havg_pos : 0 < (∑ i ∈ s, (Real.logb 2 (f i) + 1)) / s.card :=
    div_pos (Finset.sum_pos hgpos hs) hcard
  have havg_le : (∑ i ∈ s, (Real.logb 2 (f i) + 1)) / s.card ≤
      Real.logb 2 ((∑ i ∈ s, f i) / s.card) + 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      add_div, div_self hcard.ne']
    have : (∑ i ∈ s, Real.logb 2 (f i)) / s.card ≤ Real.logb 2 ((∑ i ∈ s, f i) / s.card) :=
      (div_le_iff₀ hcard).2 (by simpa [mul_comm] using h2)
    linarith
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hcard.le)
  exact Real.logb_le_logb_of_le (by norm_num) havg_pos havg_le

/-- Entropy is bounded above by the logarithm of the support cardinality. -/
theorem sum_mul_logb_div_le_mul_logb_card {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * Real.logb 2 ((∑ j ∈ s, w j) / w i) ≤
      (∑ j ∈ s, w j) * Real.logb 2 s.card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have hg := gibbs_inequality s w (fun _ => (1 : ℝ) / s.card) hw
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard.ne']; rfl)
    (fun _ _ _ => by positivity)
  refine hg.trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_div_one_div]

/-- Nonnegativity of `∑ w_i log₂(W / w_i)`. -/
theorem sum_mul_logb_div_nonneg {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ ∑ i ∈ s, w i * Real.logb 2 ((∑ j ∈ s, w j) / w i) := by
  refine Finset.sum_nonneg fun i hi => ?_
  rcases eq_or_lt_of_le (hw i hi) with hw0 | hwpos
  · rw [← hw0, zero_mul]
  · refine mul_nonneg hwpos.le (Real.logb_nonneg (by norm_num) ?_)
    exact (one_le_div hwpos).2 (Finset.single_le_sum hw hi)

/-- **Subadditivity of joint discrete entropy**: for nonnegative weights `w : ι × κ → ℝ` on
`s ×ˢ t` with marginals `w₁ i = ∑ j ∈ t, w (i, j)` and `w₂ j = ∑ i ∈ s, w (i, j)` and total `W`,
`H(w) ≤ H(w₁) + H(w₂)`. -/
theorem entropy_subadditive {ι κ : Type*} (s : Finset ι) (t : Finset κ) (w : ι × κ → ℝ)
    (hw : ∀ p ∈ s ×ˢ t, 0 ≤ w p) :
    let W := ∑ p ∈ s ×ˢ t, w p
    let w₁ := fun i => ∑ j ∈ t, w (i, j)
    let w₂ := fun j => ∑ i ∈ s, w (i, j)
    ∑ p ∈ s ×ˢ t, w p * Real.logb 2 (W / w p) ≤
      (∑ i ∈ s, w₁ i * Real.logb 2 (W / w₁ i)) + (∑ j ∈ t, w₂ j * Real.logb 2 (W / w₂ j)) := by
  intro W w₁ w₂
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hW_nonneg with hW0 | hWpos
  · have hzero : ∀ p ∈ s ×ˢ t, w p = 0 := fun p hp =>
      le_antisymm (by
        have hle := Finset.single_le_sum hw hp
        linarith) (hw p hp)
    have hL : ∑ p ∈ s ×ˢ t, w p * Real.logb 2 (W / w p) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [hzero p hp, zero_mul]
    have hR1 : ∑ i ∈ s, w₁ i * Real.logb 2 (W / w₁ i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h0 : w₁ i = 0 :=
          Finset.sum_eq_zero fun j hj => hzero (i, j) (Finset.mem_product.2 ⟨hi, hj⟩)
        rw [h0, zero_mul]
    have hR2 : ∑ j ∈ t, w₂ j * Real.logb 2 (W / w₂ j) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have h0 : w₂ j = 0 :=
          Finset.sum_eq_zero fun i hi => hzero (i, j) (Finset.mem_product.2 ⟨hi, hj⟩)
        rw [h0, zero_mul]
    rw [hL, hR1, hR2, add_zero]
  · have hw₁_nn : ∀ i ∈ s, 0 ≤ w₁ i := fun i hi =>
      Finset.sum_nonneg fun j hj => hw (i, j) (Finset.mem_product.2 ⟨hi, hj⟩)
    have hw₂_nn : ∀ j ∈ t, 0 ≤ w₂ j := fun j hj =>
      Finset.sum_nonneg fun i hi => hw (i, j) (Finset.mem_product.2 ⟨hi, hj⟩)
    have hsum₁ : ∑ i ∈ s, w₁ i = W := by
      simp only [W, w₁, Finset.sum_product]
    have hsum₂ : ∑ j ∈ t, w₂ j = W := by
      simp only [W, w₂, Finset.sum_product_right]
    let q : ι × κ → ℝ := fun p => (w₁ p.1 / W) * (w₂ p.2 / W)
    have hq_nn : ∀ p ∈ s ×ˢ t, 0 ≤ q p := fun p hp => by
      rcases Finset.mem_product.1 hp with ⟨hi, hj⟩
      exact mul_nonneg (div_nonneg (hw₁_nn p.1 hi) hWpos.le) (div_nonneg (hw₂_nn p.2 hj) hWpos.le)
    have hq_sum : ∑ p ∈ s ×ˢ t, q p ≤ 1 := by
      rw [Finset.sum_product]
      have : ∑ i ∈ s, ∑ j ∈ t, (w₁ i / W) * (w₂ j / W) =
          (∑ i ∈ s, w₁ i / W) * (∑ j ∈ t, w₂ j / W) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
      rw [this, ← Finset.sum_div, ← Finset.sum_div, hsum₁, hsum₂, div_self hWpos.ne', mul_one]
    have hq_pos : ∀ p ∈ s ×ˢ t, 0 < w p → 0 < q p := fun p hp hwp => by
      rcases Finset.mem_product.1 hp with ⟨hi, hj⟩
      have h1 : 0 < w₁ p.1 := lt_of_lt_of_le hwp (Finset.single_le_sum
        (fun j hj' => hw (p.1, j) (Finset.mem_product.2 ⟨hi, hj'⟩)) hj)
      have h2 : 0 < w₂ p.2 := lt_of_lt_of_le hwp (Finset.single_le_sum
        (fun i hi' => hw (i, p.2) (Finset.mem_product.2 ⟨hi', hj⟩)) hi)
      exact mul_pos (div_pos h1 hWpos) (div_pos h2 hWpos)
    have hg := gibbs_inequality (s ×ˢ t) w q hw hq_nn hq_sum hq_pos
    refine hg.trans (le_of_eq ?_)
    have hsplit : ∑ p ∈ s ×ˢ t, w p * Real.logb 2 (1 / q p) =
        (∑ p ∈ s ×ˢ t, w p * Real.logb 2 (W / w₁ p.1)) +
        (∑ p ∈ s ×ˢ t, w p * Real.logb 2 (W / w₂ p.2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases eq_or_lt_of_le (hw p hp) with hw0 | hwp
      · rw [← hw0]; simp
      · rcases Finset.mem_product.1 hp with ⟨hi, hj⟩
        have h1 : 0 < w₁ p.1 := lt_of_lt_of_le hwp (Finset.single_le_sum
          (fun j hj' => hw (p.1, j) (Finset.mem_product.2 ⟨hi, hj'⟩)) hj)
        have h2 : 0 < w₂ p.2 := lt_of_lt_of_le hwp (Finset.single_le_sum
          (fun i hi' => hw (i, p.2) (Finset.mem_product.2 ⟨hi', hj⟩)) hi)
        have hqeq : 1 / q p = (W / w₁ p.1) * (W / w₂ p.2) := by
          simp only [q]; field_simp [hWpos.ne', h1.ne', h2.ne']
        rw [hqeq, Real.logb_mul (by positivity) (by positivity), mul_add]
    rw [hsplit]
    congr 1
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [← Finset.sum_mul]
    · rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [← Finset.sum_mul]

/-- **Geometric length-entropy bound**: for any nonempty finite set `s ⊆ ℕ \ {0}` of positive
lengths and nonnegative counts `w ℓ` with `c = ∑ ℓ ∈ s, w ℓ` and `n = ∑ ℓ ∈ s, ℓ * w ℓ`,
`∑ ℓ ∈ s, w ℓ * log₂(c / w ℓ) ≤ c * log₂(n / c) + c / log 2`. -/
theorem length_entropy_le (s : Finset ℕ) (hs_pos : ∀ ℓ ∈ s, 1 ≤ ℓ) (w : ℕ → ℝ)
    (hw : ∀ ℓ ∈ s, 0 ≤ w ℓ) :
    let c := ∑ ℓ ∈ s, w ℓ
    let n := ∑ ℓ ∈ s, (ℓ : ℝ) * w ℓ
    ∑ ℓ ∈ s, w ℓ * Real.logb 2 (c / w ℓ) ≤ c * Real.logb 2 (n / c) + c / Real.log 2 := by
  intro c n
  have hc_nn : 0 ≤ c := Finset.sum_nonneg hw
  have hcn : c ≤ n := by
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have h1 : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 (hs_pos ℓ hℓ)
    nlinarith [hw ℓ hℓ]
  rcases eq_or_lt_of_le hc_nn with hc0 | hcpos
  · have hzero : ∀ ℓ ∈ s, w ℓ = 0 := fun ℓ hℓ =>
      le_antisymm (by have := Finset.single_le_sum hw hℓ; linarith) (hw ℓ hℓ)
    have hL : ∑ ℓ ∈ s, w ℓ * Real.logb 2 (c / w ℓ) = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ => by rw [hzero ℓ hℓ, zero_mul]
    rw [hL, ← hc0]; simp
  · rcases eq_or_lt_of_le hcn with hceq | hclt
    · -- `n = c`, so `w ℓ = 0` for all `ℓ ≥ 2`, hence `w 1 = c` and LHS = `0`!
      have hw_gt1 : ∀ ℓ ∈ s, ℓ ≠ 1 → w ℓ = 0 := by
        intro ℓ hℓ hne1
        have h2 : 2 ≤ ℓ := by have := hs_pos ℓ hℓ; omega
        by_contra hne0
        have hpos : 0 < w ℓ := lt_of_le_of_ne (hw ℓ hℓ) (Ne.symm hne0)
        have hstrict : c < n := by
          refine Finset.sum_lt_sum (fun m hm => ?_) ⟨ℓ, hℓ, ?_⟩
          · have h1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (hs_pos m hm)
            nlinarith [hw m hm]
          · have h2r : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2
            nlinarith
        linarith
      have hL : ∑ ℓ ∈ s, w ℓ * Real.logb 2 (c / w ℓ) = 0 := by
        refine Finset.sum_eq_zero fun ℓ hℓ => ?_
        by_cases h1 : ℓ = 1
        · subst h1
          have hw1 : w 1 = c := by
            have : ∑ m ∈ s, w m = w 1 :=
              Finset.sum_eq_single 1 (fun m hm hne => hw_gt1 m hm hne) (fun h => absurd hℓ h)
            exact this.symm
          rw [hw1, div_self hcpos.ne', Real.logb_one, mul_zero]
        · rw [hw_gt1 ℓ hℓ h1, zero_mul]
      rw [hL, ← hceq, div_self hcpos.ne', Real.logb_one, mul_zero, zero_add]
      exact div_nonneg hcpos.le log_two_pos.le
    · -- `0 < c < n`: apply Gibbs' inequality to the geometric distribution `p (1 - p)^{ℓ - 1}`
      have hnpos : 0 < n := hcpos.trans hclt
      set p := c / n
      have hp0 : 0 < p := div_pos hcpos hnpos
      have hp1 : p < 1 := (div_lt_one hnpos).2 hclt
      have h1mp : 0 < 1 - p := sub_pos.2 hp1
      let q : ℕ → ℝ := fun ℓ => p * (1 - p) ^ (ℓ - 1)
      have hq_nn : ∀ ℓ ∈ s, 0 ≤ q ℓ := fun ℓ _ => by positivity
      have hq_pos : ∀ ℓ ∈ s, 0 < w ℓ → 0 < q ℓ := fun ℓ _ _ => by positivity
      have hq_sum : ∑ ℓ ∈ s, q ℓ ≤ 1 := by
        set M := (s.sup id) + 1
        have hsub : s ⊆ Finset.image (· + 1) (Finset.range M) := by
          intro ℓ hℓ
          rw [Finset.mem_image]
          refine ⟨ℓ - 1, Finset.mem_range.2 ?_, by have := hs_pos ℓ hℓ; omega⟩
          have hle : ℓ ≤ s.sup id := Finset.le_sup (f := id) hℓ
          have := hs_pos ℓ hℓ
          omega
        calc ∑ ℓ ∈ s, q ℓ
            ≤ ∑ ℓ ∈ Finset.image (· + 1) (Finset.range M), q ℓ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = ∑ k ∈ Finset.range M, p * (1 - p) ^ k := by
              rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
              refine Finset.sum_congr rfl fun k _ => by simp [q]
          _ = p * ∑ k ∈ Finset.range M, (1 - p) ^ k := (Finset.mul_sum ..).symm
          _ = 1 - (1 - p) ^ M := by
              clear hsub
              induction M with
              | zero => simp
              | succ m ihm =>
                rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]
                ring
          _ ≤ 1 := by linarith [pow_nonneg h1mp.le M]
      have hg := gibbs_inequality s w q hw hq_nn hq_sum hq_pos
      have hrhs : ∑ ℓ ∈ s, w ℓ * Real.logb 2 (1 / q ℓ) =
          c * Real.logb 2 (n / c) + (n - c) * Real.logb 2 (n / (n - c)) := by
        have hterm : ∀ ℓ ∈ s, w ℓ * Real.logb 2 (1 / q ℓ) =
            w ℓ * Real.logb 2 (n / c) + ((ℓ : ℝ) - 1) * w ℓ * Real.logb 2 (n / (n - c)) := by
          intro ℓ hℓ
          have hℓ1 : 1 ≤ ℓ := hs_pos ℓ hℓ
          have h1mp_eq : 1 - p = (n - c) / n := by simp only [p]; field_simp [hnpos.ne']
          have hq_inv : 1 / q ℓ = (n / c) * (n / (n - c)) ^ (ℓ - 1) := by
            simp only [q, p, h1mp_eq]
            have hnc : 0 < n - c := sub_pos.2 hclt
            rw [div_pow, div_pow]
            field_simp [hcpos.ne', hnpos.ne', hnc.ne']
          rw [hq_inv, Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
          have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by simpa using Nat.cast_sub hℓ1
          rw [hcast]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul]
        congr 1
        have hsum_sub : ∑ ℓ ∈ s, ((ℓ : ℝ) - 1) * w ℓ = n - c := by
          simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
          rfl
        rw [hsum_sub]
      rw [hrhs] at hg
      have hnc : 0 < n - c := sub_pos.2 hclt
      have htail : (n - c) * Real.logb 2 (n / (n - c)) ≤ c / Real.log 2 := by
        calc (n - c) * Real.logb 2 (n / (n - c))
            ≤ (n - c) * ((n / (n - c) - 1) / Real.log 2) :=
              mul_le_mul_of_nonneg_left (logb_two_le_div_log_two (div_pos hnpos hnc)) hnc.le
          _ = c / Real.log 2 := by field_simp [hnc.ne', log_two_pos.ne']; ring
      linarith

end InfoInequalities

/-! ## Empirical entropy `H_0`, `H_k` and `k`th-order Markov processes -/

section EntropyAndMarkov

variable {α : Type*}

/-- Zeroth-order empirical entropy `H_0(T) = ∑_{c ∈ Σ} (n_c / n) log₂(n / n_c)`
(`arXiv:1903.01909`, Section 2), with the standard convention `0 · log₂(n / 0) = 0`. -/
noncomputable def empiricalEntropy0 [Fintype α] [DecidableEq α] (T : List α) : ℝ :=
  ∑ c : α, ((T.count c : ℝ) / T.length) * Real.logb 2 ((T.length : ℝ) / T.count c)

/-- The scaled zeroth-order empirical entropy `n H_0(T) = ∑_{c ∈ Σ} n_c log₂(n / n_c)`. -/
theorem length_mul_empiricalEntropy0 [Fintype α] [DecidableEq α] (T : List α) :
    (T.length : ℝ) * empiricalEntropy0 T =
      ∑ c : α, (T.count c : ℝ) * Real.logb 2 ((T.length : ℝ) / T.count c) := by
  by_cases hT : T.length = 0
  · have hnil : T = [] := List.eq_nil_of_length_eq_zero hT
    subst hnil; simp [empiricalEntropy0]
  · rw [empiricalEntropy0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hn : (T.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT
    field_simp [hn]

/-- Sum of symbol counts in `T` equals `T.length`. -/
theorem sum_count_eq_length [Fintype α] [DecidableEq α] (T : List α) :
    ∑ c : α, T.count c = T.length := by
  induction T with
  | nil => simp
  | cons a T ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih]
    have h1 : ∑ c : α, (if a = c then 1 else 0) = 1 := by
      simp [Finset.sum_ite_eq]
    have h2 : ∀ c : α, (if (a == c) = true then 1 else 0) = (if a = c then 1 else 0) := by
      intro c; simp
    simp_rw [h2, h1]

/-- Context string `T_W` formed by concatenating all symbols immediately following occurrences
of the length-`k` context `W : Fin k → α` in `T` (`arXiv:1903.01909`, Section 2). -/
def contextFollowers [DecidableEq α] (k : ℕ) (T : List α) (W : Fin k → α) : List α :=
  (List.finRange T.length).filterMap fun i =>
    if hi : k ≤ i.val then
      if ∀ j : Fin k, T[i.val - k + j.val]'(by omega) = W j then some T[i.val] else none
    else none

/-- The `k`th-order empirical entropy `H_k(T) = ∑_{W ∈ Σ^k} (|T_W| / n) H_0(T_W)`
(`arXiv:1903.01909`, Section 2). -/
noncomputable def empiricalEntropy [Fintype α] [DecidableEq α] (k : ℕ) (T : List α) : ℝ :=
  ∑ W : Fin k → α,
    ((contextFollowers k T W).length : ℝ) / T.length *
      empiricalEntropy0 (contextFollowers k T W)

private theorem filterMap_some_eq_map {β γ : Type*} (f : β → γ) (l : List β) :
    l.filterMap (fun x => some (f x)) = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- For `k = 0`, `contextFollowers 0 T W = T`. -/
@[simp]
theorem contextFollowers_zero [DecidableEq α] (T : List α) (W : Fin 0 → α) :
    contextFollowers 0 T W = T := by
  simp only [contextFollowers, Nat.zero_le, dite_true, IsEmpty.forall_iff, ite_true,
    filterMap_some_eq_map]
  exact List.ext_getElem (by simp) (by simp)

/-- For `k = 0`, `empiricalEntropy 0 T = empiricalEntropy0 T`. -/
@[simp]
theorem empiricalEntropy_zero [Fintype α] [DecidableEq α] (T : List α) :
    empiricalEntropy 0 T = empiricalEntropy0 T := by
  rw [empiricalEntropy, Fintype.sum_unique]
  simp only [contextFollowers_zero]
  by_cases hT : T.length = 0
  · have hnil : T = [] := List.eq_nil_of_length_eq_zero hT
    subst hnil; simp [empiricalEntropy0]
  · have hn : (T.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT
    rw [div_self hn, one_mul]

/-- The scaled `k`th-order empirical entropy `n H_k(T) = ∑_W |T_W| H_0(T_W)`. -/
theorem length_mul_empiricalEntropy [Fintype α] [DecidableEq α] (k : ℕ) (T : List α) :
    (T.length : ℝ) * empiricalEntropy k T =
      ∑ W : Fin k → α,
        ((contextFollowers k T W).length : ℝ) * empiricalEntropy0 (contextFollowers k T W) := by
  by_cases hT : T.length = 0
  · have hnil : T = [] := List.eq_nil_of_length_eq_zero hT
    subst hnil
    simp [empiricalEntropy, contextFollowers, empiricalEntropy0]
  · rw [empiricalEntropy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    have hn : (T.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT
    field_simp [hn]

/-- Count of symbol `c` in `contextFollowers k T W` equals the number of positions `i ∈ [k, |T|)`
preceded by context `W` with `T[i] = c`. -/
theorem count_contextFollowers_eq_card [DecidableEq α] (k : ℕ) (T : List α)
    (W : Fin k → α) (c : α) :
    (contextFollowers k T W).count c =
      (Finset.univ.filter fun i : Fin (T.length - k) =>
        (fun j : Fin k => T[i.val + j.val]'(by omega)) = W ∧
        T[k + i.val]'(by omega) = c).card := by
  -- Express `count` on `filterMap` over `finRange T.length`
  have hcount_fm : ∀ (l : List (Fin T.length)) (P : Fin T.length → Option α),
      (l.filterMap P).count c = (l.filter fun x => P x == some c).length := by
    intro l P
    induction l with
    | nil => rfl
    | cons x l ih =>
      cases hx : P x with
      | none => simp [hx, ih]
      | some a =>
        simp only [List.filterMap_cons, hx, List.count_cons, List.filter_cons, ih]
        by_cases hac : a = c
        · subst hac; simp
        · simp [hac]
  rw [contextFollowers, hcount_fm]
  have hnodup : (List.finRange T.length).Nodup := List.nodup_finRange _
  rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
  refine Finset.card_bij (fun (i : Fin T.length) hi =>
      ⟨i.val - k, by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hi
        split_ifs at hi with hki _
        · omega
        · simp at hi
        · simp at hi⟩) ?_ ?_ ?_
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs at hi with hki hctx
    · have hc_eq : T[i.val] = c := by simpa using hi
      refine ⟨funext fun j => ?_, ?_⟩
      · exact hctx j
      · have hidx : k + (i.val - k) = i.val := by omega
        simpa [hidx] using hc_eq
    · simp at hi
    · simp at hi
  · intro i₁ hi₁ i₂ hi₂ hval
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hi₁ hi₂
    have hk₁ : k ≤ i₁.val := by by_contra h; simp [h] at hi₁
    have hk₂ : k ≤ i₂.val := by by_contra h; simp [h] at hi₂
    have hv := congrArg Fin.val hval
    dsimp only at hv
    exact Fin.ext (by omega)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨k + i.val, by omega⟩, ?_, Fin.ext (by simp)⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and]
    have hki : k ≤ k + i.val := Nat.le_add_right k i.val
    rw [dite_eq_left hki]
    have hctx : ∀ j : Fin k, T[k + i.val - k + j.val]'(by omega) = W j := fun j => by
      simpa [Nat.add_sub_cancel_left] using congrFun hi.1 j
    rw [ite_eq_left hctx]
    simpa using hi.2

/-- A `k`th-order Markov process `Q` over finite alphabet `α` (`arXiv:1903.01909`, Section 4):
an initial distribution `init` on length-`k` contexts `Fin k → α` and transition distributions
`trans W` on `α` for each length-`k` context `W`. -/
@[ext]
structure MarkovProcess (α : Type*) [Fintype α] (k : ℕ) where
  /-- Initial probability distribution over length-`k` prefixes. -/
  init : (Fin k → α) → ℝ
  /-- Initial probabilities are nonnegative. -/
  init_nonneg : ∀ W, 0 ≤ init W
  /-- Initial probabilities sum to `1`. -/
  sum_init : ∑ W, init W = 1
  /-- Conditional transition probability `Q(a | W)` of emitting `a` after context `W`. -/
  trans : (Fin k → α) → α → ℝ
  /-- Transition probabilities are nonnegative. -/
  trans_nonneg : ∀ W a, 0 ≤ trans W a
  /-- Transition probabilities from every context sum to `1`. -/
  sum_trans : ∀ W, ∑ a, trans W a = 1

/-- The probability `Pr(Q emits T)` that a `k`th-order Markov process `Q` emits string `T`. -/
noncomputable def MarkovProcess.emitProb [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) (T : List α) : ℝ :=
  if hk : k ≤ T.length then
    Q.init (fun j : Fin k => T[j.val]'(by omega)) *
      ∏ i : Fin (T.length - k),
        Q.trans (fun j : Fin k => T[i.val + j.val]'(by omega)) (T[k + i.val]'(by omega))
  else
    ∑ W : Fin k → α with (∀ j : Fin T.length, W ⟨j.val, by omega⟩ = T[j.val]), Q.init W

/-- Emission probabilities of a Markov process are nonnegative. -/
theorem MarkovProcess.emitProb_nonneg [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) (T : List α) : 0 ≤ Q.emitProb T := by
  rw [MarkovProcess.emitProb]
  split_ifs with hk
  · exact mul_nonneg (Q.init_nonneg _) (Finset.prod_nonneg fun _ _ => Q.trans_nonneg _ _)
  · exact Finset.sum_nonneg fun _ _ => Q.init_nonneg _

/-- One-step Markov emission law for `k ≤ u.length`:
`Q.emitProb (u ++ [a]) = Q.emitProb u * Q.trans (last k symbols of u) a`. -/
theorem MarkovProcess.emitProb_append_singleton_of_le [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) {u : List α} (hk : k ≤ u.length) (a : α) :
    Q.emitProb (u ++ [a]) =
      Q.emitProb u * Q.trans (fun j : Fin k => u[u.length - k + j.val]'(by omega)) a := by
  have hk' : k ≤ (u ++ [a]).length := by simp; omega
  rw [MarkovProcess.emitProb, dite_eq_left hk', MarkovProcess.emitProb, dite_eq_left hk]
  have hinit : (fun j : Fin k => (u ++ [a])[j.val]'(by simp; omega)) =
      (fun j : Fin k => u[j.val]'(by omega)) := by
    funext j; exact List.getElem_append_left (by omega)
  rw [hinit, mul_assoc]
  congr 1
  have hlen : (u ++ [a]).length - k = (u.length - k) + 1 := by simp; omega
  have hpe : (∏ i : Fin ((u ++ [a]).length - k),
        Q.trans (fun j : Fin k => (u ++ [a])[i.val + j.val]'(by omega))
          ((u ++ [a])[k + i.val]'(by omega))) =
      ∏ i : Fin ((u.length - k) + 1),
        Q.trans (fun j : Fin k => (u ++ [a])[i.val + j.val]'(by simp; omega))
          ((u ++ [a])[k + i.val]'(by simp; omega)) :=
    Fintype.prod_equiv (finCongr hlen) _ _ fun _ => rfl
  rw [hpe, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hctx : (fun j : Fin k => (u ++ [a])[i.val + j.val]'(by simp; omega)) =
        (fun j : Fin k => u[i.val + j.val]'(by omega)) := by
      funext j; exact List.getElem_append_left (by omega)
    have hsym : (u ++ [a])[k + i.val]'(by simp; omega) = u[k + i.val]'(by omega) :=
      List.getElem_append_left (by omega)
    simp only [Fin.val_castSucc, hctx, hsym]
  · simp only [Fin.val_last]
    have hctx : (fun j : Fin k => (u ++ [a])[u.length - k + j.val]'(by simp; omega)) =
        (fun j : Fin k => u[u.length - k + j.val]'(by omega)) := by
      funext j; exact List.getElem_append_left (by omega)
    have hsym : (u ++ [a])[k + (u.length - k)]'(by simp; omega) = a := by
      have hidx : k + (u.length - k) = u.length := by omega
      simp [hidx]
    rw [hctx, hsym]

/-- Consistency of a `k`th-order Markov process: summing `Q.emitProb (u ++ [a])` over all
symbols `a : α` recovers `Q.emitProb u`. -/
theorem MarkovProcess.sum_emitProb_append_singleton [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) (u : List α) :
    ∑ a : α, Q.emitProb (u ++ [a]) = Q.emitProb u := by
  by_cases hk : k ≤ u.length
  · simp_rw [Q.emitProb_append_singleton_of_le hk]
    rw [← Finset.mul_sum, Q.sum_trans, mul_one]
  · have hlt : u.length < k := Nat.lt_of_not_ge hk
    by_cases hkeq : u.length + 1 = k
    · rw [MarkovProcess.emitProb, dite_eq_right hk]
      have hsub : ∀ a : α, Q.emitProb (u ++ [a]) =
          Q.init (fun j : Fin k => (u ++ [a])[j.val]'(by simp; omega)) := by
        intro a
        rw [MarkovProcess.emitProb, dite_eq_left (by simp; omega)]
        have hz : (u ++ [a]).length - k = 0 := by simp; omega
        have hempty : IsEmpty (Fin ((u ++ [a]).length - k)) :=
          ⟨fun i => by have := i.isLt; omega⟩
        rw [Fintype.prod_empty, mul_one]
      simp_rw [hsub]
      let f : α → (Fin k → α) := fun a j => (u ++ [a])[j.val]'(by simp; omega)
      have hf_inj : Function.Injective f := by
        intro a b hab
        have hlast := congrFun hab ⟨u.length, by omega⟩
        simpa [f] using hlast
      rw [← Finset.sum_image (f := Q.init) (g := f) (fun _ _ _ _ h => hf_inj h)]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext W
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨a, rfl⟩ j
        simp [f, List.getElem_append_left j.isLt]
      · intro hW
        refine ⟨W ⟨u.length, by omega⟩, ?_⟩
        funext j
        by_cases hj : j.val < u.length
        · simp [f, List.getElem_append_left hj, hW ⟨j.val, hj⟩]
        · have hjeq : j.val = u.length := by omega
          have hfin : j = ⟨u.length, by omega⟩ := Fin.ext hjeq
          subst hfin
          simp [f]
    · have hk' : ∀ a : α, ¬ k ≤ (u ++ [a]).length := fun a => by simp; omega
      have hsub : ∀ a : α, Q.emitProb (u ++ [a]) =
          ∑ W : Fin k → α with
            (∀ j : Fin (u ++ [a]).length, W ⟨j.val, by have := hk' a; omega⟩ = (u ++ [a])[j.val]),
            Q.init W := fun a => by
        rw [MarkovProcess.emitProb, dite_eq_right (hk' a)]
      simp_rw [hsub]
      rw [MarkovProcess.emitProb, dite_eq_right hk]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun W : Fin k → α => W ⟨u.length, hlt⟩)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext W
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hW
        refine ⟨fun j => ?_, ?_⟩
        · have := hW ⟨j.val, by simp [Nat.lt_succ_of_lt j.isLt]⟩
          simpa [List.getElem_append_left j.isLt] using this
        · have := hW ⟨u.length, by simp⟩
          simpa using this
      · rintro ⟨hW, ha⟩ j
        by_cases hj : j.val < u.length
        · simpa [List.getElem_append_left hj] using hW ⟨j.val, hj⟩
        · have hjeq : j.val = u.length := by
            have := j.isLt; simp at this; omega
          have hfin : (⟨j.val, by omega⟩ : Fin k) = ⟨u.length, hlt⟩ := Fin.ext hjeq
          rw [hfin, ha]
          simp [hjeq]

/-- `Q.emitProb [] = 1` for every `k`th-order Markov process `Q`. -/
@[simp]
theorem MarkovProcess.emitProb_nil [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) : Q.emitProb [] = 1 := by
  rw [MarkovProcess.emitProb]
  split_ifs with hk
  · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have h1 := Q.sum_init
    rw [Fintype.sum_unique] at h1
    have harg : (fun j : Fin 0 => ([] : List α)[j.val]'(by omega)) = default :=
      Subsingleton.elim _ _
    simp only [List.length_nil, Nat.sub_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      harg, h1]
  · simpa using Q.sum_init

/-- Summing `Q.emitProb (u ++ P)` over all strings `P` of length `ℓ` equals `Q.emitProb u`. -/
theorem MarkovProcess.sum_emitProb_append_ofFn [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) (u : List α) (ℓ : ℕ) :
    ∑ v : Fin ℓ → α, Q.emitProb (u ++ List.ofFn v) = Q.emitProb u := by
  induction ℓ generalizing u with
  | zero =>
    rw [Fintype.sum_unique]
    simp
  | succ ℓ ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (ℓ + 1) => α)).sum_comp]
    rw [Fintype.sum_prod_type]
    have hcons : ∀ (a : α) (v : Fin ℓ → α),
        u ++ List.ofFn (Fin.cons a v) = (u ++ [a]) ++ List.ofFn v := by
      intro a v
      rw [List.ofFn_succ, Fin.cons_zero]
      simp [Fin.cons_succ]
    simp_rw [Fin.consEquiv_apply, hcons, ih]
    exact Q.sum_emitProb_append_singleton u

/-- Monotonicity of emission probability under prefixes: `Q.emitProb (u ++ v) ≤ Q.emitProb u`. -/
theorem MarkovProcess.emitProb_append_le [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) (u v : List α) : Q.emitProb (u ++ v) ≤ Q.emitProb u := by
  have hsum := Q.sum_emitProb_append_ofFn u v.length
  have hle := Finset.single_le_sum (fun x _ => Q.emitProb_nonneg (u ++ List.ofFn x))
    (Finset.mem_univ (fun i : Fin v.length => v[i.val]))
  rw [List.ofFn_getElem] at hle
  exact hle.trans_eq hsum

/-- Every emission probability is at most `1`. -/
theorem MarkovProcess.emitProb_le_one [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) (T : List α) : Q.emitProb T ≤ 1 := by
  simpa using Q.emitProb_append_le [] T

/-- Conditional probability `Q(P | u) = Pr(Q emits u ++ P) / Pr(Q emits u)` of emitting `P`
immediately after prefix `u`. -/
noncomputable def MarkovProcess.condProb [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) (u P : List α) : ℝ :=
  Q.emitProb (u ++ P) / Q.emitProb u

/-- Conditional probabilities of a Markov process are nonnegative. -/
theorem MarkovProcess.condProb_nonneg [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) (u P : List α) : 0 ≤ Q.condProb u P :=
  div_nonneg (Q.emitProb_nonneg _) (Q.emitProb_nonneg _)

/-- Conditional probabilities sum to `1` over all length-`ℓ` strings whenever `Q.emitProb u > 0`. -/
theorem MarkovProcess.sum_condProb_ofFn [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) {u : List α} (hu : 0 < Q.emitProb u) (ℓ : ℕ) :
    ∑ v : Fin ℓ → α, Q.condProb u (List.ofFn v) = 1 := by
  simp only [MarkovProcess.condProb, ← Finset.sum_div, Q.sum_emitProb_append_ofFn,
    div_self hu.ne']

/-- Markov property for `condProb`: if two positive-probability prefixes share the same
length-`min(|u|, k)` suffix `u.drop (u.length - k)`, they induce the exact same conditional
distribution over all subsequent strings `P`. -/
theorem MarkovProcess.condProb_eq_of_suffix_eq [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) {u₁ u₂ : List α}
    (hu₁ : 0 < Q.emitProb u₁) (hu₂ : 0 < Q.emitProb u₂)
    (hsuff : u₁.drop (u₁.length - k) = u₂.drop (u₂.length - k)) (P : List α) :
    Q.condProb u₁ P = Q.condProb u₂ P := by
  by_cases hk₁ : k ≤ u₁.length
  · have hlen_s : (u₁.drop (u₁.length - k)).length = k := by rw [List.length_drop]; omega
    have hk₂ : k ≤ u₂.length := by
      have := congrArg List.length hsuff
      rw [List.length_drop, List.length_drop] at this
      omega
    induction P using List.reverseRecOn with
    | nil => simp [MarkovProcess.condProb, div_self hu₁.ne', div_self hu₂.ne']
    | append_singleton P a ih =>
      rw [MarkovProcess.condProb, MarkovProcess.condProb, ← List.append_assoc, ← List.append_assoc,
        Q.emitProb_append_singleton_of_le (by simp; omega),
        Q.emitProb_append_singleton_of_le (by simp; omega),
        mul_div_right_comm, mul_div_right_comm]
      have hctx : (fun j : Fin k => (u₁ ++ P)[(u₁ ++ P).length - k + j.val]'(by simp; omega)) =
          (fun j : Fin k => (u₂ ++ P)[(u₂ ++ P).length - k + j.val]'(by simp; omega)) := by
        funext j
        have hdrop : (u₁ ++ P).drop ((u₁ ++ P).length - k) =
            (u₂ ++ P).drop ((u₂ ++ P).length - k) := by
          rw [List.drop_append, List.drop_append, List.length_append, List.length_append]
          by_cases hPk : k ≤ P.length
          · have h1 : u₁.length ≤ u₁.length + P.length - k := by omega
            have h2 : u₂.length ≤ u₂.length + P.length - k := by omega
            have h3 : u₁.length + P.length - k - u₁.length = P.length - k := by omega
            have h4 : u₂.length + P.length - k - u₂.length = P.length - k := by omega
            rw [List.drop_eq_nil_of_le h1, List.drop_eq_nil_of_le h2, h3, h4]
          · have h3 : u₁.length + P.length - k - u₁.length = 0 := by omega
            have h4 : u₂.length + P.length - k - u₂.length = 0 := by omega
            have h5 : u₁.length + P.length - k = (u₁.length - k) + P.length := by omega
            have h6 : u₂.length + P.length - k = (u₂.length - k) + P.length := by omega
            rw [h3, h4, h5, h6, ← List.drop_drop, ← List.drop_drop, hsuff]
        have hj1 : j.val < ((u₁ ++ P).drop ((u₁ ++ P).length - k)).length := by
          rw [List.length_drop, List.length_append]; omega
        have hj2 : j.val < ((u₂ ++ P).drop ((u₂ ++ P).length - k)).length := by
          rw [List.length_drop, List.length_append]; omega
        have hg := congrArg (fun l => l[j.val]?) hdrop
        rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2,
          List.getElem_drop, List.getElem_drop] at hg
        exact Option.some.inj hg
      rw [hctx]
      exact congrArg (· * _) ih
  · have hlen_s : (u₁.drop (u₁.length - k)).length = u₁.length := by
      rw [List.length_drop]; omega
    have hu₁_eq : u₁.drop (u₁.length - k) = u₁ := by
      have : u₁.length - k = 0 := by omega
      simp [this]
    have hk₂ : ¬ k ≤ u₂.length := by
      intro h2
      have := congrArg List.length hsuff
      rw [hlen_s, List.length_drop] at this
      omega
    have hu₂_eq : u₂.drop (u₂.length - k) = u₂ := by
      have : u₂.length - k = 0 := by omega
      simp [this]
    rw [hu₁_eq, hu₂_eq] at hsuff
    subst hsuff
    rfl

/-- `log₂` turns a finite product of positive reals into a sum of `log₂`s. -/
theorem logb_two_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    Real.logb 2 (∏ i ∈ s, f i) = ∑ i ∈ s, Real.logb 2 (f i) := by
  simp only [Real.logb, ← Finset.sum_div]
  rw [Real.log_prod (fun i hi => (hf i hi).ne')]

/-- Positivity of `Q.emitProb ws.flatten` implies positivity of every prefix and conditional
phrase emission probability along `ws`. -/
theorem MarkovProcess.condProb_pos_of_emitProb_flatten_pos [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) (ws : List (List α)) (hpos : 0 < Q.emitProb ws.flatten)
    (i : Fin ws.length) :
    0 < Q.condProb (phrasePrefix ws i.val) ws[i.val] := by
  obtain ⟨rest, hrest⟩ := phrasePrefix_append_getElem_prefix ws i
  have hnum : 0 < Q.emitProb (phrasePrefix ws i.val ++ ws[i.val]) := by
    have hle := Q.emitProb_append_le (phrasePrefix ws i.val ++ ws[i.val]) rest
    rw [hrest] at hle
    exact lt_of_lt_of_le hpos hle
  have hden : 0 < Q.emitProb (phrasePrefix ws i.val) :=
    lt_of_lt_of_le hnum (Q.emitProb_append_le _ _)
  exact div_pos hnum hden

/-- Chain rule for Markov emission probabilities over any parsing `ws`:
`Q.emitProb ws.flatten = ∏ i, Q.condProb (phrasePrefix ws i) ws[i]`. -/
theorem MarkovProcess.emitProb_flatten_eq_prod_condProb [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) (ws : List (List α)) (hpos : 0 < Q.emitProb ws.flatten) :
    Q.emitProb ws.flatten =
      ∏ i : Fin ws.length, Q.condProb (phrasePrefix ws i.val) ws[i.val] := by
  induction ws using List.reverseRecOn with
  | nil => simp
  | append_singleton ws P ih =>
    have hflat : (ws ++ [P]).flatten = ws.flatten ++ P := by simp
    have hpos_ws : 0 < Q.emitProb ws.flatten := by
      have hle := Q.emitProb_append_le ws.flatten P
      rw [← hflat] at hle
      exact lt_of_lt_of_le hpos hle
    have hlen : (ws ++ [P]).length = ws.length + 1 := by simp
    have hpe : (∏ i : Fin (ws ++ [P]).length,
          Q.condProb (phrasePrefix (ws ++ [P]) i.val) (ws ++ [P])[i.val]) =
        ∏ i : Fin (ws.length + 1),
          Q.condProb (phrasePrefix (ws ++ [P]) i.val) ((ws ++ [P])[i.val]'(by simp; omega)) :=
      Fintype.prod_equiv (finCongr hlen) _ _ fun _ => rfl
    rw [hpe, Fin.prod_univ_castSucc]
    have hleft :
        (∏ i : Fin ws.length,
          Q.condProb (phrasePrefix (ws ++ [P]) i.castSucc.val)
            ((ws ++ [P])[i.castSucc.val]'(by simp))) =
        ∏ i : Fin ws.length, Q.condProb (phrasePrefix ws i.val) ws[i.val] := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hpre : phrasePrefix (ws ++ [P]) i.val = phrasePrefix ws i.val :=
        phrasePrefix_append_of_le ws [P] i.isLt.le
      have hget : (ws ++ [P])[i.val]'(by simp) = ws[i.val] :=
        List.getElem_append_left i.isLt
      simp only [Fin.val_castSucc, hpre, hget]
    have hright :
        Q.condProb (phrasePrefix (ws ++ [P]) (Fin.last ws.length).val)
          ((ws ++ [P])[(Fin.last ws.length).val]'(by simp)) =
        Q.condProb ws.flatten P := by
      have hpre : phrasePrefix (ws ++ [P]) ws.length = ws.flatten :=
        phrasePrefix_append_length ws [P]
      have hget : (ws ++ [P])[ws.length]'(by simp) = P := by simp
      simp only [Fin.val_last, hpre, hget]
    rw [hleft, hright, ← ih hpos_ws, hflat, MarkovProcess.condProb,
      mul_div_cancel₀ _ hpos_ws.ne']

/-- Additive chain rule in bits:
`log₂(1 / Q.emitProb ws.flatten) = ∑ i, log₂(1 / Q.condProb (phrasePrefix ws i) ws[i])`. -/
theorem MarkovProcess.neg_logb_emitProb_flatten_eq_sum [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) (ws : List (List α)) (hpos : 0 < Q.emitProb ws.flatten) :
    Real.logb 2 (1 / Q.emitProb ws.flatten) =
      ∑ i : Fin ws.length, Real.logb 2 (1 / Q.condProb (phrasePrefix ws i.val) ws[i.val]) := by
  rw [Q.emitProb_flatten_eq_prod_condProb ws hpos, one_div, ← Finset.prod_inv_distrib]
  simp_rw [← one_div]
  exact logb_two_prod Finset.univ _ fun i _ =>
    div_pos zero_lt_one (Q.condProb_pos_of_emitProb_flatten_pos ws hpos i)


/-- When `T.length < k`, every length-`k` context has an empty follower string. -/
theorem contextFollowers_eq_nil_of_lt [DecidableEq α] {k : ℕ} {T : List α} (h : T.length < k)
    (W : Fin k → α) : contextFollowers k T W = [] := by
  rw [contextFollowers]
  refine List.filterMap_eq_nil_iff.2 fun i _ => ?_
  have hnot : ¬ k ≤ i.val := by omega
  simp [hnot]

/-- Explicit formula for `Q.emitProb T` when `k ≤ T.length`. -/
theorem MarkovProcess.emitProb_of_le [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) {T : List α} (hk : k ≤ T.length) :
    Q.emitProb T = Q.init (fun j : Fin k => T[j.val]'(by omega)) *
      ∏ i : Fin (T.length - k),
        Q.trans (fun j : Fin k => T[i.val + j.val]'(by omega)) (T[k + i.val]'(by omega)) := by
  rw [MarkovProcess.emitProb, dite_eq_left hk]

/-- Explicit formula for `Q.emitProb T` when `T.length < k`. -/
theorem MarkovProcess.emitProb_of_lt [Fintype α] [DecidableEq α] {k : ℕ}
    (Q : MarkovProcess α k) {T : List α} (hk : T.length < k) :
    Q.emitProb T =
      ∑ W : Fin k → α with (∀ j : Fin T.length, W ⟨j.val, by omega⟩ = T[j.val]), Q.init W := by
  rw [MarkovProcess.emitProb, dite_eq_right (Nat.not_le_of_lt hk)]

end EntropyAndMarkov

end Papers.arxiv_1903_01909
