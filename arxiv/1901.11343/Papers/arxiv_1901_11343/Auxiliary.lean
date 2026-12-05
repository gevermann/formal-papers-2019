module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Elsholtz, Clemens Heuberger,
   Daniel Krenn, "Algorithmic counting of nonequivalent compact Huffman codes", arXiv:1901.11343
   (v4), https://arxiv.org/abs/1901.11343, DOI: https://doi.org/10.1007/s00200-022-00593-0.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1901_11343.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Truncation and Coefficient Bit-Size Bounds (`Section 4`)

This module formalizes Section 4 (*"Auxiliary results"*) of Elsholtz, Heuberger, and Krenn,
`arXiv:1901.11343v4`, under standard Lean axioms:

* **Lemma 4.1 (`lem_bound_index_summands`, `\label{lem:bound-index-summands}`,
  `unit-fractions-calc-time.tex:577-584`)**:
  - Closed-form identity for `σ_j = ∑_{i=1}^j [i]_t = (t^{j+1} - t) / (t - 1)^2 - j / (t - 1)`
    (`sigma_closed_form_nat`, `sigma_closed_form_real`, `unit-fractions-calc-time.tex:595-598`).
  - Exact precision-`N` truncation: keeping only summands with `j ≤ truncIndex t N` (i.e.
    `σ_j < N`) matches the full numerator and denominator power series of `\eqref{eq:power-series}`
    on all coefficients `n < N` (`coeff_huffmanNumPartial_eq_of_lt`,
    `coeff_huffmanDenPartial_eq_of_lt`).
  - Asymptotic bound `truncIndex t N = log_t N + O(1)` (`truncIndex_sub_logb_isBigO`, with uniform
    explicit bound `|(truncIndex t N : ℝ) - Real.logb t N| ≤ 2` for `2 ≤ t`, `1 ≤ N`).
* **Lemma 4.2 (`lemma_coefficients_product_geometric`,
  `\label{lemma:coefficients-product-geometric}`, `unit-fractions-calc-time.tex:618-634`)**:
  - Magnitude bound `exp((log N)^2 / (2 log t) + O(log N))` (`\eqref{eq:coefficients-bound}`) and
    bit-length bound `(log N)^2 / (2 (log 2) (log t)) + O(log N)`
    (`\eqref{eq:coefficients-bound-bits}`) for the `n`-th coefficients (`n ≤ N`) of
    `∏_{i=1}^j 1 / (1 - q^{[i]_t})` (`j ≤ J`), as well as the `n`-th coefficients of the numerator
    and denominator of `\eqref{eq:power-series}` and all partial sums up to `J`.
-/

public section

namespace Papers.arxiv_1901_11343

open Asymptotics Filter

/-! ### 1. Bit-length measure and basic formal power series lemmas -/

/-- Binary bit-length of an integer's magnitude: `z.natAbs.size` (equals `⌊log₂ |z|⌋ + 1` for
`z ≠ 0` and `0` for `z = 0`; `unit-fractions-calc-time.tex:486`). -/
def intBitLength (z : ℤ) : ℕ :=
  z.natAbs.size

/-- `intBitLength 0 = 0`. -/
@[simp]
theorem intBitLength_zero : intBitLength 0 = 0 := by
  unfold intBitLength; rfl

/-- `intBitLength 1 = 1`. -/
@[simp]
theorem intBitLength_one : intBitLength 1 = 1 := by
  simp only [intBitLength, Int.natAbs_one, Nat.size_one]

/-- An integer `z` has `intBitLength z ≤ b` if and only if `|z| < 2 ^ b`. -/
theorem intBitLength_le_iff {z : ℤ} {b : ℕ} :
    intBitLength z ≤ b ↔ |z| < (2 : ℤ) ^ b := by
  unfold intBitLength
  rw [Nat.size_le]
  have habs : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
  constructor
  · intro h
    have h' : (z.natAbs : ℤ) < ((2 ^ b : ℕ) : ℤ) := by exact_mod_cast h
    simpa only [habs, Nat.cast_pow, Nat.cast_ofNat] using h'
  · intro h
    have h' : (z.natAbs : ℤ) < ((2 ^ b : ℕ) : ℤ) := by
      simpa only [habs, Nat.cast_pow, Nat.cast_ofNat] using h
    exact_mod_cast h'

/-- Real logarithmic upper bound on `intBitLength z`: if `|z| ≤ B` with `1 ≤ B`, then
`(intBitLength z : ℝ) ≤ Real.log B / Real.log 2 + 1`. -/
theorem intBitLength_le_log_div_log_two_add_one {z : ℤ} {B : ℝ} (hB₁ : 1 ≤ B)
    (hz : (|z| : ℝ) ≤ B) :
    (intBitLength z : ℝ) ≤ Real.log B / Real.log 2 + 1 := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [intBitLength, Int.natAbs_zero, Nat.size_zero, Nat.cast_zero]
    have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB₁
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · have hpos : 1 ≤ z.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hz0)
    set s := z.natAbs.size
    have hs_pos : 1 ≤ s := by
      by_contra h0
      have := Nat.size_le.mp (by omega : z.natAbs.size ≤ 0)
      omega
    have hpow_le : 2 ^ (s - 1) ≤ z.natAbs := by
      by_contra hlt
      push Not at hlt
      have := Nat.size_le.mpr hlt
      omega
    have hpow_real : (2 : ℝ) ^ (s - 1) ≤ B := by
      have h1 : ((2 ^ (s - 1) : ℕ) : ℝ) ≤ (z.natAbs : ℝ) := by exact_mod_cast hpow_le
      have h2 : (z.natAbs : ℝ) = (|z| : ℝ) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [Nat.cast_pow, Nat.cast_ofNat, h2] at h1
      exact le_trans h1 hz
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_le : ((s - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log B := by
      have := Real.log_le_log (by positivity) hpow_real
      rwa [Real.log_pow] at this
    have hs_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub hs_pos, Nat.cast_one]
    rw [hs_cast] at hlog_le
    have hdiv : (s : ℝ) - 1 ≤ Real.log B / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr hlog_le
    change (s : ℝ) ≤ Real.log B / Real.log 2 + 1
    linarith

/-- For `1 ≤ m`, `(1 - X^m) * geomSeries m = 1` in `ℤ⟦X⟧`. -/
theorem one_sub_X_pow_mul_geomSeries {m : ℕ} (hm : 1 ≤ m) :
    (1 - _root_.PowerSeries.X ^ m) * geomSeries m = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, _root_.PowerSeries.coeff_one]
  by_cases hn : n < m
  · have hmul0 : _root_.PowerSeries.coeff n (_root_.PowerSeries.X ^ m * geomSeries m) = 0 := by
      rw [_root_.PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      rw [_root_.PowerSeries.coeff_X_pow, ite_eq_right (by omega : a ≠ m), zero_mul]
    rw [hmul0, sub_zero, coeff_geomSeries]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [dvd_zero, ↓reduceIte]
    · rw [ite_eq_right hn0, ite_eq_right]
      intro hdvd
      exact hn.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd)
  · push Not at hn
    have hXpow : _root_.PowerSeries.coeff n (_root_.PowerSeries.X ^ m * geomSeries m) =
        _root_.PowerSeries.coeff (n - m) (geomSeries m) := by
      conv_lhs => rw [show n = (n - m) + m by omega, mul_comm,
        _root_.PowerSeries.coeff_mul_X_pow]
    rw [hXpow, ite_eq_right (by omega : n ≠ 0), coeff_geomSeries, coeff_geomSeries]
    have hdvd_iff : m ∣ n ↔ m ∣ (n - m) := ⟨fun h ↦ Nat.dvd_sub h (dvd_refl m),
      fun h ↦ by simpa only [Nat.sub_add_cancel hn] using Nat.dvd_add h (dvd_refl m)⟩
    by_cases hd : m ∣ n
    · rw [ite_eq_left hd, ite_eq_left (hdvd_iff.mp hd), sub_self]
    · rw [ite_eq_right hd, ite_eq_right (mt hdvd_iff.mpr hd), sub_self]

/-- For `1 ≤ m`, `shiftedGeomSeries m = X^m * geomSeries m` in `ℤ⟦X⟧`. -/
theorem shiftedGeomSeries_eq_X_pow_mul {m : ℕ} (hm : 1 ≤ m) :
    shiftedGeomSeries m = _root_.PowerSeries.X ^ m * geomSeries m := by
  ext n
  rw [coeff_shiftedGeomSeries]
  by_cases hn : n < m
  · have h0 : _root_.PowerSeries.coeff n (_root_.PowerSeries.X ^ m * geomSeries m) = 0 := by
      rw [_root_.PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      rw [_root_.PowerSeries.coeff_X_pow, ite_eq_right (by omega : a ≠ m), zero_mul]
    rw [h0, ite_eq_right]
    rintro ⟨hn1, hdvd⟩
    exact hn.not_ge (Nat.le_of_dvd hn1 hdvd)
  · push Not at hn
    have hXpow : _root_.PowerSeries.coeff n (_root_.PowerSeries.X ^ m * geomSeries m) =
        _root_.PowerSeries.coeff (n - m) (geomSeries m) := by
      conv_lhs => rw [show n = (n - m) + m by omega, mul_comm,
        _root_.PowerSeries.coeff_mul_X_pow]
    rw [hXpow, coeff_geomSeries]
    have hn1 : 1 ≤ n := le_trans hm hn
    have hdvd_iff : m ∣ n ↔ m ∣ (n - m) := ⟨fun h ↦ Nat.dvd_sub h (dvd_refl m),
      fun h ↦ by simpa only [Nat.sub_add_cancel hn] using Nat.dvd_add h (dvd_refl m)⟩
    simp only [hn1, true_and, hdvd_iff]

/-- Factorization `shiftedGeomProdSeries t j = X^{σ_j} * geomProdSeries t j` for `1 ≤ t`. -/
theorem shiftedGeomProdSeries_eq_X_pow_sigma_mul {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    shiftedGeomProdSeries t j = _root_.PowerSeries.X ^ (sigma t j) * geomProdSeries t j := by
  induction j with
  | zero =>
    simp only [shiftedGeomProdSeries_zero, geomProdSeries_zero, sigma_zero, pow_zero, one_mul]
  | succ j ih =>
    rw [shiftedGeomProdSeries_succ, geomProdSeries_succ, ih,
      shiftedGeomSeries_eq_X_pow_mul (hp_pos ht (Nat.succ_pos j)), sigma_succ, pow_add]
    ring

/-! ### 2. Lemma 4.1 (`\label{lem:bound-index-summands}`) -/

/-- Exact natural-number closed form for `[j]_t`: `(t - 1) * [j]_t + 1 = t ^ j` (for `1 ≤ t`). -/
theorem mul_hp_add_one {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    (t - 1) * hp t j + 1 = t ^ j := by
  induction j with
  | zero => simp only [hp_zero, mul_zero, zero_add, pow_zero]
  | succ j ih =>
    rw [hp_succ, mul_add, mul_one, ← mul_assoc, mul_comm (t - 1) t, mul_assoc, pow_succ']
    have h1 : (t - 1) + 1 = t := Nat.sub_add_cancel ht
    calc t - 1 + t * ((t - 1) * hp t j) + 1
        = t * ((t - 1) * hp t j + 1) := by
          have : t * ((t - 1) * hp t j + 1) = t * ((t - 1) * hp t j) + t := by ring
          omega
      _ = t * t ^ j := by rw [ih]

/-- Exact natural-number closed form for `σ_j` (`unit-fractions-calc-time.tex:595-596`):
`(t - 1)^2 * σ_j + j * (t - 1) + t = t^{j + 1}` for `1 ≤ t`. -/
theorem sigma_closed_form_nat {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    (t - 1) ^ 2 * sigma t j + j * (t - 1) + t = t ^ (j + 1) := by
  induction j with
  | zero =>
    simp only [sigma_zero, mul_zero, zero_mul, add_zero, zero_add, pow_one]
  | succ j ih =>
    rw [sigma_succ]
    have hhp := mul_hp_add_one ht (j + 1)
    have hsub : (t - 1) + 1 = t := Nat.sub_add_cancel ht
    calc (t - 1) ^ 2 * (sigma t j + hp t (j + 1)) + (j + 1) * (t - 1) + t
        = ((t - 1) ^ 2 * sigma t j + j * (t - 1) + t) +
            (t - 1) * ((t - 1) * hp t (j + 1) + 1) := by ring
      _ = t ^ (j + 1) + (t - 1) * t ^ (j + 1) := by rw [ih, hhp]
      _ = ((t - 1) + 1) * t ^ (j + 1) := by ring
      _ = t ^ (j + 2) := by rw [hsub, ← pow_succ']

/-- Exact real closed form for `σ_j` (`unit-fractions-calc-time.tex:595-596`):
`σ_j = (t^{j+1} - t) / (t - 1)^2 - j / (t - 1)` for `2 ≤ t`. -/
theorem sigma_closed_form_real {t : ℕ} (ht : 2 ≤ t) (j : ℕ) :
    (sigma t j : ℝ) =
      ((t : ℝ) ^ (j + 1) - (t : ℝ)) / ((t : ℝ) - 1) ^ 2 - (j : ℝ) / ((t : ℝ) - 1) := by
  have ht1 : 1 ≤ t := by omega
  have hnat := sigma_closed_form_nat ht1 j
  have hreal : (((t - 1) ^ 2 * sigma t j + j * (t - 1) + t : ℕ) : ℝ) =
      ((t ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast [Nat.cast_sub ht1] at hreal
  have hne : (t : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hne2 : ((t : ℝ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  field_simp [hne, hne2]
  linarith

/-- Every coefficient of `shiftedGeomProdSeries t j` below `σ_j` vanishes (`1 ≤ t`), and the
`σ_j`-th coefficient equals `1` (`unit-fractions-calc-time.tex:592-595`). -/
theorem coeff_shiftedGeomProdSeries_of_lt_sigma {t : ℕ} (ht : 1 ≤ t) {j n : ℕ}
    (hn : n < sigma t j) :
    _root_.PowerSeries.coeff n (shiftedGeomProdSeries t j) = 0 := by
  rw [shiftedGeomProdSeries_eq_X_pow_sigma_mul ht j, _root_.PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  rw [Finset.mem_antidiagonal] at hab
  rw [_root_.PowerSeries.coeff_X_pow, ite_eq_right (by omega : a ≠ sigma t j), zero_mul]

/-- The `σ_j`-th coefficient of `shiftedGeomProdSeries t j` is `1` (`1 ≤ t`), confirming that `σ_j`
is the exact lowest index of a nonzero coefficient (`unit-fractions-calc-time.tex:592-595`). -/
theorem coeff_sigma_shiftedGeomProdSeries {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    _root_.PowerSeries.coeff (sigma t j) (shiftedGeomProdSeries t j) = 1 := by
  rw [shiftedGeomProdSeries_eq_X_pow_sigma_mul ht j]
  have hshift_aux : ∀ m : ℕ, _root_.PowerSeries.coeff (0 + m)
      (geomProdSeries t j * _root_.PowerSeries.X ^ m) =
      _root_.PowerSeries.coeff 0 (geomProdSeries t j) :=
    fun m ↦ _root_.PowerSeries.coeff_mul_X_pow _ _ _
  have hshift : _root_.PowerSeries.coeff (sigma t j)
      (_root_.PowerSeries.X ^ (sigma t j) * geomProdSeries t j) =
      _root_.PowerSeries.coeff 0 (geomProdSeries t j) := by
    simpa only [zero_add, mul_comm] using hshift_aux (sigma t j)
  rw [hshift, _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_geomProdSeries]

/-- Truncation cutoff `J = truncIndex t N` (`\label{lem:bound-index-summands}`,
`unit-fractions-calc-time.tex:582`): the largest index `j ≤ N` satisfying `σ_j < N` (with
`truncIndex t 0 = 0`). -/
def truncIndex (t N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter fun j ↦ sigma t j < N).sup id

/-- `truncIndex t 0 = 0`. -/
@[simp]
theorem truncIndex_zero (t : ℕ) : truncIndex t 0 = 0 := by
  unfold truncIndex
  refine le_antisymm (Finset.sup_le fun k hk ↦ ?_) (Nat.zero_le _)
  rw [Finset.mem_filter] at hk
  omega

/-- `truncIndex t N ≤ N` for all `t` and `N`. -/
theorem truncIndex_le (t N : ℕ) : truncIndex t N ≤ N := by
  unfold truncIndex
  refine Finset.sup_le fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hk
  exact Nat.lt_succ_iff.mp hk.1

/-- For `1 ≤ t` and `1 ≤ N`, `j ≤ truncIndex t N` if and only if `σ_j < N`. -/
theorem le_truncIndex_iff_sigma_lt {t N : ℕ} (ht : 1 ≤ t) (hN : 1 ≤ N) {j : ℕ} :
    j ≤ truncIndex t N ↔ sigma t j < N := by
  have hmono : Monotone (sigma t) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    rw [sigma_succ]
    exact Nat.le_add_right _ _
  have h0_mem : 0 ∈ (Finset.range (N + 1)).filter (fun k ↦ sigma t k < N) := by
    simp only [Finset.mem_filter, Finset.mem_range, sigma_zero]
    omega
  constructor
  · intro hj
    have hsup_mem : truncIndex t N ∈ (Finset.range (N + 1)).filter (fun k ↦ sigma t k < N) := by
      obtain ⟨m, hm_mem, hm_max⟩ :=
        Finset.exists_max_image ((Finset.range (N + 1)).filter fun k ↦ sigma t k < N) id ⟨0, h0_mem⟩
      have hsup_eq : truncIndex t N = m := by
        apply le_antisymm
        · exact Finset.sup_le fun k hk ↦ hm_max k hk
        · exact Finset.le_sup (f := id) hm_mem
      rwa [hsup_eq]
    rw [Finset.mem_filter] at hsup_mem
    exact lt_of_le_of_lt (hmono hj) hsup_mem.2
  · intro hlt
    have hj_le_N : j < N + 1 := by
      have := le_sigma ht j
      omega
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_le_N, hlt⟩)

/-- **Exact Denominator Truncation (Lemma 4.1)**: for `1 ≤ t`, `truncIndex t N ≤ J`, and `n < N`,
`coeff n (huffmanDenPartial t J) = coeff n (huffmanDenSeries t)`. -/
theorem coeff_huffmanDenPartial_eq_of_lt {t N J n : ℕ} (ht : 1 ≤ t)
    (hJ : truncIndex t N ≤ J) (hn : n < N) :
    _root_.PowerSeries.coeff n (huffmanDenPartial t J) =
      _root_.PowerSeries.coeff n (huffmanDenSeries t) := by
  have hN : 1 ≤ N := by omega
  rw [coeff_huffmanDenSeries, coeff_huffmanDenPartial, coeff_huffmanDenPartial]
  have hvanish : ∀ j : ℕ, n < sigma t j →
      _root_.PowerSeries.coeff n
        ((-1 : _root_.PowerSeries ℤ) ^ j * shiftedGeomProdSeries t j) = 0 := by
    intro j hj
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · simp only [pow_mul, neg_one_sq, one_pow, one_mul,
        coeff_shiftedGeomProdSeries_of_lt_sigma ht hj]
    · simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul, map_neg,
        coeff_shiftedGeomProdSeries_of_lt_sigma ht hj, neg_zero]
  by_cases hnJ : n ≤ J
  · rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hnJ 1))]
    intro j hj_J hj_n
    rw [Finset.mem_range] at hj_J hj_n
    have hgt : n < j := by omega
    exact hvanish j (lt_of_lt_of_le hgt (le_sigma ht j))
  · push Not at hnJ
    symm
    rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (le_of_lt hnJ) 1))]
    intro j hj_n hj_J
    rw [Finset.mem_range] at hj_n hj_J
    have hnot_le : ¬ j ≤ truncIndex t N := by omega
    rw [le_truncIndex_iff_sigma_lt ht hN, not_lt] at hnot_le
    exact hvanish j (lt_of_lt_of_le hn hnot_le)

/-- **Exact Numerator Truncation (Lemma 4.1)**: for `1 ≤ t`, `truncIndex t N ≤ J`, and `n < N`,
`coeff n (huffmanNumPartial t J) = coeff n (huffmanNumSeries t)`. -/
theorem coeff_huffmanNumPartial_eq_of_lt {t N J n : ℕ} (ht : 1 ≤ t)
    (hJ : truncIndex t N ≤ J) (hn : n < N) :
    _root_.PowerSeries.coeff n (huffmanNumPartial t J) =
      _root_.PowerSeries.coeff n (huffmanNumSeries t) := by
  have hN : 1 ≤ N := by omega
  rw [coeff_huffmanNumSeries, coeff_huffmanNumPartial, coeff_huffmanNumPartial]
  have hvanish : ∀ j : ℕ, n < sigma t j →
      _root_.PowerSeries.coeff n
        ((-1 : _root_.PowerSeries ℤ) ^ j * _root_.PowerSeries.X ^ (hp t j) *
          shiftedGeomProdSeries t j) = 0 := by
    intro j hj
    rw [_root_.PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    rw [coeff_shiftedGeomProdSeries_of_lt_sigma ht (by omega : b < sigma t j), mul_zero]
  by_cases hnJ : n ≤ J
  · rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hnJ 1))]
    intro j hj_J hj_n
    rw [Finset.mem_range] at hj_J hj_n
    have hgt : n < j := by omega
    exact hvanish j (lt_of_lt_of_le hgt (le_sigma ht j))
  · push Not at hnJ
    symm
    rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (le_of_lt hnJ) 1))]
    intro j hj_n hj_J
    rw [Finset.mem_range] at hj_n hj_J
    have hnot_le : ¬ j ≤ truncIndex t N := by omega
    rw [le_truncIndex_iff_sigma_lt ht hN, not_lt] at hnot_le
    exact hvanish j (lt_of_lt_of_le hn hnot_le)

/-- Explicit uniform error bound for `truncIndex t N`: for `2 ≤ t` and `1 ≤ N`,
`|(truncIndex t N : ℝ) - Real.logb t N| ≤ 2`. -/
theorem abs_truncIndex_sub_logb_le_two {t N : ℕ} (ht : 2 ≤ t) (hN : 1 ≤ N) :
    |(truncIndex t N : ℝ) - Real.logb (t : ℝ) (N : ℝ)| ≤ 2 := by
  have ht1 : 1 ≤ t := by omega
  have ht_real : (1 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hlogt_self : Real.logb (t : ℝ) (t : ℝ) = 1 := by
    rw [Real.logb, div_self (ne_of_gt (Real.log_pos ht_real))]
  set J := truncIndex t N
  have hupper : (J : ℝ) - Real.logb (t : ℝ) (N : ℝ) ≤ 2 := by
    by_cases hJ0 : J = 0
    · rw [hJ0, Nat.cast_zero, zero_sub]
      have hlog_nonneg : 0 ≤ Real.logb (t : ℝ) (N : ℝ) :=
        Real.logb_nonneg ht_real (by exact_mod_cast hN)
      linarith
    · have hJ1 : 1 ≤ J := Nat.pos_of_ne_zero hJ0
      have hsig_lt : sigma t J < N := (le_truncIndex_iff_sigma_lt ht1 hN).mp le_rfl
      have hpow_le : t ^ (J - 1) ≤ sigma t J := by
        calc t ^ (J - 1) ≤ hp t J := pow_pred_le_hp hJ1
          _ ≤ sigma t (J - 1) + hp t J := Nat.le_add_left _ _
          _ = sigma t J := by
            conv_rhs => rw [← Nat.sub_add_cancel hJ1, sigma_succ, Nat.sub_add_cancel hJ1]
      have hpow_lt : ((t : ℝ) ^ (J - 1)) < (N : ℝ) := by
        have : t ^ (J - 1) < N := lt_of_le_of_lt hpow_le hsig_lt
        exact_mod_cast this
      have hlog_lt : ((J - 1 : ℕ) : ℝ) < Real.logb (t : ℝ) (N : ℝ) := by
        have := Real.logb_lt_logb ht_real (by positivity) hpow_lt
        rwa [Real.logb_pow, hlogt_self, mul_one] at this
      rw [Nat.cast_sub hJ1, Nat.cast_one] at hlog_lt
      linarith
  have hlower : -2 ≤ (J : ℝ) - Real.logb (t : ℝ) (N : ℝ) := by
    have hnot_le : ¬ (J + 1 ≤ truncIndex t N) := by omega
    rw [le_truncIndex_iff_sigma_lt ht1 hN, not_lt] at hnot_le
    have hclosed := sigma_closed_form_nat ht1 (J + 1)
    have h1_le_sq : 1 ≤ (t - 1) ^ 2 := by
      have : 1 ≤ t - 1 := by omega
      nlinarith
    have hN_le_pow : N ≤ t ^ (J + 2) := by
      calc N ≤ sigma t (J + 1) := hnot_le
        _ ≤ (t - 1) ^ 2 * sigma t (J + 1) := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ (t - 1) ^ 2 * sigma t (J + 1) + (J + 1) * (t - 1) + t := by omega
        _ = t ^ (J + 2) := hclosed
    have hN_real : (N : ℝ) ≤ (t : ℝ) ^ (J + 2) := by exact_mod_cast hN_le_pow
    have hlog_le : Real.logb (t : ℝ) (N : ℝ) ≤ ((J + 2 : ℕ) : ℝ) := by
      have := Real.logb_le_logb_of_le ht_real (by exact_mod_cast hN) hN_real
      rwa [Real.logb_pow, hlogt_self, mul_one] at this
    push_cast at hlog_le
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- **Lemma 4.1 (`\label{lem:bound-index-summands}`, `unit-fractions-calc-time.tex:577-584`)**:
for any fixed integer `t ≥ 2`, the truncation cutoff `J(N) = truncIndex t N` satisfies
`J(N) = log_t N + O(1)` as `N → ∞`, and truncating both numerator and denominator of
`\eqref{eq:power-series}` at `j ≤ J(N)` preserves all coefficients `< N`. -/
theorem lem_bound_index_summands {t : ℕ} (ht : 2 ≤ t) :
    ((fun N : ℕ ↦ (truncIndex t N : ℝ) - Real.logb (t : ℝ) (N : ℝ)) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ)) ∧
    ∀ N n : ℕ, n < N →
      _root_.PowerSeries.coeff n (huffmanNumPartial t (truncIndex t N)) =
        _root_.PowerSeries.coeff n (huffmanNumSeries t) ∧
      _root_.PowerSeries.coeff n (huffmanDenPartial t (truncIndex t N)) =
        _root_.PowerSeries.coeff n (huffmanDenSeries t) := by
  refine ⟨?_, fun N n hn ↦ ⟨coeff_huffmanNumPartial_eq_of_lt (by omega) le_rfl hn,
    coeff_huffmanDenPartial_eq_of_lt (by omega) le_rfl hn⟩⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  exact abs_truncIndex_sub_logb_le_two ht hN

/-! ### 3. Lemma 4.2 (`\label{lemma:coefficients-product-geometric}`) -/

private lemma coeff_geomProdSeries_nonneg (t j n : ℕ) :
    0 ≤ _root_.PowerSeries.coeff n (geomProdSeries t j) := by
  induction j generalizing n with
  | zero =>
    simp only [geomProdSeries_zero, _root_.PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ j ih =>
    rw [geomProdSeries_succ, _root_.PowerSeries.coeff_mul]
    apply Finset.sum_nonneg
    rintro ⟨a, b⟩ _
    refine mul_nonneg (ih a) ?_
    rw [coeff_geomSeries]
    split_ifs <;> norm_num

private lemma card_dvd_antidiagonal_le {m h : ℕ} :
    ((Finset.antidiagonal m).filter fun p : ℕ × ℕ ↦ h ∣ p.2).card ≤ m / h + 1 := by
  let qMap : (ℕ × ℕ) → ℕ := fun p ↦ p.2 / h
  have hinj : Set.InjOn qMap
      (((Finset.antidiagonal m).filter fun p : ℕ × ℕ ↦ h ∣ p.2) : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at h₁ h₂
    dsimp only [qMap] at heq
    have hb : b₁ = b₂ := by
      rw [← Nat.div_mul_cancel h₁.2, ← Nat.div_mul_cancel h₂.2, heq]
    have ha : a₁ = a₂ := by omega
    exact Prod.ext ha hb
  have hsub : (((Finset.antidiagonal m).filter fun p : ℕ × ℕ ↦ h ∣ p.2).image qMap) ⊆
      Finset.range (m / h + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hab
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (by omega : b ≤ m)
  calc ((Finset.antidiagonal m).filter fun p : ℕ × ℕ ↦ h ∣ p.2).card
      = (((Finset.antidiagonal m).filter fun p : ℕ × ℕ ↦ h ∣ p.2).image qMap).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (m / h + 1)).card := Finset.card_le_card hsub
    _ = m / h + 1 := Finset.card_range _

private lemma coeff_geomProdSeries_step_le {t j N : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hprev : ∀ m ≤ N, (_root_.PowerSeries.coeff (R := ℤ) m (geomProdSeries t j) : ℝ) ≤ B) :
    ∀ m ≤ N, (_root_.PowerSeries.coeff (R := ℤ) m (geomProdSeries t (j + 1)) : ℝ) ≤
      ((N / hp t (j + 1) + 1 : ℕ) : ℝ) * B := by
  intro m hm
  have hmul : _root_.PowerSeries.coeff m (geomProdSeries t (j + 1)) =
      ∑ p ∈ (Finset.antidiagonal m).filter (fun p : ℕ × ℕ ↦ hp t (j + 1) ∣ p.2),
        _root_.PowerSeries.coeff p.1 (geomProdSeries t j) := by
    rw [geomProdSeries_succ, _root_.PowerSeries.coeff_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
    rw [coeff_geomSeries]
    split_ifs <;> ring
  rw [hmul, Int.cast_sum]
  calc ∑ x ∈ (Finset.antidiagonal m).filter (fun p : ℕ × ℕ ↦ hp t (j + 1) ∣ p.2),
          (_root_.PowerSeries.coeff (R := ℤ) x.1 (geomProdSeries t j) : ℝ)
      ≤ ∑ _x ∈ (Finset.antidiagonal m).filter (fun p : ℕ × ℕ ↦ hp t (j + 1) ∣ p.2), B := by
        refine Finset.sum_le_sum fun ⟨a, b⟩ hab ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hab
        exact hprev a (by omega)
    _ = (((Finset.antidiagonal m).filter (fun p : ℕ × ℕ ↦ hp t (j + 1) ∣ p.2)).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m / hp t (j + 1) + 1 : ℕ) : ℝ) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast card_dvd_antidiagonal_le
    _ ≤ ((N / hp t (j + 1) + 1 : ℕ) : ℝ) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast Nat.add_le_add_right (Nat.div_le_div_right hm) 1

private lemma prod_geom_inv_pow_eq (t K : ℕ) (ht : 1 ≤ t) :
    (∏ r ∈ Finset.range K, (1 : ℝ) / (t : ℝ) ^ r) =
      (1 : ℝ) / ((t : ℝ) ^ (K * (K - 1) / 2)) := by
  induction K with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, zero_mul, Nat.zero_div, pow_zero,
      div_one]
  | succ K ih =>
    rw [Finset.prod_range_succ, ih, Nat.add_sub_cancel]
    have hsum : K * (K - 1) / 2 + K = (K + 1) * K / 2 := by
      rcases K with _ | m
      · simp
      · have h2 : 2 ∣ (m + 1) * m := even_iff_two_dvd.mp (Nat.even_mul_pred_self (m + 1))
        rcases h2 with ⟨q, hq⟩
        have hq' : (m + 2) * (m + 1) = 2 * (q + (m + 1)) := by linarith
        rw [Nat.add_sub_cancel, hq, Nat.mul_div_right _ (by decide : 0 < 2),
          show m + 1 + 1 = m + 2 from rfl, hq', Nat.mul_div_right _ (by decide : 0 < 2)]
    have ht_ne : (t : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    rw [one_div_mul_one_div, ← pow_add, hsum]

/-- Uniform exponential bound on the `n`-th coefficient (`n ≤ N`, `N ≥ 2`) of
`geomProdSeries t j` for any `j : ℕ` (`\eqref{eq:coefficients-bound}`,
`unit-fractions-calc-time.tex:672-674`). -/
theorem coeff_geomProdSeries_le_exp {t N j n : ℕ} (ht : 2 ≤ t) (hN : 2 ≤ N) (hn : n ≤ N) :
    |(_root_.PowerSeries.coeff (R := ℤ) n (geomProdSeries t j) : ℝ)| ≤
      Real.exp ((Real.log (N : ℝ)) ^ 2 / (2 * Real.log (t : ℝ)) +
        (Real.log 2 / Real.log (t : ℝ) + 1 / 2) * Real.log (N : ℝ) +
        (Real.log 2 + Real.log (t : ℝ) / 2)) := by
  have ht1 : 1 ≤ t := by omega
  have hnonneg : 0 ≤ (_root_.PowerSeries.coeff (R := ℤ) n (geomProdSeries t j) : ℝ) := by
    exact_mod_cast coeff_geomProdSeries_nonneg t j n
  rw [abs_of_nonneg hnonneg]
  set K := Nat.log t N + 1
  have hbound_prod : ∀ k m : ℕ, m ≤ N →
      (_root_.PowerSeries.coeff (R := ℤ) m (geomProdSeries t k) : ℝ) ≤
        ∏ r ∈ Finset.range (min k K), ((2 * (N : ℝ)) / (t : ℝ) ^ r) := by
    intro k
    induction k with
    | zero =>
      intro m _
      simp only [geomProdSeries_zero, Nat.zero_min, Finset.range_zero,
        _root_.PowerSeries.coeff_one]
      split_ifs <;> norm_num
    | succ k ih =>
      intro m hm
      have hprod_nonneg : 0 ≤ ∏ r ∈ Finset.range (min k K), ((2 * (N : ℝ)) / (t : ℝ) ^ r) :=
        Finset.prod_nonneg fun r _ ↦ by positivity
      have hstep := coeff_geomProdSeries_step_le hprod_nonneg (fun m' hm' ↦ ih m' hm') m hm
      by_cases hk : k < K
      · have hmin1 : min (k + 1) K = min k K + 1 := by omega
        have hmin0 : min k K = k := Nat.min_eq_left (le_of_lt hk)
        rw [hmin1, Finset.prod_range_succ, hmin0, mul_comm _ ((2 * (N : ℝ)) / (t : ℝ) ^ k)]
        rw [hmin0] at hstep hprod_nonneg
        refine le_trans hstep (mul_le_mul_of_nonneg_right ?_ hprod_nonneg)
        have hpow_le_hp : t ^ k ≤ hp t (k + 1) := pow_pred_le_hp (Nat.succ_pos k)
        have hpow_le_N : t ^ k ≤ N := Nat.pow_le_of_le_log (by omega) (by omega)
        have hdiv_le : N / hp t (k + 1) ≤ N / t ^ k :=
          Nat.div_le_div_left hpow_le_hp (Nat.pow_pos (by omega))
        have hcast_div : ((N / hp t (k + 1) + 1 : ℕ) : ℝ) ≤ (N : ℝ) / (t : ℝ) ^ k + 1 := by
          push_cast
          have : ((N / t ^ k : ℕ) : ℝ) ≤ (N : ℝ) / (t : ℝ) ^ k := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self N (t ^ k)
          have h1 : ((N / hp t (k + 1) : ℕ) : ℝ) ≤ ((N / t ^ k : ℕ) : ℝ) := by
            exact_mod_cast hdiv_le
          linarith
        have h1_le_div : (1 : ℝ) ≤ (N : ℝ) / (t : ℝ) ^ k := by
          rw [one_le_div (by positivity)]
          exact_mod_cast hpow_le_N
        rw [mul_div_assoc]
        linarith
      · push Not at hk
        have hmin_eq : min (k + 1) K = min k K := by omega
        rw [hmin_eq]
        have hN_lt_pow : N < t ^ k := Nat.lt_pow_of_log_lt ht (by omega : Nat.log t N < k)
        have hN_lt_hp : N < hp t (k + 1) :=
          lt_of_lt_of_le hN_lt_pow (pow_pred_le_hp (Nat.succ_pos k))
        have hdiv0 : N / hp t (k + 1) = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hN_lt_hp)
        rw [hdiv0, zero_add, Nat.cast_one, one_mul] at hstep
        exact hstep
  have hmono_K : ∀ {m K' : ℕ}, m ≤ K' → K' ≤ K →
      ∏ r ∈ Finset.range m, ((2 * (N : ℝ)) / (t : ℝ) ^ r) ≤
        ∏ r ∈ Finset.range K', ((2 * (N : ℝ)) / (t : ℝ) ^ r) := by
    intro m K' hm
    induction hm with
    | refl => intro _; exact le_rfl
    | @step k hk ih =>
      intro hkK
      refine le_trans (ih (by omega)) ?_
      rw [Finset.prod_range_succ]
      refine le_mul_of_one_le_right (Finset.prod_nonneg fun r _ ↦ by positivity) ?_
      rw [one_le_div (by positivity)]
      have hpow_le_N : t ^ k ≤ N := Nat.pow_le_of_le_log (by omega) (by omega)
      have hpow_real : (t : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast hpow_le_N
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      linarith
  have h1 := le_trans (hbound_prod j n hn) (hmono_K (Nat.min_le_right j K) le_rfl)
  have hprod_eval : (∏ r ∈ Finset.range K, ((2 * (N : ℝ)) / (t : ℝ) ^ r)) =
      (2 * (N : ℝ)) ^ K / (t : ℝ) ^ (K * (K - 1) / 2) := by
    have hrew : (∏ r ∈ Finset.range K, ((2 * (N : ℝ)) / (t : ℝ) ^ r)) =
        ∏ r ∈ Finset.range K, ((2 * (N : ℝ)) * ((1 : ℝ) / (t : ℝ) ^ r)) :=
      Finset.prod_congr rfl fun r _ ↦ div_eq_mul_one_div _ _
    rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      prod_geom_inv_pow_eq t K ht1, ← div_eq_mul_one_div]
  rw [hprod_eval] at h1
  have hpos_rhs : 0 < (2 * (N : ℝ)) ^ K / (t : ℝ) ^ (K * (K - 1) / 2) := by positivity
  refine le_trans h1 ?_
  rw [← Real.exp_log hpos_rhs]
  apply Real.exp_le_exp.mpr
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast ht)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set L : ℝ := Real.log (N : ℝ) / Real.log (t : ℝ)
  have hL_def : Real.log (N : ℝ) = L * Real.log (t : ℝ) := by
    dsimp only [L]
    exact (div_mul_cancel₀ _ (ne_of_gt hlogt_pos)).symm
  have hK_le : (K : ℝ) ≤ L + 1 := by
    have hpow : (t : ℝ) ^ (Nat.log t N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self t (by omega : N ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have : (Nat.log t N : ℝ) ≤ L := (le_div_iff₀ hlogt_pos).mpr hlog
    dsimp only [K]
    push_cast
    linarith
  have hL_lt_K : L < (K : ℝ) := by
    have hpow : (N : ℝ) < (t : ℝ) ^ K := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < t) N
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    exact (div_lt_iff₀ hlogt_pos).mpr hlog
  have hhalf_eq : ((K * (K - 1) / 2 : ℕ) : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
    rcases Nat.even_or_odd' K with ⟨m, hm | hm⟩
    · have hdvd : 2 ∣ K * (K - 1) := by
        rw [hm, mul_assoc]
        exact dvd_mul_right 2 _
      rw [Nat.cast_div hdvd (by norm_num)]
      push_cast [Nat.cast_sub (by dsimp [K]; omega : 1 ≤ K)]
      ring
    · have hdvd : 2 ∣ K * (K - 1) := by
        rw [hm, Nat.add_sub_cancel, ← mul_assoc, mul_comm _ 2, mul_assoc]
        exact dvd_mul_right 2 _
      rw [Nat.cast_div hdvd (by norm_num)]
      push_cast [Nat.cast_sub (by dsimp [K]; omega : 1 ≤ K)]
      ring
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, hhalf_eq, hL_def]
  have hsq_nonneg : 0 ≤ ((K : ℝ) - L) ^ 2 * (Real.log (t : ℝ) / 2) := by positivity
  have halg : (K : ℝ) * (Real.log 2 + L * Real.log (t : ℝ)) -
      (K : ℝ) * ((K : ℝ) - 1) / 2 * Real.log (t : ℝ) =
      (L * Real.log (t : ℝ)) ^ 2 / (2 * Real.log (t : ℝ)) +
        (K : ℝ) * (Real.log 2 + Real.log (t : ℝ) / 2) -
        ((K : ℝ) - L) ^ 2 * (Real.log (t : ℝ) / 2) := by
    field_simp [ne_of_gt hlogt_pos]
    ring
  rw [halg]
  have hK_mul_le : (K : ℝ) * (Real.log 2 + Real.log (t : ℝ) / 2) ≤
      (L + 1) * (Real.log 2 + Real.log (t : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right hK_le (by positivity)
  have hL_rewrite : (L + 1) * (Real.log 2 + Real.log (t : ℝ) / 2) =
      (Real.log 2 / Real.log (t : ℝ) + 1 / 2) * (L * Real.log (t : ℝ)) +
        (Real.log 2 + Real.log (t : ℝ) / 2) := by
    field_simp [ne_of_gt hlogt_pos]
  linarith

/-- Uniform magnitude bound for `huffmanNumPartial t J` and `huffmanDenPartial t J`: for `1 ≤ t`
and any `J, n : ℕ`, `|coeff n (huffmanDenPartial t J)|` and `|coeff n (huffmanNumPartial t J)|` are
at most `(J + 1) * max_{m ≤ n} coeff m (geomProdSeries t J)`. -/
theorem abs_coeff_partial_le_mul_geomProd {t J n : ℕ} (ht : 1 ≤ t) :
    (∃ m ≤ n, |_root_.PowerSeries.coeff n (huffmanDenPartial t J)| ≤
      (J + 1 : ℤ) * _root_.PowerSeries.coeff m (geomProdSeries t J)) ∧
    (∃ m ≤ n, |_root_.PowerSeries.coeff n (huffmanNumPartial t J)| ≤
      (J + 1 : ℤ) * _root_.PowerSeries.coeff m (geomProdSeries t J)) := by
  have hmono_j : ∀ {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (k : ℕ),
      _root_.PowerSeries.coeff k (geomProdSeries t j₁) ≤
        _root_.PowerSeries.coeff k (geomProdSeries t j₂) := by
    intro j₁ j₂ hj
    induction hj with
    | refl => intro k; exact le_rfl
    | @step j₂ _ ih =>
      intro k
      rw [geomProdSeries_succ, _root_.PowerSeries.coeff_mul]
      have hmem : (k, 0) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (add_zero k)
      have hterm : _root_.PowerSeries.coeff k (geomProdSeries t j₂) ≤
          _root_.PowerSeries.coeff k (geomProdSeries t j₂) *
            _root_.PowerSeries.coeff 0 (geomSeries (hp t (j₂ + 1))) := by
        rw [coeff_geomSeries, ite_eq_left (dvd_zero _), mul_one]
      refine le_trans (ih k) (le_trans hterm ?_)
      refine Finset.single_le_sum
        (f := fun p : ℕ × ℕ ↦
          _root_.PowerSeries.coeff p.1 (geomProdSeries t j₂) *
            _root_.PowerSeries.coeff p.2 (geomSeries (hp t (j₂ + 1))))
        (fun ⟨a, b⟩ _ ↦ ?_) hmem
      refine mul_nonneg (coeff_geomProdSeries_nonneg t j₂ a) ?_
      rw [coeff_geomSeries]
      split_ifs <;> norm_num
  obtain ⟨m_max, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun m ↦ _root_.PowerSeries.coeff m (geomProdSeries t J))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  have hm_le : m_max ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
  set M_val := _root_.PowerSeries.coeff m_max (geomProdSeries t J)
  have hM_nonneg : 0 ≤ M_val := coeff_geomProdSeries_nonneg t J m_max
  have hterm_den : ∀ j ≤ J,
      |_root_.PowerSeries.coeff n
        ((-1 : _root_.PowerSeries ℤ) ^ j * shiftedGeomProdSeries t j)| ≤ M_val := by
    intro j hj
    have habs_sign : |_root_.PowerSeries.coeff n
        ((-1 : _root_.PowerSeries ℤ) ^ j * shiftedGeomProdSeries t j)| =
        |_root_.PowerSeries.coeff n (shiftedGeomProdSeries t j)| := by
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · simp only [pow_mul, neg_one_sq, one_pow, one_mul]
      · simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul, map_neg,
          abs_neg]
    rw [habs_sign]
    by_cases hlt : n < sigma t j
    · rw [coeff_shiftedGeomProdSeries_of_lt_sigma ht hlt, abs_zero]
      exact hM_nonneg
    · push Not at hlt
      rw [shiftedGeomProdSeries_eq_X_pow_sigma_mul ht j]
      have hshift : _root_.PowerSeries.coeff n
          (_root_.PowerSeries.X ^ (sigma t j) * geomProdSeries t j) =
          _root_.PowerSeries.coeff (n - sigma t j) (geomProdSeries t j) := by
        conv_lhs => rw [show n = (n - sigma t j) + sigma t j by omega, mul_comm,
          _root_.PowerSeries.coeff_mul_X_pow]
      rw [hshift, abs_of_nonneg (coeff_geomProdSeries_nonneg t j _)]
      exact le_trans (hmono_j hj (n - sigma t j))
        (hm_max (n - sigma t j) (Finset.mem_range.mpr (by omega)))
  have hterm_num : ∀ j ≤ J,
      |_root_.PowerSeries.coeff n
        ((-1 : _root_.PowerSeries ℤ) ^ j * _root_.PowerSeries.X ^ (hp t j) *
          shiftedGeomProdSeries t j)| ≤ M_val := by
    intro j hj
    have habs_sign : |_root_.PowerSeries.coeff n
        ((-1 : _root_.PowerSeries ℤ) ^ j * _root_.PowerSeries.X ^ (hp t j) *
          shiftedGeomProdSeries t j)| =
        |_root_.PowerSeries.coeff n
          (_root_.PowerSeries.X ^ (hp t j) * shiftedGeomProdSeries t j)| := by
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · simp only [pow_mul, neg_one_sq, one_pow, one_mul]
      · simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_mul,
          map_neg, abs_neg]
    rw [habs_sign, shiftedGeomProdSeries_eq_X_pow_sigma_mul ht j, ← mul_assoc, ← pow_add]
    by_cases hlt : n < hp t j + sigma t j
    · have h0 : _root_.PowerSeries.coeff n
          (_root_.PowerSeries.X ^ (hp t j + sigma t j) * geomProdSeries t j) = 0 := by
        rw [_root_.PowerSeries.coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        rw [_root_.PowerSeries.coeff_X_pow, ite_eq_right (by omega : a ≠
          hp t j + sigma t j), zero_mul]
      rw [h0, abs_zero]
      exact hM_nonneg
    · push Not at hlt
      have hshift : _root_.PowerSeries.coeff n
          (_root_.PowerSeries.X ^ (hp t j + sigma t j) * geomProdSeries t j) =
          _root_.PowerSeries.coeff (n - (hp t j + sigma t j)) (geomProdSeries t j) := by
        conv_lhs => rw [show n = (n - (hp t j + sigma t j)) + (hp t j + sigma t j) by omega,
          mul_comm, _root_.PowerSeries.coeff_mul_X_pow]
      rw [hshift, abs_of_nonneg (coeff_geomProdSeries_nonneg t j _)]
      exact le_trans (hmono_j hj _) (hm_max _ (Finset.mem_range.mpr (by omega)))
  refine ⟨⟨m_max, hm_le, ?_⟩, ⟨m_max, hm_le, ?_⟩⟩
  · rw [coeff_huffmanDenPartial]
    calc |∑ j ∈ Finset.range (J + 1),
            _root_.PowerSeries.coeff n
              ((-1 : _root_.PowerSeries ℤ) ^ j * shiftedGeomProdSeries t j)|
        ≤ ∑ j ∈ Finset.range (J + 1),
            |_root_.PowerSeries.coeff n
              ((-1 : _root_.PowerSeries ℤ) ^ j * shiftedGeomProdSeries t j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (J + 1), M_val :=
          Finset.sum_le_sum fun j hj ↦ hterm_den j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = (J + 1 : ℤ) * M_val := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  · rw [coeff_huffmanNumPartial]
    calc |∑ j ∈ Finset.range (J + 1),
            _root_.PowerSeries.coeff n
              ((-1 : _root_.PowerSeries ℤ) ^ j * _root_.PowerSeries.X ^ (hp t j) *
                shiftedGeomProdSeries t j)|
        ≤ ∑ j ∈ Finset.range (J + 1),
            |_root_.PowerSeries.coeff n
              ((-1 : _root_.PowerSeries ℤ) ^ j * _root_.PowerSeries.X ^ (hp t j) *
                shiftedGeomProdSeries t j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (J + 1), M_val :=
          Finset.sum_le_sum fun j hj ↦ hterm_num j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = (J + 1 : ℤ) * M_val := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Explicit bit-length bound for Lemma 4.2: for every fixed `t ≥ 2`, there exists `C : ℝ`
(`0 < C`) such that for all `N ≥ 2`, all `j ≤ truncIndex t N`, and all `n ≤ N`, the binary
bit-lengths of the `n`-th coefficients of `geomProdSeries t j`, `huffmanNumSeries t`,
`huffmanDenSeries t`, `huffmanNumPartial t j`, and `huffmanDenPartial t j` are all at most
`(Real.log N)^2 / (2 * Real.log 2 * Real.log t) + C * Real.log N`. -/
theorem exists_bitLength_bound_lemma_4_2 {t : ℕ} (ht : 2 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      let bound := (Real.log (N : ℝ)) ^ 2 / (2 * Real.log 2 * Real.log (t : ℝ)) +
        C * Real.log (N : ℝ)
      (∀ j ≤ truncIndex t N, ∀ n ≤ N,
        (intBitLength (_root_.PowerSeries.coeff n (geomProdSeries t j)) : ℝ) ≤ bound ∧
        (intBitLength (_root_.PowerSeries.coeff n (huffmanNumPartial t j)) : ℝ) ≤ bound ∧
        (intBitLength (_root_.PowerSeries.coeff n (huffmanDenPartial t j)) : ℝ) ≤ bound) ∧
      (∀ n ≤ N,
        (intBitLength (_root_.PowerSeries.coeff n (huffmanNumSeries t)) : ℝ) ≤ bound ∧
        (intBitLength (_root_.PowerSeries.coeff n (huffmanDenSeries t)) : ℝ) ≤ bound) := by
  have ht1 : 1 ≤ t := by omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast ht)
  set A₁ : ℝ := Real.log 2 / Real.log (t : ℝ) + 1 / 2
  set A₀ : ℝ := Real.log 2 + Real.log (t : ℝ) / 2
  -- Notice `N + 2 ≤ N ^ 2` for `N ≥ 2`, so `log(J + 1) ≤ log(N + 2) ≤ 2 log N`.
  set C : ℝ := (A₁ + 2) / Real.log 2 + (A₀ / Real.log 2 + 2) / Real.log 2
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  dsimp only
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hcore : ∀ (K : ℕ) (z : ℤ), K ≤ N + 1 →
      (∃ m ≤ N, |z| ≤ (K + 1 : ℤ) * _root_.PowerSeries.coeff m (geomProdSeries t K)) →
      (intBitLength z : ℝ) ≤
        (Real.log (N : ℝ)) ^ 2 / (2 * Real.log 2 * Real.log (t : ℝ)) +
          C * Real.log (N : ℝ) := by
    intro K z hKN ⟨m, hmN, hz_le⟩
    set E := (Real.log (N : ℝ)) ^ 2 / (2 * Real.log (t : ℝ)) +
      A₁ * Real.log (N : ℝ) + A₀
    have hE_nonneg : 0 ≤ E := by positivity
    have hexp_m := coeff_geomProdSeries_le_exp ht hN hmN (j := K)
    have hcoeff_nn : 0 ≤ (_root_.PowerSeries.coeff (R := ℤ) m (geomProdSeries t K) : ℝ) := by
      exact_mod_cast coeff_geomProdSeries_nonneg t K m
    rw [abs_of_nonneg hcoeff_nn] at hexp_m
    set B : ℝ := ((K + 1 : ℕ) : ℝ) * Real.exp E
    have hB₁ : 1 ≤ B := by
      have hK1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos K
      have hexp1 : (1 : ℝ) ≤ Real.exp E := Real.one_le_exp hE_nonneg
      nlinarith
    have hz_real : (|z| : ℝ) ≤ B := by
      have hz_cast : (|z| : ℝ) ≤ ((K + 1 : ℕ) : ℝ) *
          (_root_.PowerSeries.coeff (R := ℤ) m (geomProdSeries t K) : ℝ) := by
        exact_mod_cast hz_le
      exact le_trans hz_cast (mul_le_mul_of_nonneg_left hexp_m (by positivity))
    have hbit := intBitLength_le_log_div_log_two_add_one hB₁ hz_real
    have hK_le_sq : ((K + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : K + 1 ≤ N ^ 2 := by nlinarith
      exact_mod_cast this
    have hlogB : Real.log B ≤ 2 * Real.log (N : ℝ) + E := by
      dsimp only [B]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
      have hlogK : Real.log ((K + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        have := Real.log_le_log (by positivity) hK_le_sq
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      linarith
    have hdiv_le : Real.log B / Real.log 2 + 1 ≤ (2 * Real.log (N : ℝ) + E) / Real.log 2 + 1 := by
      gcongr
    refine le_trans hbit (le_trans hdiv_le ?_)
    have hexpand : (2 * Real.log (N : ℝ) + E) / Real.log 2 + 1 =
        (Real.log (N : ℝ)) ^ 2 / (2 * Real.log 2 * Real.log (t : ℝ)) +
          ((A₁ + 2) / Real.log 2) * Real.log (N : ℝ) + (A₀ / Real.log 2 + 1) := by
      dsimp only [E]
      field_simp [ne_of_gt hlog2, ne_of_gt hlogt]
      ring
    rw [hexpand]
    have hconst_le : A₀ / Real.log 2 + 1 ≤
        ((A₀ / Real.log 2 + 2) / Real.log 2) * Real.log (N : ℝ) := by
      have h1 : Real.log 2 ≤ Real.log (N : ℝ) := hlogN_ge
      have h2 : (A₀ / Real.log 2 + 2) ≤ ((A₀ / Real.log 2 + 2) / Real.log 2) * Real.log (N : ℝ) :=
        by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    dsimp only [C]
    linarith
  have htrunc_le : truncIndex t N ≤ N + 1 :=
    le_trans (truncIndex_le t N) (Nat.le_succ N)
  refine ⟨fun j hj n hn ↦ ⟨?_, ?_, ?_⟩, fun n hn ↦ ⟨?_, ?_⟩⟩
  · refine hcore j (_root_.PowerSeries.coeff n (geomProdSeries t j)) (le_trans hj htrunc_le)
      ⟨n, hn, ?_⟩
    rw [abs_of_nonneg (coeff_geomProdSeries_nonneg t j n)]
    have h1 : (1 : ℤ) ≤ (j + 1 : ℤ) := by omega
    exact le_mul_of_one_le_left (coeff_geomProdSeries_nonneg t j n) h1
  · rcases (abs_coeff_partial_le_mul_geomProd ht1 (J := j) (n := n)).2 with ⟨m, hmn, hm⟩
    exact hcore j _ (le_trans hj htrunc_le) ⟨m, le_trans hmn hn, hm⟩
  · rcases (abs_coeff_partial_le_mul_geomProd ht1 (J := j) (n := n)).1 with ⟨m, hmn, hm⟩
    exact hcore j _ (le_trans hj htrunc_le) ⟨m, le_trans hmn hn, hm⟩
  · rw [coeff_huffmanNumSeries]
    rcases (abs_coeff_partial_le_mul_geomProd ht1 (J := n) (n := n)).2 with ⟨m, hmn, hm⟩
    exact hcore n _ (by omega) ⟨m, le_trans hmn hn, hm⟩
  · rw [coeff_huffmanDenSeries]
    rcases (abs_coeff_partial_le_mul_geomProd ht1 (J := n) (n := n)).1 with ⟨m, hmn, hm⟩
    exact hcore n _ (by omega) ⟨m, le_trans hmn hn, hm⟩

/-- **Lemma 4.2 (`\label{lemma:coefficients-product-geometric}`,
`unit-fractions-calc-time.tex:618-634`)**: for any fixed `t ≥ 2`, the maximum bit-length over all
`n ≤ N` and `j ≤ truncIndex t N` of the `n`-th coefficient of `∏_{i=1}^j 1 / (1 - q^{[i]_t})`, as
well as the `n`-th coefficients (`n ≤ N`) of the numerator and denominator of
`\eqref{eq:power-series}`, is bounded by `(log N)^2 / (2 (log 2) (log t)) + O(log N)`. -/
theorem lemma_coefficients_product_geometric {t : ℕ} (ht : 2 ≤ t) :
    let mainTerm : ℕ → ℝ := fun N ↦
      (Real.log (N : ℝ)) ^ 2 / (2 * Real.log 2 * Real.log (t : ℝ))
    (∃ errProd : ℕ → ℝ,
      errProd =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ)) ∧
      ∀ᶠ N : ℕ in atTop, ∀ j ≤ truncIndex t N, ∀ n ≤ N,
        (intBitLength (_root_.PowerSeries.coeff n (geomProdSeries t j)) : ℝ) ≤
          mainTerm N + errProd N) ∧
    (∃ errNumDen : ℕ → ℝ,
      errNumDen =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ)) ∧
      ∀ᶠ N : ℕ in atTop, ∀ n ≤ N,
        (intBitLength (_root_.PowerSeries.coeff n (huffmanNumSeries t)) : ℝ) ≤
          mainTerm N + errNumDen N ∧
        (intBitLength (_root_.PowerSeries.coeff n (huffmanDenSeries t)) : ℝ) ≤
          mainTerm N + errNumDen N) := by
  rcases exists_bitLength_bound_lemma_4_2 ht with ⟨C, hC_pos, hbound⟩
  have hBigO : (fun N : ℕ ↦ C * Real.log (N : ℝ)) =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ)) :=
    Asymptotics.isBigO_const_mul_self C (fun N : ℕ ↦ Real.log (N : ℝ)) atTop
  refine ⟨⟨fun N ↦ C * Real.log (N : ℝ), hBigO, Filter.eventually_atTop.mpr ⟨2, fun N hN j hj n hn ↦
    ((hbound N hN).1 j hj n hn).1⟩⟩,
    ⟨fun N ↦ C * Real.log (N : ℝ), hBigO, Filter.eventually_atTop.mpr ⟨2, fun N hN n hn ↦
      (hbound N hN).2 n hn⟩⟩⟩

end Papers.arxiv_1901_11343
