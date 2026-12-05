module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.AntiConcentration
public import Papers.arxiv_1908_11255.SmoothedDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card

/-!
# Heavy-Tailed Rich-Vector Approximation, Small-Ball Control, and Counting

Sections 4.5 and 4.6 (analytic core) of Vishesh Jain, *Quantitative invertibility of random
matrices: a combinatorial perspective* (`arXiv:1908.11255v3`), under standard Lean axioms.

## Main declarations

* `condGoodLevyConc_two_mul_le`: planar 7-disk covering bound
  `condGoodLevyConc v μ ε (2 * r) ≤ 7 * condGoodLevyConc v μ ε r`.
* `exists_mem_richHeavyJL_of_mem_richHeavy`: pigeonhole and dyadic partition of `richHeavy` into
  the strata `richHeavyJL` (`j ≤ smoothedJ β n`, `ℓ ≤ smoothedL β`).
* `approximate_jl`: Diophantine Gaussian-integer approximation for vectors in `richHeavyJL`
  (Lemma 4.14).
* `control_sbp_heavy`: uniform small-ball upper bound on `condGoodLevyConc` at scale `3 * S` for
  approximants in `approxRichHeavyJL` (Lemma 4.15, with the planar 2D covering constant `8`).
* `counting_heavy`: finiteness and cardinality upper bound for `approxRichHeavyJL` via coordinate
  truncation, conditioned-to-unconditioned concentration transfer, and the continuous counting
  theorem (Proposition 4.16).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`), Sections 4.5–4.6:
- Section 4.5 dyadic decomposition: `exists_mem_richHeavyJL_of_mem_richHeavy`.
- Lemma 4.14: `approximate_jl`.
- Lemma 4.15 (`control_sbp_heavy`): `condGoodLevyConc_two_mul_le`, `control_sbp_heavy`.
- Proposition 4.16 and Section 4.6: `counting_heavy`.

## Formalization notes

In Lemma 4.15 (`main.tex:1108–1136`, specifically `1130–1131`), doubling the radius of a complex
Lévy concentration function uses a 2D planar covering of a disk of radius `2` by `7` disks of
radius `1` (rather than the 1D factor `2`), giving the sharp constant `8 * n^{1/100} * 2^{-ℓ}` in
`control_sbp_heavy`; all downstream bounds in Propositions 4.13 and 4.8 absorb this constant
cleanly.
-/

public section
noncomputable section

open Finset Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Planar 7-disk covering inequality for Lévy concentration -/

section PlanarCovering

private def hexCenter (k : Fin 7) : ℂ :=
  let s : ℝ := Real.sqrt 3
  match k with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (s : ℂ)
  | ⟨2, _⟩ => (-s : ℂ)
  | ⟨3, _⟩ => ((s / 2 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * Complex.I
  | ⟨4, _⟩ => ((-s / 2 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * Complex.I
  | ⟨5, _⟩ => ((s / 2 : ℝ) : ℂ) + ((-3 / 2 : ℝ) : ℂ) * Complex.I
  | ⟨6, _⟩ => ((-s / 2 : ℝ) : ℂ) + ((-3 / 2 : ℝ) : ℂ) * Complex.I

private lemma hex_cover_quadrant {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 ≤ 4) :
    let s : ℝ := Real.sqrt 3
    a ^ 2 + b ^ 2 ≤ 1 ∨ (a - s) ^ 2 + b ^ 2 ≤ 1 ∨ (a - s / 2) ^ 2 + (b - 3 / 2) ^ 2 ≤ 1 := by
  intro s
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg 3
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  by_cases h1 : a ^ 2 + b ^ 2 ≤ 1
  · exact Or.inl h1
  · push Not at h1
    have hu_quad : (a ^ 2 + b ^ 2 + 2) ^ 2 ≤ 9 * (a ^ 2 + b ^ 2) := by nlinarith
    by_cases hangle : s * b ≤ a
    · right; left
      have hsb_sq : (s * b) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (mul_nonneg hs_nn hb) hangle 2
      have h3b : 3 * b ^ 2 ≤ a ^ 2 := by nlinarith [hs_sq, hsb_sq]
      have hsq : (a ^ 2 + b ^ 2 + 2) ^ 2 ≤ (2 * s * a) ^ 2 := by
        have hrhs : (2 * s * a) ^ 2 = 12 * a ^ 2 := by nlinarith [hs_sq]
        nlinarith
      have hkey : a ^ 2 + b ^ 2 + 2 ≤ 2 * s * a := by nlinarith [mul_nonneg hs_nn ha]
      nlinarith [hs_sq]
    · push Not at hangle
      right; right
      have hab_prod : a ^ 2 ≤ s * a * b := by nlinarith
      have hsq : (a ^ 2 + b ^ 2 + 2) ^ 2 ≤ (s * a + 3 * b) ^ 2 := by
        have hexp : (s * a + 3 * b) ^ 2 = 3 * a ^ 2 + 6 * (s * a * b) + 9 * b ^ 2 := by
          nlinarith [hs_sq]
        nlinarith
      have hkey : a ^ 2 + b ^ 2 + 2 ≤ s * a + 3 * b := by nlinarith [mul_nonneg hs_nn ha]
      nlinarith [hs_sq]

private lemma norm_le_one_of_re_im_sq {w : ℂ} (h : w.re ^ 2 + w.im ^ 2 ≤ 1) : ‖w‖ ≤ 1 := by
  have hsq : ‖w‖ ^ 2 ≤ 1 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg w) zero_le_one two_ne_zero).mp hsq

private lemma exists_hexCenter_dist_le_one (z : ℂ) (hz : ‖z‖ ≤ 2) :
    ∃ k : Fin 7, ‖z - hexCenter k‖ ≤ 1 := by
  have hab : |z.re| ^ 2 + |z.im| ^ 2 ≤ 4 := by
    have h1 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simpa [sq_abs] using (by nlinarith [norm_nonneg z] : z.re ^ 2 + z.im ^ 2 ≤ 4)
  rcases hex_cover_quadrant (abs_nonneg z.re) (abs_nonneg z.im) hab with h0 | h1 | h2
  · exact ⟨0, norm_le_one_of_re_im_sq (by simpa [hexCenter, sq_abs] using h0)⟩
  · by_cases hre : 0 ≤ z.re
    · exact ⟨1, norm_le_one_of_re_im_sq (by simpa [hexCenter, abs_of_nonneg hre, sq_abs] using h1)⟩
    · refine ⟨2, norm_le_one_of_re_im_sq ?_⟩
      rw [abs_of_neg (lt_of_not_ge hre), sq_abs] at h1
      simp only [hexCenter, Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.sub_im,
        Complex.neg_im, Complex.ofReal_im, sub_zero, neg_zero]; linarith
  · by_cases hre : 0 ≤ z.re <;> by_cases him : 0 ≤ z.im
    · exact ⟨3, norm_le_one_of_re_im_sq (by
        rw [abs_of_nonneg hre, abs_of_nonneg him] at h2; simpa [hexCenter] using h2)⟩
    · refine ⟨5, norm_le_one_of_re_im_sq ?_⟩
      rw [abs_of_nonneg hre, abs_of_neg (lt_of_not_ge him)] at h2
      simp only [hexCenter, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add]; linarith
    · refine ⟨4, norm_le_one_of_re_im_sq ?_⟩
      rw [abs_of_neg (lt_of_not_ge hre), abs_of_nonneg him] at h2
      simp only [hexCenter, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add]; linarith
    · refine ⟨6, norm_le_one_of_re_im_sq ?_⟩
      rw [abs_of_neg (lt_of_not_ge hre), abs_of_neg (lt_of_not_ge him)] at h2
      simp only [hexCenter, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add]; linarith

private lemma complexLevyConc_two_mul_le {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℂ)
    (P : Measure Ω) [IsFiniteMeasure P] {r : ℝ} (hr : 0 ≤ r) :
    complexLevyConc X P (2 * r) ≤ 7 * complexLevyConc X P r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [mul_zero]; linarith [complexLevyConc_nonneg X P 0]
  · refine complexLevyConc_le_of_forall fun x ↦ ?_
    have hcov : {ω | ‖X ω - x‖ ≤ 2 * r} ⊆
        ⋃ k : Fin 7, {ω | ‖X ω - (x + (r : ℂ) * hexCenter k)‖ ≤ r} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      have hz : ‖(X ω - x) / (r : ℂ)‖ ≤ 2 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_le_iff₀ hr_pos]
        exact hω
      obtain ⟨k, hk⟩ := exists_hexCenter_dist_le_one ((X ω - x) / (r : ℂ)) hz
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      simp only [Set.mem_ofPred_eq]
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have heq : X ω - (x + (r : ℂ) * hexCenter k) =
          (r : ℂ) * ((X ω - x) / (r : ℂ) - hexCenter k) := by
        field_simp [hr_ne]; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      nlinarith
    have hmeas : P.real {ω | ‖X ω - x‖ ≤ 2 * r} ≤
        ∑ k : Fin 7, P.real {ω | ‖X ω - (x + (r : ℂ) * hexCenter k)‖ ≤ r} :=
      (measureReal_mono hcov).trans (measureReal_iUnion_fintype_le _)
    calc P.real {ω | ‖X ω - x‖ ≤ 2 * r}
        ≤ ∑ _k : Fin 7, complexLevyConc X P r :=
          hmeas.trans (Finset.sum_le_sum fun k _ ↦
            measureReal_norm_sub_le_complexLevyConc X P r (x + (r : ℂ) * hexCenter k))
      _ = 7 * complexLevyConc X P r := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]

/-- Planar 7-disk covering bound for conditioned Lévy concentration: for `0 ≤ r`,
`condGoodLevyConc v μ ε (2 * r) ≤ 7 * condGoodLevyConc v μ ε r`. -/
theorem condGoodLevyConc_two_mul_le {n : ℕ} (v : Fin n → ℂ) (μ : Measure ℂ) (ε : ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    condGoodLevyConc v μ ε (2 * r) ≤ 7 * condGoodLevyConc v μ ε r := by
  rw [condGoodLevyConc_def, condGoodLevyConc_def, vecLevyConc_def, vecLevyConc_def]
  exact complexLevyConc_two_mul_le _ _ hr

end PlanarCovering

/-! ### 2. Pigeonhole and dyadic partition of `richHeavy` -/

section RichPartition

/-- Every vector in `richHeavy n μ ε S β η` belongs to some dyadic stratum
`richHeavyJL n μ ε S β η f j ℓ` with `j ≤ smoothedJ β n` and `ℓ ≤ smoothedL β`. -/
theorem exists_mem_richHeavyJL_of_mem_richHeavy {n : ℕ} {μ : Measure ℂ} {ε S β η f : ℝ}
    (hn : 2 ≤ n) (hβ0 : 0 < β) (hη0 : 0 < η) (hS0 : 0 < S) (hstep : 1 ≤ 2 * S * f⁻¹)
    {v : Fin n → ℂ} (hv : v ∈ richHeavy n μ ε S β η) :
    ∃ j ℓ : ℕ, j ≤ smoothedJ β n ∧ ℓ ≤ smoothedL β ∧
      v ∈ richHeavyJL n μ ε S β η f j ℓ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  let seq : ℕ → ℝ := fun j ↦
    condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ j)
  have hseq_mono : ∀ j : ℕ, seq j ≤ seq (j + 1) := fun j ↦ by
    refine condGoodLevyConc_mono v μ ε ?_
    have hbase : 0 ≤ 2 * η * S * Real.sqrt (n : ℝ) := by positivity
    have hpow : (2 * S * f⁻¹) ^ j ≤ (2 * S * f⁻¹) ^ (j + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (zero_le_one.trans hstep) j]
    exact mul_le_mul_of_nonneg_left hpow hbase
  have hseq0 : β < seq 0 := by simpa [seq] using (mem_richHeavy.mp hv).2
  have hseqJ : seq (smoothedJ β n + 1) ≤ 1 := condGoodLevyConc_le_one _ _ _ _
  have hR_ge1 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := Real.one_le_rpow hn_gt1.le (by norm_num)
  have hpow : 1 < β * ((n : ℝ) ^ ((1 : ℝ) / 100)) ^ (smoothedJ β n + 1) := by
    have hlt : 100 * Real.log β⁻¹ / Real.log (n : ℝ) < (smoothedJ β n : ℝ) + 1 := by
      rw [smoothedJ_def]; exact Nat.lt_floor_add_one _
    have hlog_lt : Real.log β⁻¹ <
        ((smoothedJ β n + 1 : ℕ) : ℝ) * (((1 : ℝ) / 100) * Real.log (n : ℝ)) := by
      have h1 := (div_lt_iff₀ hlogn).mp hlt; push_cast; linarith
    have hlog_rpow : Real.log (((n : ℝ) ^ ((1 : ℝ) / 100)) ^ (smoothedJ β n + 1)) =
        ((smoothedJ β n + 1 : ℕ) : ℝ) * (((1 : ℝ) / 100) * Real.log (n : ℝ)) := by
      rw [Real.log_pow, Real.log_rpow hn_pos]
    have hinv_lt : β⁻¹ < ((n : ℝ) ^ ((1 : ℝ) / 100)) ^ (smoothedJ β n + 1) := by
      rw [← Real.exp_log (inv_pos.mpr hβ0),
        ← Real.exp_log (pow_pos (Real.rpow_pos_of_pos hn_pos _) _)]
      exact Real.exp_lt_exp.mpr (hlog_lt.trans_eq hlog_rpow.symm)
    have hmul := mul_lt_mul_of_pos_left hinv_lt hβ0
    rwa [mul_inv_cancel₀ hβ0.ne'] at hmul
  obtain ⟨j, hj_le, hj_step⟩ :=
    exists_dyadic_step_le_of_increasing hβ0 hR_ge1 hseq_mono hseq0 hseqJ hpow
  have hmono_0 : ∀ k : ℕ, seq 0 ≤ seq k :=
    fun k ↦ Nat.rec le_rfl (fun m ih ↦ ih.trans (hseq_mono m)) k
  obtain ⟨ℓ, hℓ_le, hℓ_lo, hℓ_hi⟩ := exists_dyadic_level_of_mem_Ioc hβ0
    (hseq0.trans_le (hmono_0 j)) (condGoodLevyConc_le_one _ _ _ _)
  refine ⟨j, ℓ, hj_le, ?_, mem_richHeavyJL.mpr ⟨mem_richHeavyJ.mpr ⟨hv, hj_step⟩, hℓ_lo, hℓ_hi⟩⟩
  rwa [smoothedL_def]

end RichPartition

/-! ### 3. Asymptotic growth and decay helpers -/

section Asymptotics

private lemma eventually_rpow_ge {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

private lemma eventually_rpow_le_rpow {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  filter_upwards [eventually_ge_atTop 1, eventually_rpow_ge (sub_pos.mpr hab) C] with n hn hC
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show (n : ℝ) ^ b = (n : ℝ) ^ (b - a) * (n : ℝ) ^ a by
    rw [← Real.rpow_add hn_pos]; congr 1; ring]
  exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hn_pos.le _)

private lemma eventually_mul_log_le_rpow {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  filter_upwards [eventually_ge_atTop 1,
    eventually_rpow_le_rpow (a := δ / 2) (b := δ) (by linarith) (max C 0 / (δ / 2))] with n hn hpow
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (δ / 2) / (δ / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (δ / 2))
    rw [Real.log_rpow hn_pos] at h1; rw [le_div_iff₀ hδ2]; linarith
  calc C * Real.log (n : ℝ)
      ≤ max C 0 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hn_ge1)
    _ ≤ max C 0 * ((n : ℝ) ^ (δ / 2) / (δ / 2)) :=
        mul_le_mul_of_nonneg_left hlog_le (le_max_right _ _)
    _ = (max C 0 / (δ / 2)) * (n : ℝ) ^ (δ / 2) := by ring
    _ ≤ (n : ℝ) ^ δ := hpow

private lemma eventually_rpow_le_exp_rpow {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ Real.exp (c * (n : ℝ) ^ b) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max a 0 / b)
  have hkb : a < (k : ℝ) * b := (le_max_left a 0).trans_lt ((div_lt_iff₀ hb).mp hk)
  have hck_pos : 0 < c ^ k / (Nat.factorial k : ℝ) :=
    div_pos (pow_pos hc k) (Nat.cast_pos.mpr (Nat.factorial_pos k))
  filter_upwards [eventually_ge_atTop 1,
    eventually_rpow_le_rpow hkb (C / (c ^ k / (Nat.factorial k : ℝ)))] with n hn hpow
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp := Real.pow_div_factorial_le_exp (c * (n : ℝ) ^ b) (by positivity) k
  rw [show (c * (n : ℝ) ^ b) ^ k / (Nat.factorial k : ℝ) =
      (c ^ k / (Nat.factorial k : ℝ)) * (n : ℝ) ^ ((k : ℝ) * b) by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ b), ← Real.rpow_mul hn_pos.le,
      mul_comm b (k : ℝ)]; ring] at hexp
  have hmul := mul_le_mul_of_nonneg_left hpow hck_pos.le
  rw [← mul_assoc, mul_div_cancel₀ _ hck_pos.ne'] at hmul
  exact hmul.trans hexp

private lemma eventually_two_rpow_le_exp_rpow {p q c : ℝ} (hpq : p < q) (hc : 0 < c) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (A * (n : ℝ) ^ p) ≤ Real.exp (c * (n : ℝ) ^ q) := by
  filter_upwards [eventually_rpow_le_rpow hpq (Real.log 2 * A / c)] with n h
  rw [Real.rpow_def_of_pos zero_lt_two]; refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonneg_left h hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at hmul; linarith

private lemma eventually_mul_exp_neg_rpow_le_beta_div {p q c : ℝ} (hpq : p < q) (hp : 0 < p)
    (hc : 0 < c) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      C * Real.exp (-c * (n : ℝ) ^ q) ≤ (2 : ℝ) ^ (-(n : ℝ) ^ p) / (2 * (n : ℝ) + 1) := by
  let C' : ℝ := max C 0
  filter_upwards [eventually_ge_atTop 1,
    eventually_rpow_le_exp_rpow (a := 1) (b := q) (c := c / 2) (hp.trans hpq) (half_pos hc)
      (3 * C'),
    eventually_two_rpow_le_exp_rpow (p := p) (q := q) (c := c / 2) hpq (half_pos hc) 1]
    with n hn hpoly hexp2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpart1 : C' * (2 * (n : ℝ) + 1) ≤ Real.exp (c / 2 * (n : ℝ) ^ q) :=
    (by rw [Real.rpow_one]; nlinarith [le_max_right C 0] :
      C' * (2 * (n : ℝ) + 1) ≤ 3 * C' * (n : ℝ) ^ (1 : ℝ)).trans hpoly
  rw [one_mul] at hexp2
  have hprod : C' * (2 * (n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ p) ≤ Real.exp (c * (n : ℝ) ^ q) :=
    (mul_le_mul hpart1 hexp2 (Real.rpow_nonneg zero_le_two _) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1), Real.rpow_neg zero_le_two,
    neg_mul, Real.exp_neg]
  have hstep : C * (Real.exp (c * (n : ℝ) ^ q))⁻¹ * (2 * (n : ℝ) + 1) ≤
      C' * (Real.exp (c * (n : ℝ) ^ q))⁻¹ * (2 * (n : ℝ) + 1) := by
    have := le_max_left C 0; gcongr
  refine hstep.trans ?_
  rw [show C' * (Real.exp (c * (n : ℝ) ^ q))⁻¹ * (2 * (n : ℝ) + 1) =
      (C' * (2 * (n : ℝ) + 1)) / Real.exp (c * (n : ℝ) ^ q) by ring,
    div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div,
    le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)]
  linarith

private lemma exp_pi_lt_fifty : Real.exp Real.pi < 50 := by
  have hpi : Real.pi < (7 : ℝ) / 2 := by linarith [Real.pi_lt_d2]
  have he1 : Real.exp 1 < (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
  have hsq : Real.exp Real.pi ^ 2 < 50 ^ 2 := by
    calc Real.exp Real.pi ^ 2
        = Real.exp (2 * Real.pi) := by rw [sq, ← Real.exp_add]; ring_nf
      _ < Real.exp 7 := Real.exp_lt_exp.mpr (by linarith)
      _ = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
      _ < ((272 : ℝ) / 100) ^ 7 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      _ < 50 ^ 2 := by norm_num
  nlinarith [Real.exp_pos Real.pi]

private lemma beta_le_two_rpow_neg_level {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {ℓ : ℕ}
    (hℓ : ℓ ≤ smoothedL β) :
    β ≤ (2 : ℝ) ^ (-(ℓ : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hℓ_le : (ℓ : ℝ) ≤ Real.log β⁻¹ / Real.log 2 :=
    (Nat.cast_le.mpr hℓ).trans (by
      rw [smoothedL_def]
      exact Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_inv₀ hβ0).mpr hβ1)) hlog2.le))
  have hlog_le : (ℓ : ℝ) * Real.log 2 ≤ Real.log β⁻¹ := (le_div_iff₀ hlog2).mp hℓ_le
  rw [Real.log_inv] at hlog_le; rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
  exact (Real.exp_log hβ0).symm.trans_le (Real.exp_le_exp.mpr (by linarith))

private lemma natCast_le_smoothedScale {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (n : ℝ) ≤ smoothedScale M β := by
  rw [smoothedScale_def]
  have hinv_ge1 : 1 ≤ β ^ (-(1 : ℝ) / 2) := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hβ0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hβ0 _)).mpr
      (Real.rpow_le_one hβ0.le hβ1 (by norm_num))
  nlinarith [norm_nonneg M, Nat.cast_nonneg (α := ℝ) n]

private lemma one_le_two_mul_scale_mul_inv_f {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℂ)
    {Cξ : ℝ} (hCξ : 1 ≤ Cξ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    1 ≤ 2 * smoothedScale M β * (smoothedF hCξ β)⁻¹ := by
  have hS : (1 : ℝ) ≤ smoothedScale M β :=
    (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)).trans (natCast_le_smoothedScale M hβ0 hβ1)
  have hinv : 1 ≤ (smoothedF hCξ β)⁻¹ :=
    (one_le_inv₀ (smoothedF_pos hCξ hβ0)).mpr (smoothedF_lt_one hCξ hβ1).le
  nlinarith

private lemma smoothedBeta_bounds {α : ℝ} {n : ℕ}
    (hα_lo : (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α) (hα_hi : α ≤ 1) :
    0 < smoothedBeta α n ∧ smoothedBeta α n ≤ 1 ∧
      (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) / (2 * (n : ℝ) + 1) ≤ smoothedBeta α n := by
  have hα_pos : 0 < α := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hα_lo
  refine ⟨smoothedBeta_pos hα_pos n, (smoothedBeta_le_self hα_pos.le n).trans hα_hi, ?_⟩
  rw [smoothedBeta_def]; gcongr

end Asymptotics

/-! ### 4. Lemma 4.14 (`approximate_jl`): Gaussian-integer approximation of rich vectors -/

section ApproximateJL

/-- **Lemma 4.14**: for `n ≥ N₀(Cξ)`, every rich vector
`a ∈ richHeavyJL n μ smoothedEps S β η f j ℓ` admits a complex multiplier `D` with
`f ≤ ‖D‖ ≤ n^{1/20}` and a Gaussian-integer vector `v' : Fin n → ℤ × ℤ` within `L²` distance
`n^{1/20}` of `(2 * η * S * √n)⁻¹ * (2 * S * f⁻¹)^{-j} * D • a` (so in particular
`v' ∈ approxRichHeavyJL n μ smoothedEps S β η f j ℓ`). -/
theorem approximate_jl {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ) {Cξ : ℝ}
    (hgood : IsGoodComplexLaw μ Cξ) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ (M : Matrix (Fin n) (Fin n) ℂ) {α η : ℝ} {j ℓ : ℕ},
      (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α → α ≤ 1 → 0 < η →
      ∀ a ∈ richHeavyJL n μ smoothedEps (smoothedScale M (smoothedBeta α n)) (smoothedBeta α n) η
          (smoothedF hgood.one_le (smoothedBeta α n)) j ℓ,
      ∃ D : ℂ, smoothedF hgood.one_le (smoothedBeta α n) ≤ ‖D‖ ∧
        ‖D‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) ∧
        ∃ v' : Fin n → ℤ × ℤ,
          ‖WithLp.toLp 2
            (((2 * η * smoothedScale M (smoothedBeta α n) * Real.sqrt (n : ℝ))⁻¹ *
                (2 * smoothedScale M (smoothedBeta α n) *
                  (smoothedF hgood.one_le (smoothedBeta α n))⁻¹) ^ (-(j : ℤ)) : ℂ) •
              (D • a) - gaussianIntVecToComplex v')‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
  have : IsProbabilityMeasure μ := ((isCenteredUnitVarComplexLaw_def μ).mp hμ).1
  let Cd : ℝ := diophantineConstC hgood.one_le
  let cd : ℝ := diophantineConstSmall hgood.one_le
  have hCd1 : 1 ≤ Cd := one_le_diophantineConstC hgood.one_le
  have hev : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧
      4 ≤ (n : ℝ) ^ (2 * smoothedEps) ∧
      8 * Cd * Real.exp Real.pi * Real.exp (-cd * (n : ℝ) ^ ((1 : ℝ) / 10)) ≤
        (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) / (2 * (n : ℝ) + 1) := by
    have h1 := eventually_rpow_ge (a := 2 * smoothedEps) (by rw [smoothedEps_def]; norm_num) 4
    have h2 := eventually_mul_exp_neg_rpow_le_beta_div (p := (1 : ℝ) / 1000) (q := (1 : ℝ) / 10)
      (by norm_num) (by norm_num) (diophantineConstSmall_pos hgood.one_le)
      (8 * Cd * Real.exp Real.pi)
    filter_upwards [eventually_ge_atTop 2, h1, h2] with n hn2 hn4 herr
    exact ⟨hn2, hn4, herr⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun n hn M α η j ℓ hα_lo hα_hi hη a ha ↦ ?_⟩
  obtain ⟨hn2, hn4, herr⟩ := hN₀ n hn
  set β : ℝ := smoothedBeta α n
  set S : ℝ := smoothedScale M β
  set f : ℝ := smoothedF hgood.one_le β
  obtain ⟨hβ0, hβ1, hβ_lo⟩ := smoothedBeta_bounds hα_lo hα_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hS_pos : 0 < S := hn_pos.trans_le (natCast_le_smoothedScale M hβ0 hβ1)
  have hf_pos : 0 < f := smoothedF_pos hgood.one_le hβ0
  have hstep : 1 ≤ 2 * S * f⁻¹ := one_le_two_mul_scale_mul_inv_f (by omega) M hgood.one_le hβ0 hβ1
  set s : ℝ := (2 * η * S * Real.sqrt (n : ℝ))⁻¹ * (2 * S * f⁻¹) ^ (-(j : ℤ))
  have hs_pos : 0 < s := by
    have h2 : 0 < (2 * S * f⁻¹) ^ (-(j : ℤ)) := zpow_pos (zero_lt_one.trans_le hstep) _
    positivity
  let w : Fin n → ℂ := (s : ℂ) • a
  by_contra hnone
  push Not at hnone
  have hdist : ∀ D : ℂ, f ≤ ‖D‖ → ‖D‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) →
      (n : ℝ) ^ ((1 : ℝ) / 20) ≤ gaussianIntDist (D • w) := by
    intro D hD_lo hD_hi
    have hgt := hnone D hD_lo hD_hi fun i ↦ (round ((D • w) i).re, round ((D • w) i).im)
    have heq_vec : (((2 * η * S * Real.sqrt (n : ℝ))⁻¹ * (2 * S * f⁻¹) ^ (-(j : ℤ)) : ℂ) •
        (D • a)) = D • w := by
      ext i
      simp only [w, s, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_zpow, Complex.ofReal_ofNat]
      ring
    rw [heq_vec] at hgt
    rw [(gaussianIntDist_eq_inf_norm (D • w)).1]
    exact hgt.le
  have hdioph := refined_diophantine_explicit hgood w hf_pos.le
    (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _) hdist 1
  have hsq20 : ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
  rw [one_pow, mul_one, hsq20] at hdioph
  have hterm1 : Cd * Real.exp Real.pi *
      (Real.exp (-cd * (n : ℝ) ^ ((1 : ℝ) / 10)) + Real.exp (-cd * (n : ℝ) ^ ((1 : ℝ) / 10))) ≤
      β / 4 := by linarith [herr.trans hβ_lo]
  have hterm2 : Cd * Real.exp Real.pi * f < β / 4 := by
    have hf_eq : Cd * Real.exp Real.pi * f = (Real.exp Real.pi / 200) * β := by
      dsimp only [f, Cd]; rw [smoothedF_def]
      have hne : diophantineConstC hgood.one_le ≠ 0 :=
        (zero_lt_one.trans_le (one_le_diophantineConstC hgood.one_le)).ne'
      field_simp [hne]
    rw [hf_eq]; nlinarith [exp_pi_lt_fifty]
  have hw_lt : lawLevyConc w μ 1 < β / 2 := by
    change lawLevyConc w μ 1 ≤ Cd * Real.exp Real.pi *
        (Real.exp (-cd * (n : ℝ) ^ ((1 : ℝ) / 10)) +
          Real.exp (-cd * (n : ℝ) ^ ((1 : ℝ) / 10)) + f) at hdioph
    linarith
  have hw_eq : lawLevyConc w μ 1 =
      lawLevyConc a μ (2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ j) := by
    rw [lawLevyConc_smul a μ (Complex.ofReal_ne_zero.mpr hs_pos.ne') 1, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le, one_div]
    congr 1; dsimp only [s]; rw [mul_inv, inv_inv, zpow_neg, inv_inv, zpow_natCast]
  have ha_law : lawLevyConc a μ (2 * η * S * Real.sqrt (n : ℝ)) < β / 2 := by
    have hrad : 2 * η * S * Real.sqrt (n : ℝ) ≤
        2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ j := by
      have h1 : 1 ≤ (2 * S * f⁻¹) ^ j := one_le_pow₀ hstep
      have h2 : 0 ≤ 2 * η * S * Real.sqrt (n : ℝ) := by positivity
      nlinarith
    exact (lawLevyConc_mono a μ hrad).trans_lt (hw_eq ▸ hw_lt)
  have ha_cond := condGoodLevyConc_le_two_mul_lawLevyConc a hμ smoothedEps_pos hn4
    (2 * η * S * Real.sqrt (n : ℝ))
  have ha_rich : β < condGoodLevyConc a μ smoothedEps (2 * η * S * Real.sqrt (n : ℝ)) :=
    (mem_richHeavy.mp (mem_richHeavyJ.mp (mem_richHeavyJL.mp ha).1).1).2
  linarith

end ApproximateJL

/-! ### 5. Lemma 4.15 (`control_sbp_heavy`): Small-ball control for approximants -/

section ControlSBPHeavy

/-- **Lemma 4.15** (`control_sbp_heavy`, with the 2D planar covering constant `8`):
for `n ≥ N₀(u₀)` and every Gaussian-integer approximant
`v' ∈ approxRichHeavyJL n μ smoothedEps S β η f j ℓ` with `j ≤ J`, `ℓ ≤ smoothedL β`, and
`4 * S * η * √n * (2 * S * f⁻¹)^{J + 1} ≤ v₀`, we have
`condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps (3 * S) ≤
  min (1 - u₀ / 2) (8 * n^{1/100} * 2^{-ℓ})`. -/
theorem control_sbp_heavy {μ : Measure ℂ} (hμ : IsCenteredUnitVarComplexLaw μ)
    {u₀ v₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1)
    (hanti : ∀ (n : ℕ) (v : Fin n → ℂ), ‖WithLp.toLp 2 v‖ = 1 → lawLevyConc v μ v₀ ≤ 1 - u₀) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ (M : Matrix (Fin n) (Fin n) ℂ) {α η f : ℝ} {J j ℓ : ℕ},
      (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α → α ≤ 1 → 0 < η → 0 < f →
      1 ≤ 2 * smoothedScale M (smoothedBeta α n) * f⁻¹ →
      j ≤ J → ℓ ≤ smoothedL (smoothedBeta α n) →
      4 * smoothedScale M (smoothedBeta α n) * η * Real.sqrt (n : ℝ) *
          (2 * smoothedScale M (smoothedBeta α n) * f⁻¹) ^ (J + 1) ≤ v₀ →
      ∀ v' ∈ approxRichHeavyJL n μ smoothedEps (smoothedScale M (smoothedBeta α n))
          (smoothedBeta α n) η f j ℓ,
      condGoodLevyConc (gaussianIntVecToComplex v') μ smoothedEps
          (3 * smoothedScale M (smoothedBeta α n)) ≤
        min (1 - u₀ / 2) (8 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ))) := by
  have : IsProbabilityMeasure μ := ((isCenteredUnitVarComplexLaw_def μ).mp hμ).1
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 2 * (n : ℝ) ^ (-2 * smoothedEps) ≤ u₀ / 4 ∧
      4 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 3) / 256) ≤ u₀ / 4 ∧
      4 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 3) / 256) ≤
        (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) / (2 * (n : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 1,
      eventually_rpow_ge (a := 2 * smoothedEps) (by rw [smoothedEps_def]; norm_num) (8 / u₀),
      eventually_rpow_le_exp_rpow (a := 0) (b := (1 : ℝ) / 3) (c := (1 : ℝ) / 256)
        (by norm_num) (by norm_num) (16 / u₀),
      eventually_mul_exp_neg_rpow_le_beta_div (p := (1 : ℝ) / 1000) (q := (1 : ℝ) / 3)
        (c := (1 : ℝ) / 256) (by norm_num) (by norm_num) (by norm_num) 4]
      with n hn hge hexp hbeta
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨hn, ?_, ?_, ?_⟩
    · rw [show -2 * smoothedEps = -(2 * smoothedEps) by ring, Real.rpow_neg hn_pos.le]
      have hinv : ((n : ℝ) ^ (2 * smoothedEps))⁻¹ ≤ (8 / u₀)⁻¹ := inv_anti₀ (by positivity) hge
      rw [inv_div] at hinv; linarith
    · rw [Real.rpow_zero, mul_one] at hexp
      rw [show -(n : ℝ) ^ ((1 : ℝ) / 3) / 256 = -((1 : ℝ) / 256 * (n : ℝ) ^ ((1 : ℝ) / 3)) by ring,
        Real.exp_neg]
      have hinv : (Real.exp ((1 : ℝ) / 256 * (n : ℝ) ^ ((1 : ℝ) / 3)))⁻¹ ≤ (16 / u₀)⁻¹ :=
        inv_anti₀ (by positivity) hexp
      rw [inv_div] at hinv; linarith
    · rwa [show -(1 / 256 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) = -(n : ℝ) ^ ((1 : ℝ) / 3) / 256 by ring]
        at hbeta
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun n hn M α η f J j ℓ hα_lo hα_hi hη hf hstep hjJ hℓL hv₀ v' hv' ↦ ?_⟩
  obtain ⟨hn1, hgood_err, hexp_u0, hexp_beta⟩ := hN₀ n hn
  set β : ℝ := smoothedBeta α n
  set S : ℝ := smoothedScale M β
  obtain ⟨hβ0, hβ1, hβ_lo⟩ := smoothedBeta_bounds hα_lo hα_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hS_ge_n : (n : ℝ) ≤ S := natCast_le_smoothedScale M hβ0 hβ1
  have hS_pos : 0 < S := hn_pos.trans_le hS_ge_n
  obtain ⟨a, ha_jl, D, hD_lo, _hD_hi, happrox⟩ := (mem_approxRichHeavyJL).mp hv'
  set s : ℝ := (2 * η * S * Real.sqrt (n : ℝ))⁻¹ * (2 * S * f⁻¹) ^ (-(j : ℤ))
  have hs_pos : 0 < s := by
    have h2 : 0 < (2 * S * f⁻¹) ^ (-(j : ℤ)) := zpow_pos (zero_lt_one.trans_le hstep) _
    positivity
  let v : Fin n → ℂ := (s : ℂ) • (D • a)
  let w : Fin n → ℂ := gaussianIntVecToComplex v'
  have hwv_inf : ‖w - v‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    intro i
    have h1 : ‖(w - v) i‖ = ‖(v - w) i‖ := by simp only [Pi.sub_apply]; exact norm_sub_rev _ _
    have h2 : ‖(v - w) i‖ ≤ ‖WithLp.toLp 2 (v - w)‖ :=
      PiLp.norm_apply_le (WithLp.toLp 2 (v - w)) i
    have h3 : ‖WithLp.toLp 2 (v - w)‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
      simpa only [v, w, s, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_zpow,
        Complex.ofReal_ofNat] using happrox
    linarith
  have hshift := condGoodLevyConc_le_add_of_norm_sub_le μ smoothedEps hwv_inf (3 * S) hS_pos.le
  rw [show 3 * S + S = 4 * S by ring] at hshift
  have hexp_le :
      4 * Real.exp (-S ^ 2 / (256 * (n : ℝ) ^ (1 + 2 * smoothedEps) *
          ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2)) ≤
        4 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 3) / 256) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hden_eq : (n : ℝ) ^ (1 + 2 * smoothedEps) * ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 =
        (n : ℝ) ^ ((23 : ℝ) / 20) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 20)), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_add hn_pos, smoothedEps_def]; congr 1; norm_num
    rw [mul_assoc 256, hden_eq, neg_div, neg_div, neg_le_neg_iff]
    have hnum : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((23 : ℝ) / 20) ≤ S ^ 2 := by
      rw [← Real.rpow_add hn_pos]
      have h1 : (n : ℝ) ^ ((1 : ℝ) / 3 + (23 : ℝ) / 20) ≤ (n : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      rw [Real.rpow_two] at h1
      exact h1.trans (pow_le_pow_left₀ hn_pos.le hS_ge_n 2)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  let Rj : ℝ := 2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ j
  let Rj1 : ℝ := 2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ (j + 1)
  have hRj1_nn : 0 ≤ Rj1 := by dsimp only [Rj1]; positivity
  have hv_le : condGoodLevyConc v μ smoothedEps (4 * S) ≤
      condGoodLevyConc a μ smoothedEps (2 * Rj1) := by
    have hD_pos : 0 < ‖D‖ := hf.trans_le hD_lo
    have hc_ne : (s : ℂ) * D ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') (norm_pos_iff.mp hD_pos)
    rw [show v = ((s : ℂ) * D) • a by dsimp only [v]; rw [mul_smul],
      condGoodLevyConc_smul a μ hc_ne smoothedEps (4 * S)]
    refine condGoodLevyConc_mono a μ smoothedEps ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hs_inv : s⁻¹ = Rj := by
      dsimp only [s, Rj]; rw [mul_inv, inv_inv, zpow_neg, inv_inv, zpow_natCast]
    have hdiv_eq : 4 * S / (s * ‖D‖) = Rj * (4 * S * ‖D‖⁻¹) := by
      rw [← hs_inv]; field_simp [hs_pos.ne', hD_pos.ne']
    rw [hdiv_eq]
    have hD_inv : ‖D‖⁻¹ ≤ f⁻¹ := inv_anti₀ hf hD_lo
    have hRj_nn : 0 ≤ Rj := by dsimp only [Rj]; positivity
    calc Rj * (4 * S * ‖D‖⁻¹) ≤ Rj * (4 * S * f⁻¹) := by gcongr
      _ = 2 * Rj1 := by dsimp only [Rj, Rj1]; rw [pow_succ]; ring
  have hw_le : condGoodLevyConc w μ smoothedEps (3 * S) ≤
      condGoodLevyConc a μ smoothedEps (2 * Rj1) +
        4 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 3) / 256) := by linarith
  refine le_min ?_ ?_
  · have hRj1_le_v0 : 2 * Rj1 ≤ v₀ := by
      have hpow_le : (2 * S * f⁻¹) ^ (j + 1) ≤ (2 * S * f⁻¹) ^ (J + 1) :=
        pow_le_pow_right₀ hstep (Nat.add_le_add_right hjJ 1)
      have h1 : 2 * Rj1 ≤ 4 * S * η * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ (J + 1) := by
        have heq : 2 * Rj1 = 4 * S * η * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ (j + 1) := by
          dsimp only [Rj1]; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      exact h1.trans hv₀
    have ha_unit : ‖WithLp.toLp 2 a‖ = 1 :=
      (mem_richHeavy.mp (mem_richHeavyJ.mp (mem_richHeavyJL.mp ha_jl).1).1).1
    have hprod_le := measureReal_goodVecSet_mul_condGoodLevyConc_le_lawLevyConc a μ smoothedEps v₀
    have hG_ge : 1 - u₀ / 4 ≤ (Measure.pi fun _ : Fin n ↦ μ).real (goodVecSet n smoothedEps) := by
      linarith [measureReal_goodVecSet_ge hμ n smoothedEps_pos]
    have hcond_le : condGoodLevyConc a μ smoothedEps v₀ ≤ 1 - 3 * u₀ / 4 := by
      have h1 : (1 - u₀ / 4) * condGoodLevyConc a μ smoothedEps v₀ ≤ 1 - u₀ :=
        (mul_le_mul_of_nonneg_right hG_ge (condGoodLevyConc_nonneg _ _ _ _)).trans
          (hprod_le.trans (hanti n a ha_unit))
      nlinarith [sq_nonneg u₀]
    linarith [condGoodLevyConc_mono a μ smoothedEps hRj1_le_v0]
  · have hcov := condGoodLevyConc_two_mul_le a μ smoothedEps hRj1_nn
    have hstep_j := (mem_richHeavyJ.mp (mem_richHeavyJL.mp ha_jl).1).2
    have hlevel_l := (mem_richHeavyJL.mp ha_jl).2.2
    have hterm1 : condGoodLevyConc a μ smoothedEps (2 * Rj1) ≤
        7 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ)) := by
      have hn100_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_nonneg hn_pos.le _
      calc condGoodLevyConc a μ smoothedEps (2 * Rj1)
          ≤ 7 * ((n : ℝ) ^ ((1 : ℝ) / 100) * condGoodLevyConc a μ smoothedEps Rj) := by linarith
        _ ≤ 7 * ((n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ))) := by gcongr
        _ = 7 * (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ)) := by ring
    have hterm2 : 4 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 3) / 256) ≤
        (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ)) := by
      have h2l : β ≤ (2 : ℝ) ^ (-(ℓ : ℝ)) := beta_le_two_rpow_neg_level hβ0 hβ1 hℓL
      have hn100 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := Real.one_le_rpow hn_ge1 (by norm_num)
      calc 4 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 3) / 256)
          ≤ (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) / (2 * (n : ℝ) + 1) := hexp_beta
        _ ≤ β := hβ_lo
        _ ≤ (2 : ℝ) ^ (-(ℓ : ℝ)) := h2l
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 100) * (2 : ℝ) ^ (-(ℓ : ℝ)) := by
            nlinarith [Real.rpow_pos_of_pos zero_lt_two (-(ℓ : ℝ))]
    linarith

end ControlSBPHeavy

/-! ### 6. Proposition 4.16 (`counting_heavy`): Cardinality bound on `approxRichHeavyJL` -/

section CountingHeavy

private lemma card_finset_compl_le {n : ℕ} (hn : 1 ≤ n) (m₀ : ℕ) :
    #(Finset.univ.filter fun T : Finset (Fin n) ↦ Tᶜ.card ≤ m₀) ≤ (m₀ + 1) * n ^ m₀ := by
  classical
  have hbij : #(Finset.univ.filter fun T : Finset (Fin n) ↦ Tᶜ.card ≤ m₀) =
      #(Finset.univ.filter fun U : Finset (Fin n) ↦ U.card ≤ m₀) :=
    Finset.card_bij (fun T _ ↦ Tᶜ) (fun T hT ↦ by simpa using hT)
      (fun _ _ _ _ h ↦ compl_injective h) fun U hU ↦ ⟨Uᶜ, by simpa using hU, compl_compl U⟩
  rw [hbij]
  have hsub : (Finset.univ.filter fun U : Finset (Fin n) ↦ U.card ≤ m₀) ⊆
      (Finset.range (m₀ + 1)).biUnion fun m ↦ (Finset.univ : Finset (Fin n)).powersetCard m := by
    intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    exact Finset.mem_biUnion.mpr ⟨U.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hU),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, rfl⟩⟩
  calc #(Finset.univ.filter fun U : Finset (Fin n) ↦ U.card ≤ m₀)
      ≤ ∑ m ∈ Finset.range (m₀ + 1), #((Finset.univ : Finset (Fin n)).powersetCard m) :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ m ∈ Finset.range (m₀ + 1), n.choose m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ _m ∈ Finset.range (m₀ + 1), n ^ m₀ := Finset.sum_le_sum fun m hm ↦ by
        have hle : n.choose m ≤ n ^ m := calc n.choose m
          _ ≤ m.factorial * n.choose m := Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
          _ = n.descFactorial m := (Nat.descFactorial_eq_factorial_mul_choose n m).symm
          _ ≤ n ^ m := Nat.descFactorial_le_pow n m
        exact hle.trans (Nat.pow_le_pow_right hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
    _ = (m₀ + 1) * n ^ m₀ := by simp

private lemma counting_thresholds_comb :
    ∀ᶠ n : ℕ in atTop,
      let s_c : ℕ := Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10))
      let m_p : ℕ := Nat.floor ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 25)))
      let m₀ : ℕ := Nat.floor ((n : ℝ) ^ ((95 : ℝ) / 100))
      let M_box : ℕ := Nat.floor ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)))
      ((m₀ + 1 : ℕ) : ℝ) * (n : ℝ) ^ m₀ * ((2 * M_box + 1 : ℕ) : ℝ) ^ (2 * m₀) ≤
        (2 : ℝ) ^ (6 * (n : ℝ) ^ ((96 : ℝ) / 100)) ∧
      (2 : ℝ) ^ (6 * (n : ℝ) ^ ((96 : ℝ) / 100)) ≤ (2 : ℝ) ^ n ∧
      (2 : ℝ) ^ (6 * (n : ℝ) ^ ((96 : ℝ) / 100)) *
          (5 * (n : ℝ) * (2 * (m_p : ℝ)) ^ 2 / (s_c : ℝ)) ^ s_c ≤
        (2 : ℝ) ^ (2 * (n : ℝ) ^ ((99 : ℝ) / 100)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [eventually_ge_atTop 2,
    eventually_rpow_ge (a := (9 : ℝ) / 10) (by norm_num) 6,
    eventually_mul_log_le_rpow (δ := (1 : ℝ) / 100) (by norm_num) (2 / Real.log 2),
    eventually_rpow_le_rpow (a := (96 : ℝ) / 100) (b := 1) (by norm_num) 6,
    eventually_rpow_le_rpow (a := (96 : ℝ) / 100) (b := (99 : ℝ) / 100) (by norm_num) 12,
    eventually_rpow_le_rpow (a := (94 : ℝ) / 100) (b := (99 : ℝ) / 100) (by norm_num) 4,
    eventually_rpow_le_rpow (a := (95 : ℝ) / 100) (b := (96 : ℝ) / 100) (by norm_num) 4,
    eventually_mul_log_le_rpow (δ := (9 : ℝ) / 100) (by norm_num) (2 / Real.log 2),
    eventually_rpow_ge (a := (1 : ℝ) / 100) (by norm_num) 2,
    eventually_rpow_ge (a := (9 : ℝ) / 100) (by norm_num) (2 * Real.log 20 / Real.log 2)]
    with n hn2 h9 hlog01 h96_1 h96_99 h94_99 h95_96 hlog09 h01_2 h20_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let s_c : ℕ := Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10))
  let m_p : ℕ := Nat.floor ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 25)))
  let m₀ : ℕ := Nat.floor ((n : ℝ) ^ ((95 : ℝ) / 100))
  let M_box : ℕ := Nat.floor ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)))
  have hs3 : (3 : ℝ) ≤ (s_c : ℝ) := by linarith [Nat.lt_floor_add_one ((n : ℝ) ^ ((9 : ℝ) / 10))]
  have hm₀_le : (m₀ : ℝ) ≤ (n : ℝ) ^ ((95 : ℝ) / 100) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hM_le : (M_box : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) :=
    Nat.floor_le (Real.rpow_nonneg zero_le_two _)
  have h2M1 : ((2 * M_box + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 + (n : ℝ) ^ ((1 : ℝ) / 100)) := by
    have hge1 := Real.one_le_rpow one_le_two (Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 100))
    rw [Real.rpow_add zero_lt_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; push_cast; linarith
  have hm0_plus1 : ((m₀ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((96 : ℝ) / 100)) := by
    have h95 : (1 : ℝ) ≤ (n : ℝ) ^ ((95 : ℝ) / 100) := Real.one_le_rpow hn_ge1 (by norm_num)
    have hlin := Real.add_one_le_exp (Real.log 2 * (n : ℝ) ^ ((96 : ℝ) / 100))
    have hprod : (1 : ℝ) / 2 * (n : ℝ) ^ ((96 : ℝ) / 100) ≤
        Real.log 2 * (n : ℝ) ^ ((96 : ℝ) / 100) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.log_two_gt_d9]) (Real.rpow_nonneg hn_pos.le _)
    rw [Real.rpow_def_of_pos zero_lt_two]; push_cast; linarith
  have hn_pow_m0 : (n : ℝ) ^ m₀ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((96 : ℝ) / 100)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos zero_lt_two]
    refine Real.exp_le_exp.mpr ?_
    have hlog_n : Real.log (n : ℝ) ≤ (Real.log 2 / 2) * (n : ℝ) ^ ((1 : ℝ) / 100) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hlog2] at hlog01; linarith
    have hmul := mul_le_mul hm₀_le hlog_n (Real.log_nonneg hn_ge1) (Real.rpow_nonneg hn_pos.le _)
    have hadd : (n : ℝ) ^ ((95 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 100) =
        (n : ℝ) ^ ((96 : ℝ) / 100) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hrew : (n : ℝ) ^ ((95 : ℝ) / 100) * ((Real.log 2 / 2) * (n : ℝ) ^ ((1 : ℝ) / 100)) =
        (Real.log 2 / 2) * (n : ℝ) ^ ((96 : ℝ) / 100) := by rw [← hadd]; ring
    have hnn : 0 ≤ Real.log 2 * (n : ℝ) ^ ((96 : ℝ) / 100) := by positivity
    linarith
  have hbox_pow : ((2 * M_box + 1 : ℕ) : ℝ) ^ (2 * m₀) ≤
      (2 : ℝ) ^ (4 * (n : ℝ) ^ ((96 : ℝ) / 100)) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h2M1 _).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hadd : (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((95 : ℝ) / 100) =
        (n : ℝ) ^ ((96 : ℝ) / 100) := by rw [← Real.rpow_add hn_pos]; norm_num
    push_cast
    have hmul := mul_le_mul (by linarith : 2 + (n : ℝ) ^ ((1 : ℝ) / 100) ≤
        2 * (n : ℝ) ^ ((1 : ℝ) / 100)) (by linarith : 2 * (m₀ : ℝ) ≤
        2 * (n : ℝ) ^ ((95 : ℝ) / 100)) (by positivity) (by positivity)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · calc ((m₀ + 1 : ℕ) : ℝ) * (n : ℝ) ^ m₀ * ((2 * M_box + 1 : ℕ) : ℝ) ^ (2 * m₀)
        ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((96 : ℝ) / 100)) * (2 : ℝ) ^ ((n : ℝ) ^ ((96 : ℝ) / 100)) *
            (2 : ℝ) ^ (4 * (n : ℝ) ^ ((96 : ℝ) / 100)) := by gcongr
      _ = (2 : ℝ) ^ (6 * (n : ℝ) ^ ((96 : ℝ) / 100)) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by rwa [Real.rpow_one] at h96_1)
  · have hs_le : (s_c : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / 10) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hmp_le : (m_p : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 25)) :=
      Nat.floor_le (Real.rpow_nonneg zero_le_two _)
    have hbase_le : 5 * (n : ℝ) * (2 * (m_p : ℝ)) ^ 2 / (s_c : ℝ) ≤
        20 * (n : ℝ) * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((1 : ℝ) / 25)) := by
      have hdiv : 5 * (n : ℝ) * (2 * (m_p : ℝ)) ^ 2 / (s_c : ℝ) ≤
          5 * (n : ℝ) * (2 * (m_p : ℝ)) ^ 2 := div_le_self (by positivity) (by linarith)
      have hsq : (2 * (m_p : ℝ)) ^ 2 ≤ 4 * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((1 : ℝ) / 25)) := by
        have h1 := pow_le_pow_left₀ (by positivity) (by linarith : 2 * (m_p : ℝ) ≤
          2 * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 25))) 2
        calc (2 * (m_p : ℝ)) ^ 2 ≤ 4 * ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 25))) ^ 2 := by nlinarith
          _ = 4 * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((1 : ℝ) / 25)) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two, Nat.cast_ofNat,
                mul_comm ((n : ℝ) ^ ((1 : ℝ) / 25))]
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 5 * (n : ℝ))
      linarith
    have h20n : 20 * (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((9 : ℝ) / 100)) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      have hlog_n : Real.log (n : ℝ) ≤ (Real.log 2 / 2) * (n : ℝ) ^ ((9 : ℝ) / 100) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hlog2] at hlog09; linarith
      have hlog_20 : Real.log 20 ≤ (Real.log 2 / 2) * (n : ℝ) ^ ((9 : ℝ) / 100) := by
        rw [div_le_iff₀ hlog2] at h20_le; linarith
      calc 20 * (n : ℝ) = Real.exp (Real.log (20 * (n : ℝ))) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log 2 * (n : ℝ) ^ ((9 : ℝ) / 100)) := by
            rw [Real.log_mul (by norm_num) hn_pos.ne']; exact Real.exp_le_exp.mpr (by linarith)
    have hbase_2 : 5 * (n : ℝ) * (2 * (m_p : ℝ)) ^ 2 / (s_c : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ ((9 : ℝ) / 100) + 2 * (n : ℝ) ^ ((1 : ℝ) / 25)) := by
      rw [Real.rpow_add zero_lt_two]
      exact hbase_le.trans (mul_le_mul_of_nonneg_right h20n (Real.rpow_nonneg zero_le_two _))
    have hpow_sc : (5 * (n : ℝ) * (2 * (m_p : ℝ)) ^ 2 / (s_c : ℝ)) ^ s_c ≤
        (2 : ℝ) ^ ((n : ℝ) ^ ((99 : ℝ) / 100) + 2 * (n : ℝ) ^ ((94 : ℝ) / 100)) := by
      refine (pow_le_pow_left₀ (by positivity) hbase_2 s_c).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hmul := mul_le_mul_of_nonneg_left hs_le
        (by positivity : 0 ≤ (n : ℝ) ^ ((9 : ℝ) / 100) + 2 * (n : ℝ) ^ ((1 : ℝ) / 25))
      have heq1 : (n : ℝ) ^ ((9 : ℝ) / 100) * (n : ℝ) ^ ((9 : ℝ) / 10) =
          (n : ℝ) ^ ((99 : ℝ) / 100) := by rw [← Real.rpow_add hn_pos]; norm_num
      have heq2 : (n : ℝ) ^ ((1 : ℝ) / 25) * (n : ℝ) ^ ((9 : ℝ) / 10) =
          (n : ℝ) ^ ((94 : ℝ) / 100) := by rw [← Real.rpow_add hn_pos]; norm_num
      linarith
    calc (2 : ℝ) ^ (6 * (n : ℝ) ^ ((96 : ℝ) / 100)) *
          (5 * (n : ℝ) * (2 * (m_p : ℝ)) ^ 2 / (s_c : ℝ)) ^ s_c
        ≤ (2 : ℝ) ^ (6 * (n : ℝ) ^ ((96 : ℝ) / 100)) *
            (2 : ℝ) ^ ((n : ℝ) ^ ((99 : ℝ) / 100) + 2 * (n : ℝ) ^ ((94 : ℝ) / 100)) := by gcongr
      _ = (2 : ℝ) ^ (6 * (n : ℝ) ^ ((96 : ℝ) / 100) +
            (n : ℝ) ^ ((99 : ℝ) / 100) + 2 * (n : ℝ) ^ ((94 : ℝ) / 100)) := by
          rw [← Real.rpow_add zero_lt_two]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (2 * (n : ℝ) ^ ((99 : ℝ) / 100)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

private lemma counting_thresholds_kc_sc (Cξ : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let s_c : ℕ := Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10))
      let k_c : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
      1000 * Cξ ≤ (k_c : ℝ) ∧ 1 ≤ k_c ∧
      (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (k_c : ℝ) ∧
      (1 / 2 : ℝ) * (n : ℝ) ^ ((9 : ℝ) / 10) ≤ (s_c : ℝ) ∧ (3 : ℝ) ≤ (s_c : ℝ) ∧
      (k_c : ℝ) ≤ Real.sqrt (s_c : ℝ) ∧ Real.sqrt (s_c : ℝ) ≤ (s_c : ℝ) ∧
      (s_c : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_rpow_ge (a := (1 : ℝ) / 10) (by norm_num) (max (1000 * Cξ + 1) 2),
    eventually_rpow_ge (a := (9 : ℝ) / 10) (by norm_num) 6,
    eventually_rpow_le_rpow (a := (1 : ℝ) / 5) (b := (9 : ℝ) / 10) (by norm_num) 2,
    eventually_mul_log_le_rpow (δ := (1 : ℝ) / 10) (by norm_num) 1]
    with n hn2 h1 h9 h29 hlog
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hfl1 := Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / 10))
  have hfl1_le := Nat.floor_le (Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 10))
  have hfl9 := Nat.lt_floor_add_one ((n : ℝ) ^ ((9 : ℝ) / 10))
  have hfl9_le := Nat.floor_le (Real.rpow_nonneg hn_pos.le ((9 : ℝ) / 10))
  have h1a : 1000 * Cξ + 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := (le_max_left _ _).trans h1
  have h1b : 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := (le_max_right _ _).trans h1
  have hs3 : (3 : ℝ) ≤ (Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10)) : ℝ) := by linarith
  refine ⟨by linarith, Nat.le_floor (by linarith), by linarith, by linarith, hs3, ?_, ?_, ?_⟩
  · refine Real.le_sqrt_of_sq_le ?_
    calc (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) ^ 2
        ≤ ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl1_le 2
      _ = (n : ℝ) ^ ((1 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
      _ ≤ (Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10)) : ℝ) := by linarith
  · have hsq : (Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10)) : ℝ) ≤
        (Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10)) : ℝ) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
  · rw [le_div_iff₀ hlog_pos]; rw [one_mul] at hlog
    calc (Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10)) : ℝ) * Real.log (n : ℝ)
        ≤ (n : ℝ) ^ ((9 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) :=
          mul_le_mul hfl9_le hlog hlog_pos.le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num

private lemma counting_thresholds_rho {Cξ : ℝ} {μ : Measure ℂ}
    (hgood : IsGoodComplexLaw μ Cξ) :
    ∀ᶠ n : ℕ in atTop,
      let s_c : ℕ := Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10))
      let k_c : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
      let C₁ : ℝ := countingContinuousConst hgood.one_le
      C₁ * Real.exp (-(s_c : ℝ) / (k_c : ℝ)) ≤
        ((2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) / (2 * (n : ℝ) + 1)) /
          (512 * (n : ℝ) ^ ((3 : ℝ) / 10)) ∧
      C₁ * (s_c : ℝ) ^ (-(k_c : ℝ) / 4) ≤
        ((2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) / (2 * (n : ℝ) + 1)) /
          (512 * (n : ℝ) ^ ((3 : ℝ) / 10)) := by
  let C₁ : ℝ := countingContinuousConst hgood.one_le
  have hC₁_ge1 : 1 ≤ C₁ := countingContinuousConst_one_le hgood.one_le
  filter_upwards [eventually_ge_atTop 2, counting_thresholds_kc_sc Cξ,
    eventually_rpow_le_exp_rpow (a := (3 : ℝ) / 10) (b := (1 : ℝ) / 10) (c := (1 : ℝ) / 16)
      (by norm_num) (by norm_num) (C₁ * 512),
    eventually_mul_exp_neg_rpow_le_beta_div (p := (1 : ℝ) / 1000) (q := (1 : ℝ) / 10)
      (c := (1 : ℝ) / 16) (by norm_num) (by norm_num) (by norm_num) 1]
    with n hn2 hks hpoly hexp1
  dsimp only at hks ⊢
  rcases hks with ⟨_, hk1, hk_lo, hs_lo, hs3, _, _, _⟩
  let s_c : ℕ := Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10))
  let k_c : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hk_pos : (0 : ℝ) < (k_c : ℝ) := by exact_mod_cast hk1
  have hk_le : (k_c : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have h512 : 0 < 512 * (n : ℝ) ^ ((3 : ℝ) / 10) := by positivity
  have hd : C₁ * 512 * (n : ℝ) ^ ((3 : ℝ) / 10) *
      Real.exp (-((1 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 10)) ≤
      (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) / (2 * (n : ℝ) + 1) := by
    have h1 : C₁ * 512 * (n : ℝ) ^ ((3 : ℝ) / 10) *
        Real.exp (-((1 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 10)) ≤
        Real.exp (-((1 : ℝ) / 16) * (n : ℝ) ^ ((1 : ℝ) / 10)) :=
      (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    rw [one_mul] at hexp1; exact h1.trans hexp1
  constructor
  · rw [le_div_iff₀ h512]
    have hdiv : (1 / 2 : ℝ) * (n : ℝ) ^ ((8 : ℝ) / 10) ≤ (s_c : ℝ) / (k_c : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      calc (1 / 2 : ℝ) * (n : ℝ) ^ ((8 : ℝ) / 10) * (k_c : ℝ)
          ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ((8 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) := by gcongr
        _ = (1 / 2 : ℝ) * (n : ℝ) ^ ((9 : ℝ) / 10) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
        _ ≤ (s_c : ℝ) := hs_lo
    have h81 := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 : ℝ) / 10 ≤ 8 / 10)
    have hexp : Real.exp (-(s_c : ℝ) / (k_c : ℝ)) ≤
        Real.exp (-((1 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 10)) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    have hmul := mul_le_mul_of_nonneg_left hexp
      (by positivity : 0 ≤ C₁ * (512 * (n : ℝ) ^ ((3 : ℝ) / 10)))
    linarith
  · rw [le_div_iff₀ h512, Real.rpow_def_of_pos (by linarith)]
    have hlog_s : 1 ≤ Real.log (s_c : ℝ) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
        ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans hs3))
    have hexp : Real.exp (Real.log (s_c : ℝ) * (-(k_c : ℝ) / 4)) ≤
        Real.exp (-((1 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 10)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_left hexp
      (by positivity : 0 ≤ C₁ * (512 * (n : ℝ) ^ ((3 : ℝ) / 10)))
    linarith

private lemma counting_thresholds_p {Cξ : ℝ} {μ : Measure ℂ}
    (hgood : IsGoodComplexLaw μ Cξ) :
    ∀ᶠ n : ℕ in atTop,
      let s_c : ℕ := Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10))
      let m_p : ℕ := Nat.floor ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 25)))
      let C₁ : ℝ := countingContinuousConst hgood.one_le
      2 ≤ n ∧ 4 ≤ (n : ℝ) ^ (2 * smoothedEps) ∧
      4 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20) / 256) ≤
        ((2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) / (2 * (n : ℝ) + 1)) / 4 ∧
      (n : ℝ) ^ ((1 : ℝ) / 20) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) ∧
      2 ≤ m_p ∧ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) < (m_p : ℝ) / 2 ∧
      C₁ * (512 * (n : ℝ) ^ ((3 : ℝ) / 10) *
          (2 * (n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000))) ≤ (m_p : ℝ) ∧
      2 * (m_p : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / (s_c : ℝ)) := by
  let C₁ : ℝ := countingContinuousConst hgood.one_le
  have hC₁_ge1 : 1 ≤ C₁ := countingContinuousConst_one_le hgood.one_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [eventually_ge_atTop 2,
    eventually_rpow_ge (a := 2 * smoothedEps) (by rw [smoothedEps_def]; norm_num) 4,
    eventually_mul_exp_neg_rpow_le_beta_div (p := (1 : ℝ) / 1000) (q := (1 : ℝ) / 20)
      (c := (1 : ℝ) / 256) (by norm_num) (by norm_num) (by norm_num) 16,
    eventually_rpow_le_exp_rpow (a := (1 : ℝ) / 20) (b := (1 : ℝ) / 100) (c := Real.log 2)
      (by norm_num) hlog2 2,
    eventually_rpow_ge (a := (1 : ℝ) / 25) (by norm_num) 6,
    eventually_rpow_le_rpow (a := (1 : ℝ) / 100) (b := (1 : ℝ) / 25) (by norm_num) 2,
    counting_thresholds_kc_sc Cξ,
    eventually_rpow_le_exp_rpow (a := (13 : ℝ) / 10) (b := (1 : ℝ) / 25) (c := Real.log 2 / 2)
      (by norm_num) (by positivity) (3072 * C₁),
    eventually_two_rpow_le_exp_rpow (p := (1 : ℝ) / 1000) (q := (1 : ℝ) / 25) (c := Real.log 2 / 2)
      (by norm_num) (by positivity) 1,
    eventually_rpow_le_rpow (a := (1 : ℝ) / 25) (b := (1 : ℝ) / 10) (by norm_num) 2,
    eventually_rpow_ge (a := (1 : ℝ) / 10) (by norm_num) 2]
    with n hn2 hn4 herr_raw hn20_raw h6 h2_25 hks hpoly hexp2 h41 h10_2
  dsimp only at hks ⊢
  rcases hks with ⟨_, _, _, _, hs3, _, _, _⟩
  let s_c : ℕ := Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10))
  let m_p : ℕ := Nat.floor ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 25)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have herr : 4 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20) / 256) ≤
      ((2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) / (2 * (n : ℝ) + 1)) / 4 := by
    rw [show -(1 / 256 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 20) = -(n : ℝ) ^ ((1 : ℝ) / 20) / 256 by ring]
      at herr_raw; linarith
  have hn20 : (n : ℝ) ^ ((1 : ℝ) / 20) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) := by
    rw [Real.rpow_def_of_pos zero_lt_two]; linarith
  have h4_25 : (4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 25)) :=
    (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)) ▸
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hfl_mp := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 25)))
  have hmp_lo : (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 25)) ≤ (m_p : ℝ) := by linarith
  have hmp_box : (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) < (m_p : ℝ) / 2 := by
    have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith : (n : ℝ) ^ ((1 : ℝ) / 100) + 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 25))
    rw [Real.rpow_add zero_lt_two, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num] at hpow
    linarith [Real.rpow_pos_of_pos zero_lt_two ((n : ℝ) ^ ((1 : ℝ) / 100))]
  have hp1 : C₁ * (512 * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 * (n : ℝ) + 1) *
      (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000))) ≤ (m_p : ℝ) := by
    have h2n1 : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have h13 : (n : ℝ) ^ ((3 : ℝ) / 10) * (n : ℝ) = (n : ℝ) ^ ((13 : ℝ) / 10) := by
      calc (n : ℝ) ^ ((3 : ℝ) / 10) * (n : ℝ)
          = (n : ℝ) ^ ((3 : ℝ) / 10) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((13 : ℝ) / 10) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hmul := mul_le_mul_of_nonneg_left h2n1
      (by positivity : 0 ≤ C₁ * (512 * (n : ℝ) ^ ((3 : ℝ) / 10)))
    have hlhs : C₁ * (512 * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 * (n : ℝ) + 1)) ≤
        (1 / 2 : ℝ) * Real.exp (Real.log 2 / 2 * (n : ℝ) ^ ((1 : ℝ) / 25)) := by
      have h1 : C₁ * (512 * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 * (n : ℝ) + 1)) ≤
          1536 * C₁ * (n : ℝ) ^ ((13 : ℝ) / 10) := by
        calc C₁ * (512 * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 * (n : ℝ) + 1))
            = C₁ * (512 * (n : ℝ) ^ ((3 : ℝ) / 10)) * (2 * (n : ℝ) + 1) := by ring
          _ ≤ C₁ * (512 * (n : ℝ) ^ ((3 : ℝ) / 10)) * (3 * (n : ℝ)) := hmul
          _ = 1536 * C₁ * ((n : ℝ) ^ ((3 : ℝ) / 10) * (n : ℝ)) := by ring
          _ = 1536 * C₁ * (n : ℝ) ^ ((13 : ℝ) / 10) := by rw [h13]
      linarith [hpoly]
    rw [one_mul] at hexp2
    have hprod : C₁ * (512 * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 * (n : ℝ) + 1) *
        (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000))) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 25)) := by
      rw [show C₁ * (512 * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 * (n : ℝ) + 1) *
          (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000))) =
          (C₁ * (512 * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 * (n : ℝ) + 1))) *
            (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) by ring]
      exact (mul_le_mul hlhs hexp2 (Real.rpow_nonneg zero_le_two _) (by positivity)).trans_eq
        (by rw [mul_assoc, ← Real.exp_add, Real.rpow_def_of_pos zero_lt_two]; congr 2; ring)
    exact hprod.trans hmp_lo
  have hp2 : 2 * (m_p : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / (s_c : ℝ)) := by
    have hs_le : (s_c : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / 10) := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hdiv : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (n : ℝ) / (s_c : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      exact (mul_le_mul_of_nonneg_left hs_le (Real.rpow_nonneg hn_pos.le _)).trans_eq
        (by rw [← Real.rpow_add hn_pos]; norm_num)
    have hmp_le : (m_p : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 25)) :=
      Nat.floor_le (Real.rpow_nonneg zero_le_two _)
    calc 2 * (m_p : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 25)) := by linarith
      _ = (2 : ℝ) ^ (1 + (n : ℝ) ^ ((1 : ℝ) / 25)) := by
          rw [Real.rpow_add zero_lt_two, Real.rpow_one]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / (s_c : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  exact ⟨hn2, hn4, herr, hn20, Nat.le_floor (by linarith), hmp_box, hp1, hp2⟩

private lemma approxRichHeavyJL_box_and_trunc {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsCenteredUnitVarComplexLaw μ) {n : ℕ} (hn2 : 2 ≤ n)
    (hn4 : 4 ≤ (n : ℝ) ^ (2 * smoothedEps))
    (herr20 : 4 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20) / 256) ≤
      ((2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) / (2 * (n : ℝ) + 1)) / 4)
    (hn20 : (n : ℝ) ^ ((1 : ℝ) / 20) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)))
    (M : Matrix (Fin n) (Fin n) ℂ) {α η f : ℝ} {j ℓ : ℕ}
    (hα_lo : (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α) (hα_hi : α ≤ 1)
    (hη : (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) ≤ η) (hf : 0 < f)
    (hstep : 1 ≤ 2 * smoothedScale M (smoothedBeta α n) * f⁻¹)
    (hℓL : ℓ ≤ smoothedL (smoothedBeta α n))
    {v' : Fin n → ℤ × ℤ}
    (hv' : v' ∈ approxRichHeavyJL n μ smoothedEps (smoothedScale M (smoothedBeta α n))
      (smoothedBeta α n) η f j ℓ) :
    let M_box : ℕ := Nat.floor ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)))
    let B : Finset (ℤ × ℤ) :=
      Finset.Icc (-(M_box : ℤ)) (M_box : ℤ) ×ˢ Finset.Icc (-(M_box : ℤ)) (M_box : ℤ)
    let Box : Finset (Fin n → ℤ × ℤ) := Fintype.piFinset fun _ : Fin n ↦ B
    let ρ : ℝ := (2 : ℝ) ^ (-(ℓ : ℝ)) / (512 * (n : ℝ) ^ ((3 : ℝ) / 10))
    v' ∈ Box ∧
      ∃ T : Finset (Fin n), Tᶜ.card ≤ Nat.floor ((n : ℝ) ^ ((95 : ℝ) / 100)) ∧
        (fun i ↦ if i ∈ T then v' i else (0, 0)) ∈ Box ∧
        (fun i ↦ if i ∈ T then v' i else (0, 0)) ∈ latticeLevelSet n μ ρ := by
  classical
  intro M_box B Box ρ
  set β : ℝ := smoothedBeta α n
  set S : ℝ := smoothedScale M β
  obtain ⟨hβ0, hβ1, hβ_lo⟩ := smoothedBeta_bounds hα_lo hα_hi
  have hη_pos : 0 < η := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hη
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hS_ge_n : (n : ℝ) ≤ S := natCast_le_smoothedScale M hβ0 hβ1
  have hS_pos : 0 < S := hn_pos.trans_le hS_ge_n
  obtain ⟨a, ha_jl, D, hD_lo, hD_hi, happrox⟩ := (mem_approxRichHeavyJL).mp hv'
  set s : ℝ := (2 * η * S * Real.sqrt (n : ℝ))⁻¹ * (2 * S * f⁻¹) ^ (-(j : ℤ))
  have hs_pos : 0 < s := by
    have h2 : 0 < (2 * S * f⁻¹) ^ (-(j : ℤ)) := zpow_pos (zero_lt_one.trans_le hstep) _
    positivity
  let v : Fin n → ℂ := (s : ℂ) • (D • a)
  let w : Fin n → ℂ := gaussianIntVecToComplex v'
  have hdiff_l2 : ‖WithLp.toLp 2 (v - w)‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
    simpa only [v, w, s, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_zpow,
      Complex.ofReal_ofNat] using happrox
  have hw_l2 : ‖WithLp.toLp 2 w‖ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) := by
    have ha_unit : ‖WithLp.toLp 2 a‖ = 1 :=
      (mem_richHeavy.mp (mem_richHeavyJ.mp (mem_richHeavyJL.mp ha_jl).1).1).1
    have hv_norm : ‖WithLp.toLp 2 v‖ = s * ‖D‖ := by
      rw [show WithLp.toLp 2 v = ((s : ℂ) * D) • WithLp.toLp 2 a by ext i; simp [v, mul_smul],
        norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, ha_unit, mul_one]
    have htri : ‖WithLp.toLp 2 w‖ ≤ ‖WithLp.toLp 2 v‖ + ‖WithLp.toLp 2 (v - w)‖ := by
      rw [show WithLp.toLp 2 w = WithLp.toLp 2 v - WithLp.toLp 2 (v - w) by ext i; simp]
      exact norm_sub_le _ _
    have hsD : s * ‖D‖ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) := by
      have hzpow : (2 * S * f⁻¹) ^ (-(j : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hstep)
      have hη_inv : η⁻¹ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) := by
        have := inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _) hη
        rwa [Real.rpow_neg zero_le_two, inv_inv] at this
      have hD_le_S : ‖D‖ ≤ S * Real.sqrt (n : ℝ) := by
        have hn20_n : (n : ℝ) ^ ((1 : ℝ) / 20) ≤ (n : ℝ) := by
          calc (n : ℝ) ^ ((1 : ℝ) / 20) ≤ (n : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
            _ = (n : ℝ) := Real.rpow_one _
        have hsq1 : 1 ≤ Real.sqrt (n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_ge1
        nlinarith [hD_hi, hn20_n, hS_ge_n]
      have hD_div : ‖D‖ / (2 * S * Real.sqrt (n : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
      calc s * ‖D‖
          = (2 * η * S * Real.sqrt (n : ℝ))⁻¹ * (2 * S * f⁻¹) ^ (-(j : ℤ)) * ‖D‖ := rfl
        _ ≤ (2 * η * S * Real.sqrt (n : ℝ))⁻¹ * 1 * ‖D‖ := by gcongr
        _ = η⁻¹ * (‖D‖ / (2 * S * Real.sqrt (n : ℝ))) := by ring
        _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) * (1 / 2 : ℝ) :=
            mul_le_mul hη_inv hD_div (by positivity) (Real.rpow_nonneg zero_le_two _)
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) := mul_comm _ _
    linarith [htri, hv_norm, hsD, hdiff_l2, hn20]
  have hv'_box : v' ∈ Box := by
    rw [Fintype.mem_piFinset]
    intro i
    have hcoord := (PiLp.norm_apply_le (WithLp.toLp 2 w) i).trans hw_l2
    have hbound_int : ∀ z : ℤ, |(z : ℝ)| ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)) →
        z ∈ Finset.Icc (-(M_box : ℤ)) (M_box : ℤ) := fun z hz ↦ by
      have hnat : z.natAbs ≤ M_box := Nat.le_floor (by simpa [Int.cast_abs] using hz)
      have hz_abs : |z| ≤ (M_box : ℤ) := by
        simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hnat
      exact Finset.mem_Icc.mpr (abs_le.mp hz_abs)
    exact Finset.mem_product.mpr
      ⟨hbound_int (v' i).1 (by simpa [w] using (Complex.abs_re_le_norm (w i)).trans hcoord),
       hbound_int (v' i).2 (by simpa [w] using (Complex.abs_im_le_norm (w i)).trans hcoord)⟩
  let T : Finset (Fin n) := Finset.univ.filter fun i ↦ ‖v i - w i‖ ≤ (n : ℝ) ^ (-(2 : ℝ) / 5)
  have hTc_card : Tᶜ.card ≤ Nat.floor ((n : ℝ) ^ ((95 : ℝ) / 100)) := by
    have hsum_ge : (Tᶜ.card : ℝ) * ((n : ℝ) ^ (-(2 : ℝ) / 5)) ^ 2 ≤
        ‖WithLp.toLp 2 (v - w)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc (Tᶜ.card : ℝ) * ((n : ℝ) ^ (-(2 : ℝ) / 5)) ^ 2
          = ∑ _i ∈ Tᶜ, ((n : ℝ) ^ (-(2 : ℝ) / 5)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Tᶜ, ‖(v - w) i‖ ^ 2 := Finset.sum_le_sum fun i hi ↦
            pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _)
              (lt_of_not_ge (by simpa [T] using hi : ¬‖v i - w i‖ ≤ _)).le 2
        _ ≤ ∑ i : Fin n, ‖(v - w) i‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hsq_l2 : ‖WithLp.toLp 2 (v - w)‖ ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 10) :=
      (pow_le_pow_left₀ (norm_nonneg _) hdiff_l2 2).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num)
    rw [show ((n : ℝ) ^ (-(2 : ℝ) / 5)) ^ 2 = (n : ℝ) ^ (-(4 : ℝ) / 5) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num] at hsum_ge
    refine Nat.le_floor ?_
    have hdiv : (Tᶜ.card : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) / (n : ℝ) ^ (-(4 : ℝ) / 5) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mpr (hsum_ge.trans hsq_l2)
    rw [← Real.rpow_sub hn_pos, show (1 : ℝ) / 10 - -(4 : ℝ) / 5 = (9 : ℝ) / 10 by norm_num] at hdiv
    exact hdiv.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
  let v'' : Fin n → ℂ := fun i ↦ if i ∈ T then w i else v i
  have hv_v'' : ‖v - v''‖ ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) := by
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hn_pos.le _)]; intro i
    by_cases hi : i ∈ T
    · simp only [Pi.sub_apply, v'', hi, ↓reduceIte]; exact (Finset.mem_filter.mp hi).2
    · simp only [Pi.sub_apply, v'', hi, ↓reduceIte, sub_self, norm_zero]
      exact Real.rpow_nonneg hn_pos.le _
  have hshift := condGoodLevyConc_ge_of_norm_sub_le μ smoothedEps hv_v''
    ((n : ℝ) ^ ((3 : ℝ) / 20)) (Real.rpow_nonneg hn_pos.le ((3 : ℝ) / 20))
  rw [show (n : ℝ) ^ ((3 : ℝ) / 20) + (n : ℝ) ^ ((3 : ℝ) / 20) =
    2 * (n : ℝ) ^ ((3 : ℝ) / 20) by ring] at hshift
  have hexp_eq : -((n : ℝ) ^ ((3 : ℝ) / 20)) ^ 2 /
      (256 * (n : ℝ) ^ (1 + 2 * smoothedEps) * ((n : ℝ) ^ (-(2 : ℝ) / 5)) ^ 2) =
      -(n : ℝ) ^ ((1 : ℝ) / 20) / 256 := by
    have hnum : ((n : ℝ) ^ ((3 : ℝ) / 20)) ^ 2 = (n : ℝ) ^ ((3 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
    have hden : (n : ℝ) ^ (1 + 2 * smoothedEps) * ((n : ℝ) ^ (-(2 : ℝ) / 5)) ^ 2 =
        (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(2 : ℝ) / 5)), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_add hn_pos, smoothedEps_def]; congr 1; norm_num
    rw [mul_assoc 256, hnum, hden, neg_div, neg_div, neg_inj,
      show (n : ℝ) ^ ((3 : ℝ) / 10) / (256 * (n : ℝ) ^ ((1 : ℝ) / 4)) =
        ((n : ℝ) ^ ((3 : ℝ) / 10) / (n : ℝ) ^ ((1 : ℝ) / 4)) / 256 by ring,
      ← Real.rpow_sub hn_pos]; norm_num
  rw [hexp_eq] at hshift
  let Rj : ℝ := 2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ j
  have hv_ge : (2 : ℝ) ^ (-(ℓ : ℝ) - 1) <
      condGoodLevyConc v μ smoothedEps ((n : ℝ) ^ ((3 : ℝ) / 20)) := by
    have hD_pos : 0 < ‖D‖ := hf.trans_le hD_lo
    have hc_ne : (s : ℂ) * D ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') (norm_pos_iff.mp hD_pos)
    rw [show v = ((s : ℂ) * D) • a by dsimp only [v]; rw [mul_smul],
      condGoodLevyConc_smul a μ hc_ne smoothedEps _, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le]
    have hs_inv : s⁻¹ = Rj := by
      dsimp only [s, Rj]; rw [mul_inv, inv_inv, zpow_neg, inv_inv, zpow_natCast]
    have hrad : Rj ≤ (n : ℝ) ^ ((3 : ℝ) / 20) / (s * ‖D‖) := by
      rw [show (n : ℝ) ^ ((3 : ℝ) / 20) / (s * ‖D‖) = Rj * ((n : ℝ) ^ ((3 : ℝ) / 20) / ‖D‖) by
        rw [← hs_inv]; field_simp [hs_pos.ne', hD_pos.ne']]
      exact le_mul_of_one_le_right (by dsimp only [Rj]; positivity) ((one_le_div hD_pos).mpr
        (hD_hi.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))))
    exact (mem_richHeavyJL.mp ha_jl).2.1.trans_le (condGoodLevyConc_mono a μ smoothedEps hrad)
  have hpow2 : (2 : ℝ) ^ (-(ℓ : ℝ) - 2) = (2 : ℝ) ^ (-(ℓ : ℝ)) / 4 := by
    rw [Real.rpow_sub zero_lt_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  have hv''_cond : (2 : ℝ) ^ (-(ℓ : ℝ) - 2) ≤
      condGoodLevyConc v'' μ smoothedEps (2 * (n : ℝ) ^ ((3 : ℝ) / 20)) := by
    have h2l : β ≤ (2 : ℝ) ^ (-(ℓ : ℝ)) := beta_le_two_rpow_neg_level hβ0 hβ1 hℓL
    have herr_le : 4 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 20) / 256) ≤ (2 : ℝ) ^ (-(ℓ : ℝ) - 2) := by
      rw [hpow2]; linarith [herr20.trans (div_le_div_of_nonneg_right hβ_lo (by norm_num))]
    have hpow1 : (2 : ℝ) ^ (-(ℓ : ℝ) - 1) = 2 * (2 : ℝ) ^ (-(ℓ : ℝ) - 2) := by
      rw [show -(ℓ : ℝ) - 1 = 1 + (-(ℓ : ℝ) - 2) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
    linarith
  have hcov_v'' : condGoodLevyConc v'' μ smoothedEps (2 * (n : ℝ) ^ ((3 : ℝ) / 20)) ≤
      64 * (n : ℝ) ^ ((3 : ℝ) / 10) * condGoodLevyConc v'' μ smoothedEps 1 := by
    have hR_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 20) := by
      linarith [Real.one_le_rpow hn_ge1 (by norm_num : (0 : ℝ) ≤ 3 / 20)]
    have h := condGoodLevyConc_le_sixteen_mul_sq v'' μ smoothedEps hR_ge1 zero_lt_one
    rw [div_one, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      ← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 20)), ← Real.rpow_mul hn_pos.le,
      Nat.cast_ofNat, show (3 : ℝ) / 20 * 2 = (3 : ℝ) / 10 by norm_num] at h; linarith
  have hv''_law : ρ ≤ lawLevyConc v'' μ 1 := by
    have h2law := condGoodLevyConc_le_two_mul_lawLevyConc v'' hμ smoothedEps_pos hn4 1
    have h1 : (2 : ℝ) ^ (-(ℓ : ℝ) - 2) ≤ 128 * (n : ℝ) ^ ((3 : ℝ) / 10) * lawLevyConc v'' μ 1 := by
      have hmul := mul_le_mul_of_nonneg_left h2law
        (by positivity : 0 ≤ 64 * (n : ℝ) ^ ((3 : ℝ) / 10))
      linarith
    rw [hpow2] at h1; dsimp only [ρ]
    rw [div_le_iff₀ (by positivity : 0 < 512 * (n : ℝ) ^ ((3 : ℝ) / 10))]; linarith
  let v''' : Fin n → ℤ × ℤ := fun i ↦ if i ∈ T then v' i else (0, 0)
  have hv'''_box : v''' ∈ Box := Fintype.mem_piFinset.mpr fun i ↦ by
    by_cases hi : i ∈ T
    · simp only [v''', hi, ↓reduceIte]; exact (Fintype.mem_piFinset.mp hv'_box) i
    · simp only [v''', hi, ↓reduceIte]
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hv'''_mem : v''' ∈ latticeLevelSet n μ ρ := by
    rw [mem_latticeLevelSet,
      show gaussianIntVecToComplex v''' = fun i ↦ if i ∈ T then v'' i else 0 by
        ext i; by_cases hi : i ∈ T <;> simp [v''', v'', w, hi]]
    exact hv''_law.trans (lawLevyConc_le_restrict v'' μ T 1)
  exact ⟨hv'_box, T, hTc_card, hv'''_box, hv'''_mem⟩

private lemma card_finset_of_trunc_cover {n M_box m₀ : ℕ} (hn : 1 ≤ n)
    {A_fin V_box : Finset (Fin n → ℤ × ℤ)}
    (hA_box : ∀ v' ∈ A_fin, v' ∈ Fintype.piFinset fun _ : Fin n ↦
      Finset.Icc (-(M_box : ℤ)) (M_box : ℤ) ×ˢ Finset.Icc (-(M_box : ℤ)) (M_box : ℤ))
    (hcover : ∀ v' ∈ A_fin, ∃ T : Finset (Fin n), Tᶜ.card ≤ m₀ ∧
      (fun i ↦ if i ∈ T then v' i else (0, 0)) ∈ V_box) :
    A_fin.card ≤ ((m₀ + 1) * n ^ m₀) * (2 * M_box + 1) ^ (2 * m₀) * V_box.card := by
  classical
  let B : Finset (ℤ × ℤ) :=
    Finset.Icc (-(M_box : ℤ)) (M_box : ℤ) ×ˢ Finset.Icc (-(M_box : ℤ)) (M_box : ℤ)
  let 𝒯 : Finset (Finset (Fin n)) := Finset.univ.filter fun T : Finset (Fin n) ↦ Tᶜ.card ≤ m₀
  let A_T : Finset (Fin n) → Finset (Fin n → ℤ × ℤ) :=
    fun T ↦ A_fin.filter fun v' ↦ (fun i ↦ if i ∈ T then v' i else (0, 0)) ∈ V_box
  have hsub : A_fin ⊆ 𝒯.biUnion A_T := by
    intro v' hv'
    obtain ⟨T, hTc, hV⟩ := hcover v' hv'
    exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTc⟩,
      Finset.mem_filter.mpr ⟨hv', hV⟩⟩
  have hB_card : B.card = (2 * M_box + 1) ^ 2 := by
    have hIcc : (Finset.Icc (-(M_box : ℤ)) (M_box : ℤ)).card = 2 * M_box + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.card_product, hIcc, sq]
  have hAT : ∀ T ∈ 𝒯, (A_T T).card ≤ V_box.card * (2 * M_box + 1) ^ (2 * m₀) := by
    intro T hT
    have hTc : Tᶜ.card ≤ m₀ := (Finset.mem_filter.mp hT).2
    let target : Finset ((Fin n → ℤ × ℤ) × (↥(Tᶜ : Finset (Fin n)) → ℤ × ℤ)) :=
      V_box ×ˢ Fintype.piFinset fun _ : ↥(Tᶜ : Finset (Fin n)) ↦ B
    let Φ : (Fin n → ℤ × ℤ) → (Fin n → ℤ × ℤ) × (↥(Tᶜ : Finset (Fin n)) → ℤ × ℤ) :=
      fun v' ↦ (fun i ↦ if i ∈ T then v' i else (0, 0), fun i ↦ v' i.1)
    have hΦ_le : (A_T T).card ≤ target.card := by
      refine Finset.card_le_card_of_injOn Φ (fun v' hv' ↦ ?_) (fun v₁ _ v₂ _ hEq ↦ ?_)
      · obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv'
        exact Finset.mem_product.mpr ⟨hv2, Fintype.mem_piFinset.mpr fun i ↦
          (Fintype.mem_piFinset.mp (hA_box v' hv1)) i.1⟩
      · funext i
        by_cases hi : i ∈ T
        · simpa [Φ, hi] using congrFun (congrArg Prod.fst hEq) i
        · exact congrFun (congrArg Prod.snd hEq) ⟨i, Finset.mem_compl.mpr hi⟩
    have htarget : target.card = V_box.card * B.card ^ Tᶜ.card := by
      simp [target, Finset.card_product, Fintype.card_piFinset, Finset.prod_const]
    calc (A_T T).card ≤ V_box.card * B.card ^ Tᶜ.card := hΦ_le.trans_eq htarget
      _ = V_box.card * (2 * M_box + 1) ^ (2 * Tᶜ.card) := by rw [hB_card, ← pow_mul]
      _ ≤ V_box.card * (2 * M_box + 1) ^ (2 * m₀) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  calc A_fin.card
      ≤ ∑ T ∈ 𝒯, (A_T T).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ 𝒯, V_box.card * (2 * M_box + 1) ^ (2 * m₀) := Finset.sum_le_sum hAT
    _ = 𝒯.card * (V_box.card * (2 * M_box + 1) ^ (2 * m₀)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ((m₀ + 1) * n ^ m₀) * (V_box.card * (2 * M_box + 1) ^ (2 * m₀)) :=
        Nat.mul_le_mul_right _ (card_finset_compl_le hn m₀)
    _ = ((m₀ + 1) * n ^ m₀) * (2 * M_box + 1) ^ (2 * m₀) * V_box.card := by ring

/-- **Proposition 4.16**: for `n ≥ N₀(Cξ)`, `approxRichHeavyJL` is finite
and satisfies
`|approxRichHeavyJL| ≤ 2^{2 n^{0.99}} +`
`(128 * countingContinuousConst hgood.one_le * 2^ℓ / n^{0.10})^n`.
-/
theorem counting_heavy {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsCenteredUnitVarComplexLaw μ) {Cξ : ℝ} (hgood : IsGoodComplexLaw μ Cξ) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ (M : Matrix (Fin n) (Fin n) ℂ) {α η : ℝ} {j ℓ : ℕ},
      (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) ≤ α → α ≤ 1 →
      (2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 100)) ≤ η →
      j ≤ smoothedJ (smoothedBeta α n) n → ℓ ≤ smoothedL (smoothedBeta α n) →
      (approxRichHeavyJL n μ smoothedEps (smoothedScale M (smoothedBeta α n))
          (smoothedBeta α n) η (smoothedF hgood.one_le (smoothedBeta α n)) j ℓ).Finite ∧
      ((approxRichHeavyJL n μ smoothedEps (smoothedScale M (smoothedBeta α n))
          (smoothedBeta α n) η (smoothedF hgood.one_le (smoothedBeta α n)) j ℓ).ncard : ℝ) ≤
        (2 : ℝ) ^ (2 * (n : ℝ) ^ ((99 : ℝ) / 100)) +
          (128 * countingContinuousConst hgood.one_le * (2 : ℝ) ^ ℓ /
            (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    (counting_thresholds_p hgood).and <| (counting_thresholds_kc_sc Cξ).and <|
      (counting_thresholds_rho hgood).and counting_thresholds_comb
  refine ⟨N₀, fun n hn M α η j ℓ hα_lo hα_hi hη _hjJ hℓL ↦ ?_⟩
  have hT := hN₀ n hn
  dsimp only at hT
  rcases hT with ⟨⟨hn2, hn4, herr20, hn20, hmp2, hmp_box, hp_lb_raw, hp_ub_raw⟩,
    ⟨hkC, hk1, _, hs_lo, _, hks, hss, hsn⟩, ⟨hrho1, hrho2⟩, ⟨hcomb1, hcomb2, hcomb3⟩⟩
  let β : ℝ := smoothedBeta α n
  let S : ℝ := smoothedScale M β
  let f : ℝ := smoothedF hgood.one_le β
  let A : Set (Fin n → ℤ × ℤ) := approxRichHeavyJL n μ smoothedEps S β η f j ℓ
  let s_c : ℕ := Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 10))
  let k_c : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10))
  let m_p : ℕ := Nat.floor ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 25)))
  let m₀ : ℕ := Nat.floor ((n : ℝ) ^ ((95 : ℝ) / 100))
  let M_box : ℕ := Nat.floor ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 100)))
  let C₁ : ℝ := countingContinuousConst hgood.one_le
  obtain ⟨hβ0, hβ1, hβ_lo⟩ := smoothedBeta_bounds hα_lo hα_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hf_pos : 0 < f := smoothedF_pos hgood.one_le hβ0
  have hstep : 1 ≤ 2 * S * f⁻¹ := one_le_two_mul_scale_mul_inv_f (by omega) M hgood.one_le hβ0 hβ1
  let ρ : ℝ := (2 : ℝ) ^ (-(ℓ : ℝ)) / (512 * (n : ℝ) ^ ((3 : ℝ) / 10))
  let B : Finset (ℤ × ℤ) :=
    Finset.Icc (-(M_box : ℤ)) (M_box : ℤ) ×ˢ Finset.Icc (-(M_box : ℤ)) (M_box : ℤ)
  let Box : Finset (Fin n → ℤ × ℤ) := Fintype.piFinset fun _ : Fin n ↦ B
  have hv'_props := fun (v' : Fin n → ℤ × ℤ) (hv' : v' ∈ A) ↦
    approxRichHeavyJL_box_and_trunc hμ hn2 hn4 herr20 hn20 M hα_lo hα_hi hη hf_pos hstep hℓL hv'
  have hA_fin : A.Finite := Box.finite_toSet.subset fun v' hv' ↦ (hv'_props v' hv').1
  refine ⟨hA_fin, ?_⟩
  let A_fin : Finset (Fin n → ℤ × ℤ) := hA_fin.toFinset
  let V_box : Finset (Fin n → ℤ × ℤ) := Box.filter fun w ↦ w ∈ latticeLevelSet n μ ρ
  have hA_card_nat : A_fin.card ≤
      ((m₀ + 1) * n ^ m₀) * (2 * M_box + 1) ^ (2 * m₀) * V_box.card :=
    card_finset_of_trunc_cover (by omega)
      (fun v' hv' ↦ (hv'_props v' (hA_fin.mem_toFinset.mp hv')).1)
      (fun v' hv' ↦ by
        obtain ⟨_, T, hTc, hbox, hlat⟩ := hv'_props v' (hA_fin.mem_toFinset.mp hv')
        exact ⟨T, hTc, Finset.mem_filter.mpr ⟨hbox, hlat⟩⟩)
  have hA_ncard_le : (A.ncard : ℝ) ≤
      (2 : ℝ) ^ (6 * (n : ℝ) ^ ((96 : ℝ) / 100)) * (V_box.card : ℝ) := by
    rw [Set.ncard_eq_toFinset_card A hA_fin]
    have hcast : (A_fin.card : ℝ) ≤
        (((m₀ + 1 : ℕ) : ℝ) * (n : ℝ) ^ m₀ * ((2 * M_box + 1 : ℕ) : ℝ) ^ (2 * m₀)) *
          (V_box.card : ℝ) := by exact_mod_cast hA_card_nat
    exact hcast.trans (mul_le_mul_of_nonneg_right hcomb1 (Nat.cast_nonneg _))
  obtain ⟨p, hp_prime, hp2, hmp_lt_p, hp_le_2mp⟩ := exists_odd_prime_Ioc hmp2
  have : Fact p.Prime := ⟨hp_prime⟩
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hmp_lt_p_r : (m_p : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hmp_lt_p
  have hp_le_2mp_r : (p : ℝ) ≤ 2 * (m_p : ℝ) := by exact_mod_cast hp_le_2mp
  have hV_inj : Set.InjOn (modPrime p (n := n)) (V_box : Set (Fin n → ℤ × ℤ)) := by
    refine (modPrime_injOn_abs_lt_half p n).mono fun w hw ↦ ?_
    intro i
    obtain ⟨hre_m, him_m⟩ := Finset.mem_product.mp ((Fintype.mem_piFinset.mp
      (Finset.mem_filter.mp hw).1) i)
    have hM_lt : (M_box : ℝ) < (p : ℝ) / 2 :=
      (Nat.floor_le (Real.rpow_nonneg zero_le_two _)).trans_lt (hmp_box.trans (by linarith))
    have hre : |((w i).1 : ℝ)| ≤ (M_box : ℝ) := by
      exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp hre_m) : |(w i).1| ≤ (M_box : ℤ))
    have him : |((w i).2 : ℝ)| ≤ (M_box : ℝ) := by
      exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp him_m) : |(w i).2| ≤ (M_box : ℤ))
    exact ⟨hre.trans_lt hM_lt, him.trans_lt hM_lt⟩
  have hV_le_img : V_box.card ≤ (modPrime p '' latticeLevelSet n μ ρ).ncard := by
    rw [(Finset.card_image_of_injOn hV_inj).symm, ← Set.ncard_coe_finset, Finset.coe_image]
    exact Set.ncard_le_ncard
      (Set.image_mono fun w hw ↦ (Finset.mem_filter.mp hw).2) (Set.toFinite _)
  have hρ0 : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]
    have h2l : (2 : ℝ) ^ (-(ℓ : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
    have h512 : 1 < 512 * (n : ℝ) ^ ((3 : ℝ) / 10) := by
      linarith [Real.one_le_rpow hn_ge1 (by norm_num : (0 : ℝ) ≤ 3 / 10)]
    rw [div_lt_one (by positivity)]; linarith
  have hρ_ge_raw : ((2 : ℝ) ^ (-(n : ℝ) ^ ((1 : ℝ) / 1000)) / (2 * (n : ℝ) + 1)) /
      (512 * (n : ℝ) ^ ((3 : ℝ) / 10)) ≤ ρ :=
    div_le_div_of_nonneg_right
      (hβ_lo.trans (beta_le_two_rpow_neg_level hβ0 hβ1 hℓL)) (by positivity)
  have hC₁_nn : 0 ≤ C₁ := zero_le_one.trans (countingContinuousConst_one_le hgood.one_le)
  have hρ_lb : C₁ * max (Real.exp (-(s_c : ℝ) / (k_c : ℝ))) ((s_c : ℝ) ^ (-(k_c : ℝ) / 4)) ≤ ρ := by
    rw [mul_max_of_nonneg _ _ hC₁_nn]; exact max_le (hrho1.trans hρ_ge_raw) (hrho2.trans hρ_ge_raw)
  have hρ_inv_le : ρ⁻¹ ≤
      512 * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 * (n : ℝ) + 1) *
        (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 1000)) :=
    (inv_anti₀ (by positivity) hρ_ge_raw).trans_eq (by
      rw [inv_div, div_div_eq_mul_div, Real.rpow_neg zero_le_two, div_inv_eq_mul])
  have hp_lb : C₁ * ρ⁻¹ ≤ (p : ℝ) :=
    (mul_le_mul_of_nonneg_left hρ_inv_le hC₁_nn).trans (hp_lb_raw.trans hmp_lt_p_r.le)
  have hcount := countingContinuousConst_spec_div_sixteen hgood n s_c k_c p hp2 hkC hks hss hsn
    hρ0 hρ1 hρ_lb hp_lb (hp_le_2mp_r.trans hp_ub_raw)
  have hV_bound : (V_box.card : ℝ) ≤
      (5 * (n : ℝ) * (2 * (m_p : ℝ)) ^ 2 / (s_c : ℝ)) ^ s_c +
        (64 * C₁ * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10)) ^ n := by
    refine (Nat.cast_le.mpr hV_le_img).trans (hcount.trans (add_le_add ?_ ?_))
    · refine pow_le_pow_left₀ (by positivity) ?_ s_c; gcongr
    · refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hρ0.le))
        (Real.sqrt_nonneg _)) ?_ n
      have hk_le : (k_c : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) :=
        Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
      have hsk_ge : (1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 5) ≤ (s_c : ℝ) / (k_c : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (k_c : ℝ))]
        calc (1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 5) * (k_c : ℝ)
            ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 10) := by gcongr
          _ = (1 / 2 : ℝ) * (n : ℝ) ^ ((9 : ℝ) / 10) := by
              rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
          _ ≤ (s_c : ℝ) := hs_lo
      have hsqrt_sk : (1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 5) ≤
          Real.sqrt ((s_c : ℝ) / (k_c : ℝ)) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hsq : ((1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 =
            (1 / 4 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 5) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
        linarith [Real.rpow_nonneg hn_pos.le ((4 : ℝ) / 5)]
      have hρ_inv_eq : ρ⁻¹ = 512 * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 : ℝ) ^ ℓ := by
        dsimp only [ρ]; rw [inv_div, Real.rpow_neg zero_le_two, div_inv_eq_mul, Real.rpow_natCast]
      rw [hρ_inv_eq]
      calc (C₁ / 16) * (512 * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 : ℝ) ^ ℓ) /
            Real.sqrt ((s_c : ℝ) / (k_c : ℝ))
          ≤ (C₁ / 16) * (512 * (n : ℝ) ^ ((3 : ℝ) / 10) * (2 : ℝ) ^ ℓ) /
            ((1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 5)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_sk
        _ = 64 * C₁ * (2 : ℝ) ^ ℓ * ((n : ℝ) ^ ((3 : ℝ) / 10) / (n : ℝ) ^ ((2 : ℝ) / 5)) := by ring
        _ = 64 * C₁ * (2 : ℝ) ^ ℓ / (n : ℝ) ^ ((1 : ℝ) / 10) := by
            rw [← Real.rpow_sub hn_pos,
              show (3 : ℝ) / 10 - (2 : ℝ) / 5 = -((1 : ℝ) / 10) by norm_num,
              Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
  have hfinal := hA_ncard_le.trans
    (mul_le_mul_of_nonneg_left hV_bound (Real.rpow_nonneg zero_le_two _))
  rw [mul_add] at hfinal
  refine hfinal.trans (add_le_add hcomb3 ?_)
  exact (mul_le_mul_of_nonneg_right hcomb2 (by positivity)).trans_eq
    (by rw [← mul_pow]; congr 1; ring)

end CountingHeavy

end Papers.arxiv_1908_11255

end
