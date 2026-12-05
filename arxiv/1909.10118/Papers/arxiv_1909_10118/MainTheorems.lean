module

public import Papers.arxiv_1909_10118.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_1909_10118.BooleLogDeriv
import Papers.arxiv_1909_10118.LogDerivSublevel
import Papers.arxiv_1909_10118.UpperBounds

/-!
# Main Reverse Markov Theorems for Polynomials with Restricted Zeros

Main Turán-type reverse Markov inequalities, two-sided infimum bounds, boundary counterexamples,
and joint intended-domain non-vacuity verification for Tamás Erdélyi, *Turán-type reverse Markov
inequalities for polynomials with restricted zeros* (`arXiv:1909.10118v1`), formalized under
standard Lean axioms inside `namespace Papers.arxiv_1909_10118`:

1. **Quantitative reverse Markov inequality for small defect `1 ≤ k ≤ n / 163000`**
   (`supNorm_Icc_le_supNorm_derivative_of_le_div`,
   `supNorm_Icc_le_supNorm_derivative_real_of_le_div`), combining root-splitting factorization with
   the Govorov–Lapenko sublevel bound, the Boole logarithmic-derivative superlevel bound, and
   mean-value persistence near a maximum on `[-1, 1]`.
2. **Root-anchored reverse Markov corollary across `1 ≤ k ≤ n`**
   (`max_half_supNorm_Icc_le_supNorm_derivative`,
   `max_half_supNorm_Icc_le_supNorm_derivative_real`) for polynomials in
   `restrictedUpperHalfDiskComplex n k` and `restrictedUpperHalfDiskReal n k` vanishing at least
   once on `[-1, 1]`.
3. **Admissible root-anchored class `restrictedUpperHalfDiskRootIcc` and sharp two-sided infimum
   bounds** (`supNorm_Icc_le_supNorm_derivative_of_mem_restrictedUpperHalfDiskRootIcc`,
   `restrictedUpperHalfDiskRootIcc_sInf_bounds_explicit`,
   `restrictedUpperHalfDiskRootIcc_sInf_bounds`,
   `restrictedUpperHalfDiskRootIcc_iInf_bounds_explicit`,
   `restrictedUpperHalfDiskRootIcc_iInf_bounds`) in both guarded `ℝ` `sInf` and `ℝ≥0∞` `⨅` forms
   for all `1 ≤ n` and `0 ≤ k ≤ n`.
4. **Boundary statement/proof counterexamples and intended-domain non-vacuity witness**
   (`restrictedUpperHalfDiskRootIcc_zero_zero_eq_empty`,
   `iInf_restrictedUpperHalfDiskRootIcc_zero_zero`,
   `not_antitone_sInf_restrictedUpperHalfDisk_fixed_k`, `intended_domain_nonvacuity_witness`).

## Main declarations

* `supNorm_Icc_le_supNorm_derivative_of_le_div`,
  `supNorm_Icc_le_supNorm_derivative_real_of_le_div`.
* `max_half_supNorm_Icc_le_supNorm_derivative`, `max_half_supNorm_Icc_le_supNorm_derivative_real`.
* `restrictedUpperHalfDiskRootIcc`, `restrictedUpperHalfDiskRootIcc_def`,
  `mem_restrictedUpperHalfDiskRootIcc_iff`, `X_pow_mem_restrictedUpperHalfDiskRootIcc`,
  `nonempty_restrictedUpperHalfDiskRootIcc`, `supNorm_pos_of_mem_restrictedUpperHalfDiskRootIcc`,
  `restrictedUpperHalfDiskRootIcc_subset_of_le_of_sub_le`.
* `supNorm_Icc_le_supNorm_derivative_of_mem_restrictedUpperHalfDiskRootIcc`,
  `supNorm_derivative_div_ge_of_mem_restrictedUpperHalfDiskRootIcc`,
  `restrictedUpperHalfDiskRootIcc_sInf_bounds_explicit`,
  `restrictedUpperHalfDiskRootIcc_sInf_bounds`,
  `restrictedUpperHalfDiskRootIcc_iInf_bounds_explicit`,
  `restrictedUpperHalfDiskRootIcc_iInf_bounds`.
* `restrictedUpperHalfDiskRootIcc_zero_zero_eq_empty`,
  `iInf_restrictedUpperHalfDiskRootIcc_zero_zero`,
  `not_antitone_sInf_restrictedUpperHalfDisk_fixed_k`, `intended_domain_nonvacuity_witness`.

## Source correspondence

* `arXiv:1909.10118v1`, Section 2, Theorem 2.2 & Section 4, `(4.1)`–`(4.14)`:
  `supNorm_Icc_le_supNorm_derivative_of_le_div`,
  `supNorm_Icc_le_supNorm_derivative_real_of_le_div`.
* `arXiv:1909.10118v1`, Section 2, Corollary 2.3 & Section 4, `(4.15)` and Proof of Corollary 2.3:
  `max_half_supNorm_Icc_le_supNorm_derivative`, `max_half_supNorm_Icc_le_supNorm_derivative_real`.
* `arXiv:1909.10118v1`, Abstract, Section 2, Theorem 2.1, & Section 4, Proof of Theorem 2.1:
  `restrictedUpperHalfDiskRootIcc`,
  `supNorm_Icc_le_supNorm_derivative_of_mem_restrictedUpperHalfDiskRootIcc`,
  `restrictedUpperHalfDiskRootIcc_sInf_bounds_explicit`,
  `restrictedUpperHalfDiskRootIcc_sInf_bounds`,
  `restrictedUpperHalfDiskRootIcc_iInf_bounds_explicit`,
  `restrictedUpperHalfDiskRootIcc_iInf_bounds`.

## Implementation notes

* Theorem 2.1 is formalized with the positive-degree guard `1 ≤ n`
  (`restrictedUpperHalfDiskRootIcc_sInf_bounds`, `restrictedUpperHalfDiskRootIcc_iInf_bounds`), and
  the upper-bound reduction uses joint parameter inclusion
  (`restrictedUpperHalfDiskRootIcc_subset_of_le_of_sub_le`); see `README.md` for full formalization
  notes on the `(0, 0)` boundary case and the monotonicity direction remark.
-/

public section

noncomputable section

namespace Papers.arxiv_1909_10118

open scoped ENNReal NNReal Polynomial Topology
open MeasureTheory

open Polynomial

/-! ### Quantitative Reverse Markov Inequality for Small Defect -/

section SmallDefect

private lemma seventy_mul_exp_one_add_eight_mul_sqrt_two_lt :
    70 * Real.exp 1 + 8 * Real.sqrt 2 < 201.6 := by
  have hsqrt2 : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith [Real.exp_one_lt_d9, hsqrt2]

private lemma small_defect_radius_and_constants {n k : ℕ} (hk : 1 ≤ k)
    (hkn : (k : ℝ) ≤ (n : ℝ) / 163000) :
    let δ : ℝ := Real.sqrt (2 * (k : ℝ) / ((n : ℝ) - (k : ℝ)))
    let r : ℝ := (70 * Real.exp 1 + 8 * Real.sqrt 2) * δ
    0 < δ ∧ 0 < r ∧ r < 1 ∧
      1 / 202 * (((n : ℝ) - (k : ℝ)) / (8 * (k : ℝ))) ^ (1 / 2 : ℝ) ≤ (2 * r)⁻¹ ∧
      (2 * r)⁻¹ ≤ 1 / 4 * ((n : ℝ) - (k : ℝ)) * δ := by
  intro δ r
  have h163_r : 163000 * (k : ℝ) ≤ (n : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_r : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnk_ge : 162999 * (k : ℝ) ≤ (n : ℝ) - (k : ℝ) := by linarith
  have hnk_pos : 0 < (n : ℝ) - (k : ℝ) := by linarith
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = 2 * (k : ℝ) / ((n : ℝ) - (k : ℝ)) := Real.sq_sqrt (by positivity)
  have hAB_pos : 0 < 70 * Real.exp 1 + 8 * Real.sqrt 2 := by positivity
  have hAB_lt : 70 * Real.exp 1 + 8 * Real.sqrt 2 < 201.6 :=
    seventy_mul_exp_one_add_eight_mul_sqrt_two_lt
  have hAB_gt1 : 1 < 70 * Real.exp 1 + 8 * Real.sqrt 2 := by
    have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith
  have hr_pos : 0 < r := mul_pos hAB_pos hδ_pos
  have hδ_sq_le : δ ^ 2 ≤ 2 / 162999 := by
    rw [hδ_sq, div_le_div_iff₀ hnk_pos (by norm_num)]
    linarith
  have hr_sq_lt : r ^ 2 < 1 := by
    have hAB_sq : (70 * Real.exp 1 + 8 * Real.sqrt 2) ^ 2 < 201.6 ^ 2 :=
      pow_lt_pow_left₀ hAB_lt hAB_pos.le (by norm_num)
    calc
      r ^ 2 = (70 * Real.exp 1 + 8 * Real.sqrt 2) ^ 2 * δ ^ 2 := by dsimp [r]; ring
      _ ≤ (70 * Real.exp 1 + 8 * Real.sqrt 2) ^ 2 * (2 / 162999) :=
            mul_le_mul_of_nonneg_left hδ_sq_le (sq_nonneg _)
      _ < 201.6 ^ 2 * (2 / 162999) :=
            mul_lt_mul_of_pos_right hAB_sq (by norm_num)
      _ < 1 := by norm_num
  have hr_lt1 : r < 1 := by nlinarith [hr_pos]
  set u : ℝ := (((n : ℝ) - (k : ℝ)) / (8 * (k : ℝ))) ^ (1 / 2 : ℝ)
  have hu_eq : u = Real.sqrt (((n : ℝ) - (k : ℝ)) / (8 * (k : ℝ))) :=
    (Real.sqrt_eq_rpow _).symm
  have hu_pos : 0 < u := by rw [hu_eq]; exact Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = ((n : ℝ) - (k : ℝ)) / (8 * (k : ℝ)) := by
    rw [hu_eq, Real.sq_sqrt (by positivity)]
  have h2δu : 2 * δ * u = 1 := by
    have hpos : 0 < 2 * δ * u := by positivity
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith)
    calc
      (2 * δ * u) ^ 2 = 4 * δ ^ 2 * u ^ 2 := by ring
      _ = 4 * (2 * (k : ℝ) / ((n : ℝ) - (k : ℝ))) *
            (((n : ℝ) - (k : ℝ)) / (8 * (k : ℝ))) := by rw [hδ_sq, hu_sq]
      _ = 1 := by field_simp [hk_pos.ne', hnk_pos.ne']; ring
  have hM_lower : 1 / 202 * u ≤ (2 * r)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    calc
      1 / 202 * u * (2 * r)
          = ((70 * Real.exp 1 + 8 * Real.sqrt 2) / 202) * (2 * δ * u) := by dsimp [r]; ring
      _ = (70 * Real.exp 1 + 8 * Real.sqrt 2) / 202 := by rw [h2δu, mul_one]
      _ ≤ 1 := by linarith
  have hM_upper : (2 * r)⁻¹ ≤ 1 / 4 * ((n : ℝ) - (k : ℝ)) * δ := by
    rw [← one_div, div_le_iff₀ (by positivity)]
    calc
      (1 : ℝ) ≤ (70 * Real.exp 1 + 8 * Real.sqrt 2) * (k : ℝ) := by nlinarith
      _ = 1 / 2 * (70 * Real.exp 1 + 8 * Real.sqrt 2) *
            (((n : ℝ) - (k : ℝ)) * (2 * (k : ℝ) / ((n : ℝ) - (k : ℝ)))) := by
            field_simp [hnk_pos.ne']
      _ = 1 / 2 * (70 * Real.exp 1 + 8 * Real.sqrt 2) *
            (((n : ℝ) - (k : ℝ)) * δ ^ 2) := by rw [hδ_sq]
      _ = (1 / 4 * ((n : ℝ) - (k : ℝ)) * δ) * (2 * r) := by dsimp [r]; ring
  exact ⟨hδ_pos, hr_pos, hr_lt1, hM_lower, hM_upper⟩

/-- **Turán-type reverse Markov inequality for small defect**: for `1 ≤ k`,
`(k : ℝ) ≤ (n : ℝ) / 163000`, and `P ∈ restrictedUpperHalfDiskComplex n k`,
`1 / 202 * ((n - k) / (8 * k)) ^ (1 / 2) * ‖P‖_{[-1,1]} ≤ ‖P'‖_{[-1,1]}`. -/
theorem supNorm_Icc_le_supNorm_derivative_of_le_div {n k : ℕ} (hk : 1 ≤ k)
    (hkn : (k : ℝ) ≤ (n : ℝ) / 163000) {P : ℂ[X]}
    (hP : P ∈ restrictedUpperHalfDiskComplex n k) :
    1 / 202 * (((n : ℝ) - (k : ℝ)) / (8 * (k : ℝ))) ^ (1 / 2 : ℝ) *
        supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) ≤
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  have h163 : 163000 * k ≤ n := by
    exact_mod_cast (show 163000 * (k : ℝ) ≤ (n : ℝ) by linarith)
  have hkn_nat : k ≤ n := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn_nat
  obtain ⟨Q, hQ, R, hR, _, _, hP_eq⟩ :=
    exists_mul_of_mem_restrictedUpperHalfDiskComplex hkn_nat hP hP0
  set δ : ℝ := Real.sqrt (2 * (k : ℝ) / ((n : ℝ) - (k : ℝ)))
  set A : ℝ := 70 * Real.exp 1
  set B : ℝ := 8 * Real.sqrt 2
  set r : ℝ := (A + B) * δ
  set M : ℝ := (2 * r)⁻¹
  obtain ⟨hδ_pos, hr_pos, hr_lt1, hM_lower, hM_upper⟩ :=
    small_defect_radius_and_constants hk hkn
  set S : ℝ := supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))
  set S' : ℝ := supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ))
  have hS_pos : 0 < S :=
    (supNorm_Icc_eval_ofReal_pos_iff (by norm_num : (-1 : ℝ) < 1)).mpr hP0
  refine (mul_le_mul_of_nonneg_right hM_lower hS_pos.le).trans ?_
  by_contra hnot_le
  have hlt : S' < M * S := not_le.mp hnot_le
  obtain ⟨x₀, hx₀, hmax⟩ := exists_mem_Icc_norm_eval_eq_supNorm P (by norm_num : (-1 : ℝ) ≤ 1)
  set J : Set ℝ := Set.Icc (x₀ - r) (x₀ + r) ∩ Set.Icc (-1 : ℝ) 1
  have hJ_vol : ENNReal.ofReal r ≤ volume J := by
    rw [show J = Set.Icc (max (x₀ - r) (-1)) (min (x₀ + r) 1) from Set.Icc_inter_Icc,
      Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases min_cases (x₀ + r) 1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases max_cases (x₀ - r) (-1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith [hx₀.1, hx₀.2, hr_pos, hr_lt1]
  set E : Set ℝ := logDerivSublevelIcc Q (n - k) δ
  set F : Set ℝ := logDerivSuperlevelIcc R ((k : ℝ) / δ)
  have hvol_E : volume E < ENNReal.ofReal (A * δ) :=
    volume_logDerivSublevelIcc_lt hnk1 hQ hδ_pos
  have hvol_F : volume F ≤ ENNReal.ofReal (B * δ) :=
    volume_logDerivSuperlevelIcc_div_le hk hR hδ_pos
  have hvol_union : volume (E ∪ F) < volume J := by
    have hadd_lt : volume E + volume F < ENNReal.ofReal (A * δ) + ENNReal.ofReal (B * δ) :=
      ENNReal.add_lt_add_of_lt_of_le (hvol_F.trans_lt ENNReal.ofReal_lt_top).ne hvol_E hvol_F
    have hsum_eq : ENNReal.ofReal (A * δ) + ENNReal.ofReal (B * δ) = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_add (by dsimp [A]; positivity) (by dsimp [B]; positivity)]
      dsimp [r]; ring_nf
    exact (measure_union_le E F).trans_lt ((hadd_lt.trans_eq hsum_eq).trans_le hJ_vol)
  have hnonempty : (J \ (E ∪ F)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty, Ne, Set.sdiff_eq_empty]
    exact fun hsub ↦ hvol_union.not_ge (measure_mono hsub)
  obtain ⟨y, hyJ, hy_not⟩ := hnonempty
  have hr_eq_inv : (2 * M)⁻¹ = r := by dsimp [M]; field_simp [hr_pos.ne']
  have hy_half : 1 / 2 * S ≤ ‖P.eval (y : ℂ)‖ :=
    half_supNorm_Icc_le_norm_eval hlt.le hx₀ hmax (by rwa [hr_eq_inv])
  have hy_pos : 0 < ‖P.eval (y : ℂ)‖ := by linarith
  have hPy0 : P.eval (y : ℂ) ≠ 0 := norm_pos_iff.mp hy_pos
  have hQRy0 : Q.eval (y : ℂ) * R.eval (y : ℂ) ≠ 0 := by rwa [hP_eq, eval_mul] at hPy0
  have hQy0 : Q.eval (y : ℂ) ≠ 0 := left_ne_zero_of_mul hQRy0
  have hRy0 : R.eval (y : ℂ) ≠ 0 := right_ne_zero_of_mul hQRy0
  have hy_not_E : y ∉ E := fun hE ↦ hy_not (Or.inl hE)
  have hy_not_F : y ∉ F := fun hF ↦ hy_not (Or.inr hF)
  have hQ_gt : ((n - k : ℕ) : ℝ) * δ < ‖Q.derivative.eval (y : ℂ) / Q.eval (y : ℂ)‖ := by
    by_contra hle_Q
    exact hy_not_E (mem_logDerivSublevelIcc_iff.mpr ⟨hyJ.2, hQy0, not_lt.mp hle_Q⟩)
  have hR_lt : ‖R.derivative.eval (y : ℂ) / R.eval (y : ℂ)‖ < (k : ℝ) / δ := by
    by_contra hge_R
    exact hy_not_F (mem_logDerivSuperlevelIcc_iff.mpr ⟨hyJ.2, hRy0, not_lt.mp hge_R⟩)
  have hlog_eq : P.derivative.eval (y : ℂ) / P.eval (y : ℂ) =
      Q.derivative.eval (y : ℂ) / Q.eval (y : ℂ) +
        R.derivative.eval (y : ℂ) / R.eval (y : ℂ) := by
    rw [hP_eq, derivative_mul, eval_add, eval_mul, eval_mul, eval_mul]
    field_simp [hQy0, hRy0]
  have htri : ‖Q.derivative.eval (y : ℂ) / Q.eval (y : ℂ)‖ ≤
      ‖P.derivative.eval (y : ℂ) / P.eval (y : ℂ)‖ +
        ‖R.derivative.eval (y : ℂ) / R.eval (y : ℂ)‖ := by
    rw [hlog_eq]
    simpa using norm_add_le
      (Q.derivative.eval (y : ℂ) / Q.eval (y : ℂ) + R.derivative.eval (y : ℂ) / R.eval (y : ℂ))
      (-(R.derivative.eval (y : ℂ) / R.eval (y : ℂ)))
  have hnk_pos : 0 < (n : ℝ) - (k : ℝ) := by rw [← hnk_cast]; positivity
  have hδ_bal : ((n - k : ℕ) : ℝ) * δ - (k : ℝ) / δ = 1 / 2 * ((n : ℝ) - (k : ℝ)) * δ := by
    have hδ_sq : δ ^ 2 = 2 * (k : ℝ) / ((n : ℝ) - (k : ℝ)) := Real.sq_sqrt (by positivity)
    have hk_div : (k : ℝ) / δ = 1 / 2 * ((n : ℝ) - (k : ℝ)) * δ := by
      rw [div_eq_iff hδ_pos.ne']
      calc
        (k : ℝ) = 1 / 2 * ((n : ℝ) - (k : ℝ)) * (2 * (k : ℝ) / ((n : ℝ) - (k : ℝ))) := by
              field_simp [hnk_pos.ne']
        _ = 1 / 2 * ((n : ℝ) - (k : ℝ)) * δ ^ 2 := by rw [hδ_sq]
        _ = 1 / 2 * ((n : ℝ) - (k : ℝ)) * δ * δ := by ring
    rw [hnk_cast, hk_div]
    ring
  have hlogP_gt : 1 / 2 * ((n : ℝ) - (k : ℝ)) * δ <
      ‖P.derivative.eval (y : ℂ)‖ / ‖P.eval (y : ℂ)‖ := by
    rw [← norm_div]
    linarith
  have hPdy_gt : 1 / 2 * ((n : ℝ) - (k : ℝ)) * δ * ‖P.eval (y : ℂ)‖ <
      ‖P.derivative.eval (y : ℂ)‖ := (lt_div_iff₀ hy_pos).mp hlogP_gt
  have hPdy_le : ‖P.derivative.eval (y : ℂ)‖ ≤ S' :=
    norm_eval_ofReal_le_supNorm_Icc P.derivative hyJ.2
  have hchain : M * S < S' := calc
    M * S ≤ (1 / 4 * ((n : ℝ) - (k : ℝ)) * δ) * S :=
          mul_le_mul_of_nonneg_right hM_upper hS_pos.le
    _ = 1 / 2 * ((n : ℝ) - (k : ℝ)) * δ * (1 / 2 * S) := by ring
    _ ≤ 1 / 2 * ((n : ℝ) - (k : ℝ)) * δ * ‖P.eval (y : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hy_half (by positivity)
    _ < ‖P.derivative.eval (y : ℂ)‖ := hPdy_gt
    _ ≤ S' := hPdy_le
  linarith

/-- Real-polynomial specialization of `Polynomial.supNorm_Icc_le_supNorm_derivative_of_le_div` for
`P ∈ restrictedUpperHalfDiskReal n k`. -/
theorem supNorm_Icc_le_supNorm_derivative_real_of_le_div {n k : ℕ} (hk : 1 ≤ k)
    (hkn : (k : ℝ) ≤ (n : ℝ) / 163000) {P : ℝ[X]}
    (hP : P ∈ restrictedUpperHalfDiskReal n k) :
    1 / 202 * (((n : ℝ) - (k : ℝ)) / (8 * (k : ℝ))) ^ (1 / 2 : ℝ) *
        supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval x) ≤
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) := by
  have h := supNorm_Icc_le_supNorm_derivative_of_le_div hk hkn
    (mem_restrictedUpperHalfDiskReal_iff.mp hP)
  rwa [derivative_map, supNorm_eval_map_ofReal, supNorm_eval_map_ofReal] at h

end SmallDefect

/-! ### Root-Anchored Reverse Markov Corollary Across `1 ≤ k ≤ n` -/

section RootAnchoredCorollary

/-- **Root-anchored reverse Markov inequality across `1 ≤ k ≤ n`**: if
`P ∈ restrictedUpperHalfDiskComplex n k` (`1 ≤ k ≤ n`) vanishes at some point of `[-1, 1]`, then
`max (1 / 2) (1 / 808 * ((n - k) / k) ^ (1 / 2)) * ‖P‖_{[-1,1]} ≤ ‖P'‖_{[-1,1]}`. -/
theorem max_half_supNorm_Icc_le_supNorm_derivative {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {P : ℂ[X]} (hP : P ∈ restrictedUpperHalfDiskComplex n k)
    (hzero : ∃ a ∈ Set.Icc (-1 : ℝ) 1, P.eval (a : ℂ) = 0) :
    max (1 / 2 : ℝ) (1 / 808 * (((n : ℝ) - (k : ℝ)) / (k : ℝ)) ^ (1 / 2 : ℝ)) *
        supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) ≤
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) := by
  obtain ⟨a, ha, hroot⟩ := hzero
  set S : ℝ := supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))
  set S' : ℝ := supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ))
  have hS_nn : 0 ≤ S := supNorm_nonneg _ _
  have hhalf : 1 / 2 * S ≤ S' := half_supNorm_Icc_le_supNorm_derivative_of_eval_eq_zero ha hroot
  rw [max_mul_of_nonneg _ _ hS_nn]
  refine max_le hhalf ?_
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hnk_nn : 0 ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.mpr hkn_r
  rcases le_or_gt (k : ℝ) ((n : ℝ) / 163000) with hle | hgt
  · have hsmall := supNorm_Icc_le_supNorm_derivative_of_le_div hk hle hP
    refine (mul_le_mul_of_nonneg_right ?_ hS_nn).trans hsmall
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hq_eq : ((n : ℝ) - (k : ℝ)) / (8 * (k : ℝ)) =
        (((n : ℝ) - (k : ℝ)) / (k : ℝ)) / 8 := by ring
    have hs8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
    have hs8_le : Real.sqrt 8 ≤ 4 := by
      calc
        Real.sqrt 8 ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 4 := Real.sqrt_sq (by norm_num)
    have hinv8 : (1 / 4 : ℝ) ≤ 1 / Real.sqrt 8 := one_div_le_one_div_of_le hs8_pos hs8_le
    rw [hq_eq, Real.sqrt_div (div_nonneg hnk_nn hk_pos.le)]
    calc
      1 / 808 * Real.sqrt (((n : ℝ) - (k : ℝ)) / (k : ℝ))
          = 1 / 202 * (Real.sqrt (((n : ℝ) - (k : ℝ)) / (k : ℝ)) * (1 / 4)) := by ring
      _ ≤ 1 / 202 * (Real.sqrt (((n : ℝ) - (k : ℝ)) / (k : ℝ)) * (1 / Real.sqrt 8)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinv8 (Real.sqrt_nonneg _)) (by norm_num)
      _ = 1 / 202 * (Real.sqrt (((n : ℝ) - (k : ℝ)) / (k : ℝ)) / Real.sqrt 8) := by ring
  · have hcoef_le : 1 / 808 * (((n : ℝ) - (k : ℝ)) / (k : ℝ)) ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have hdiv_le : ((n : ℝ) - (k : ℝ)) / (k : ℝ) ≤ 404 ^ 2 := by
        rw [div_le_iff₀ hk_pos]
        linarith
      have hsqrt_le : Real.sqrt (((n : ℝ) - (k : ℝ)) / (k : ℝ)) ≤ 404 :=
        (Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq (by norm_num))
      linarith
    exact (mul_le_mul_of_nonneg_right hcoef_le hS_nn).trans hhalf

/-- Real-polynomial specialization of `Polynomial.max_half_supNorm_Icc_le_supNorm_derivative` for
`P ∈ restrictedUpperHalfDiskReal n k`. -/
theorem max_half_supNorm_Icc_le_supNorm_derivative_real {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {P : ℝ[X]} (hP : P ∈ restrictedUpperHalfDiskReal n k)
    (hzero : ∃ a ∈ Set.Icc (-1 : ℝ) 1, P.eval a = 0) :
    max (1 / 2 : ℝ) (1 / 808 * (((n : ℝ) - (k : ℝ)) / (k : ℝ)) ^ (1 / 2 : ℝ)) *
        supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval x) ≤
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval x) := by
  obtain ⟨a, ha, ha_root⟩ := hzero
  have ha_c : (P.map (algebraMap ℝ ℂ)).eval (a : ℂ) = 0 := by
    rw [eval_map, ← Complex.coe_algebraMap, P.eval₂_at_apply, ha_root, map_zero]
  have h := max_half_supNorm_Icc_le_supNorm_derivative hk hkn
    (mem_restrictedUpperHalfDiskReal_iff.mp hP) ⟨a, ha, ha_c⟩
  rwa [derivative_map, supNorm_eval_map_ofReal, supNorm_eval_map_ofReal] at h

end RootAnchoredCorollary

/-! ### Admissible Root-Anchored Class and Two-Sided Infimum Bounds -/

section AdmissibleInfimumBounds

/-- The admissible polynomial class of nonzero polynomials in `restrictedUpperHalfDiskComplex n k`
having at least one zero in `[-1, 1]`. -/
@[expose]
def restrictedUpperHalfDiskRootIcc (n k : ℕ) : Set ℂ[X] :=
  {P ∈ restrictedUpperHalfDiskComplex n k | P ≠ 0 ∧ ∃ a ∈ Set.Icc (-1 : ℝ) 1, P.eval (a : ℂ) = 0}

/-- Unfolding equation for `Polynomial.restrictedUpperHalfDiskRootIcc`. -/
theorem restrictedUpperHalfDiskRootIcc_def (n k : ℕ) :
    restrictedUpperHalfDiskRootIcc n k =
      {P ∈ restrictedUpperHalfDiskComplex n k |
        P ≠ 0 ∧ ∃ a ∈ Set.Icc (-1 : ℝ) 1, P.eval (a : ℂ) = 0} := rfl

@[simp, grind =] theorem mem_restrictedUpperHalfDiskRootIcc_iff {n k : ℕ} {P : ℂ[X]} :
    P ∈ restrictedUpperHalfDiskRootIcc n k ↔
      P ∈ restrictedUpperHalfDiskComplex n k ∧ P ≠ 0 ∧
        ∃ a ∈ Set.Icc (-1 : ℝ) 1, P.eval (a : ℂ) = 0 := Iff.rfl

/-- Monomial power membership `X ^ m ∈ restrictedUpperHalfDiskRootIcc n k` whenever `1 ≤ m`,
`n - k ≤ m`, and `m ≤ n`. -/
theorem X_pow_mem_restrictedUpperHalfDiskRootIcc {n k m : ℕ} (hm : 1 ≤ m) (hlow : n - k ≤ m)
    (hhigh : m ≤ n) : (X ^ m : ℂ[X]) ∈ restrictedUpperHalfDiskRootIcc n k :=
  ⟨X_pow_mem_restrictedUpperHalfDiskComplex hlow hhigh, pow_ne_zero m X_ne_zero,
    ⟨0, by norm_num, by simp [zero_pow (by omega : m ≠ 0)]⟩⟩

/-- For every `1 ≤ n` and `k : ℕ`, `restrictedUpperHalfDiskRootIcc n k` is nonempty (witnessed by
`X ^ n`). -/
theorem nonempty_restrictedUpperHalfDiskRootIcc {n k : ℕ} (hn : 1 ≤ n) :
    (restrictedUpperHalfDiskRootIcc n k).Nonempty :=
  ⟨X ^ n, X_pow_mem_restrictedUpperHalfDiskRootIcc hn (Nat.sub_le n k) le_rfl⟩

/-- Every polynomial in `restrictedUpperHalfDiskRootIcc n k` has strictly positive uniform norm on
`[-1, 1]`. -/
theorem supNorm_pos_of_mem_restrictedUpperHalfDiskRootIcc {n k : ℕ} {P : ℂ[X]}
    (hP : P ∈ restrictedUpperHalfDiskRootIcc n k) :
    0 < supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) :=
  (supNorm_Icc_eval_ofReal_pos_iff (by norm_num : (-1 : ℝ) < 1)).mpr hP.2.1

/-- Inclusion of `restrictedUpperHalfDiskRootIcc n₁ k₁` into `restrictedUpperHalfDiskRootIcc n₂ k₂`
whenever `n₁ ≤ n₂` and `n₂ - k₂ ≤ n₁ - k₁`. -/
theorem restrictedUpperHalfDiskRootIcc_subset_of_le_of_sub_le {n₁ k₁ n₂ k₂ : ℕ}
    (hn : n₁ ≤ n₂) (hsub : n₂ - k₂ ≤ n₁ - k₁) :
    restrictedUpperHalfDiskRootIcc n₁ k₁ ⊆ restrictedUpperHalfDiskRootIcc n₂ k₂ :=
  fun _ hP ↦ ⟨restrictedUpperHalfDiskComplex_subset_of_le_of_sub_le hn hsub hP.1, hP.2⟩

private lemma bddBelow_image_supNorm_derivative_div (s : Set ℂ[X]) :
    BddBelow ((fun P : ℂ[X] ↦
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) /
        supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))) '' s) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact div_nonneg (supNorm_nonneg _ _) (supNorm_nonneg _ _)⟩

/-- **Uniform pointwise reverse Markov lower bound on `restrictedUpperHalfDiskRootIcc n k`**:
for all `k ≤ n` and every `P ∈ restrictedUpperHalfDiskRootIcc n k`,
`1 / (808 * √2) * (n / (k + 1)) ^ (1 / 2) * ‖P‖_{[-1,1]} ≤ ‖P'‖_{[-1,1]}`. -/
theorem supNorm_Icc_le_supNorm_derivative_of_mem_restrictedUpperHalfDiskRootIcc {n k : ℕ}
    (hkn : k ≤ n) {P : ℂ[X]} (hP : P ∈ restrictedUpperHalfDiskRootIcc n k) :
    1 / (808 * Real.sqrt 2) * ((n : ℝ) / ((k : ℝ) + 1)) ^ (1 / 2 : ℝ) *
        supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) ≤
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) := by
  set S : ℝ := supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))
  have hS_nn : 0 ≤ S := supNorm_nonneg _ _
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  rcases eq_or_ne k 0 with rfl | hk0
  · have hkom := komarov_Icc_supNorm_le n hP.1
    refine (mul_le_mul_of_nonneg_right ?_ hS_nn).trans hkom
    rw [← Real.sqrt_eq_rpow]
    simp only [Nat.cast_zero, zero_add, div_one]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hexp_pos : 0 < 210 * Real.exp 1 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hsq_le : (3 * Real.sqrt (210 * Real.exp 1)) ^ 2 ≤ (2 * (808 * Real.sqrt 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hexp_pos.le, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
      linarith [Real.exp_one_lt_d9]
    exact le_of_sq_le_sq hsq_le (by positivity)
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hcor := max_half_supNorm_Icc_le_supNorm_derivative hk1 hkn hP.1 hP.2.2
    refine (mul_le_mul_of_nonneg_right ?_ hS_nn).trans hcor
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
    rcases le_or_gt (2 * k) n with h2kn | h2kn
    · refine le_trans ?_ (le_max_right _ _)
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have h2kn_r : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2kn
      have hfrac : ((n : ℝ) / ((k : ℝ) + 1)) / 2 ≤ ((n : ℝ) - (k : ℝ)) / (k : ℝ) := by
        rw [div_div, div_le_div_iff₀ (by positivity) hk_pos]
        nlinarith
      have hsqrt_le := Real.sqrt_le_sqrt hfrac
      rw [Real.sqrt_div (by positivity)] at hsqrt_le
      calc
        1 / (808 * Real.sqrt 2) * Real.sqrt ((n : ℝ) / ((k : ℝ) + 1))
            = 1 / 808 * (Real.sqrt ((n : ℝ) / ((k : ℝ) + 1)) / Real.sqrt 2) := by ring
        _ ≤ 1 / 808 * Real.sqrt (((n : ℝ) - (k : ℝ)) / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
    · refine le_trans ?_ (le_max_left _ _)
      rw [← Real.sqrt_eq_rpow]
      have hn_le : (n : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
        have : n ≤ 2 * k := by omega
        have hnr : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast this
        linarith
      have hdiv_le2 : (n : ℝ) / ((k : ℝ) + 1) ≤ 2 := (div_le_iff₀ hk1_pos).mpr hn_le
      have hsqrt_le2 : Real.sqrt ((n : ℝ) / ((k : ℝ) + 1)) ≤ Real.sqrt 2 :=
        Real.sqrt_le_sqrt hdiv_le2
      calc
        1 / (808 * Real.sqrt 2) * Real.sqrt ((n : ℝ) / ((k : ℝ) + 1))
            ≤ 1 / (808 * Real.sqrt 2) * Real.sqrt 2 :=
              mul_le_mul_of_nonneg_left hsqrt_le2 (by positivity)
        _ = 1 / 808 := by field_simp [hs2_pos.ne']
        _ ≤ 1 / 2 := by norm_num

/-- Ratio form of
`Polynomial.supNorm_Icc_le_supNorm_derivative_of_mem_restrictedUpperHalfDiskRootIcc` for `k ≤ n`
and `P ∈ restrictedUpperHalfDiskRootIcc n k`. -/
theorem supNorm_derivative_div_ge_of_mem_restrictedUpperHalfDiskRootIcc {n k : ℕ}
    (hkn : k ≤ n) {P : ℂ[X]} (hP : P ∈ restrictedUpperHalfDiskRootIcc n k) :
    1 / (808 * Real.sqrt 2) * ((n : ℝ) / ((k : ℝ) + 1)) ^ (1 / 2 : ℝ) ≤
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) /
        supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) :=
  (le_div_iff₀ (supNorm_pos_of_mem_restrictedUpperHalfDiskRootIcc hP)).mpr
    (supNorm_Icc_le_supNorm_derivative_of_mem_restrictedUpperHalfDiskRootIcc hkn hP)

/-- **Explicit two-sided reverse Markov `sInf` bounds**: for all `1 ≤ n` and `k ≤ n`, the real
infimum of `‖P'‖_{[-1,1]} / ‖P‖_{[-1,1]}` over `P ∈ restrictedUpperHalfDiskRootIcc n k` lies in
`[1 / (808 * √2) * (n / (k + 1)) ^ (1 / 2), 6 * √30 * (n / (k + 1)) ^ (1 / 2)]`. -/
theorem restrictedUpperHalfDiskRootIcc_sInf_bounds_explicit {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    1 / (808 * Real.sqrt 2) * ((n : ℝ) / ((k : ℝ) + 1)) ^ (1 / 2 : ℝ) ≤
      sInf ((fun P : ℂ[X] ↦
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) /
            supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))) ''
        restrictedUpperHalfDiskRootIcc n k) ∧
    sInf ((fun P : ℂ[X] ↦
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) /
            supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))) ''
        restrictedUpperHalfDiskRootIcc n k) ≤
      6 * Real.sqrt 30 * ((n : ℝ) / ((k : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
  constructor
  · refine le_csInf ((nonempty_restrictedUpperHalfDiskRootIcc hn).image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    exact supNorm_derivative_div_ge_of_mem_restrictedUpperHalfDiskRootIcc hkn hP
  · obtain ⟨P, hP_mem, hP_ne, hroot, hle⟩ :=
      exists_mem_restrictedUpperHalfDiskComplex_root_Icc_supNorm_derivative_le hn hkn
    have hP : P ∈ restrictedUpperHalfDiskRootIcc n k := ⟨hP_mem, hP_ne, hroot⟩
    exact (csInf_le (bddBelow_image_supNorm_derivative_div _)
      (Set.mem_image_of_mem _ hP)).trans hle

/-- **Two-sided reverse Markov `sInf` bounds**: there exist absolute constants `c₁ > 0` and
`c₂ > 0` such that for all `1 ≤ n` and `k ≤ n`, the real infimum of
`‖P'‖_{[-1,1]} / ‖P‖_{[-1,1]}` over `P ∈ restrictedUpperHalfDiskRootIcc n k` lies between
`c₁ * (n / (k + 1)) ^ (1 / 2)` and `c₂ * (n / (k + 1)) ^ (1 / 2)`. -/
theorem restrictedUpperHalfDiskRootIcc_sInf_bounds :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ ⦃n k : ℕ⦄, 1 ≤ n → k ≤ n →
      c₁ * ((n : ℝ) / ((k : ℝ) + 1)) ^ (1 / 2 : ℝ) ≤
        sInf ((fun P : ℂ[X] ↦
            supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) /
              supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))) ''
          restrictedUpperHalfDiskRootIcc n k) ∧
      sInf ((fun P : ℂ[X] ↦
            supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) /
              supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))) ''
          restrictedUpperHalfDiskRootIcc n k) ≤
        c₂ * ((n : ℝ) / ((k : ℝ) + 1)) ^ (1 / 2 : ℝ) :=
  ⟨1 / (808 * Real.sqrt 2), by positivity, 6 * Real.sqrt 30, by positivity,
    fun _ _ hn hkn ↦ restrictedUpperHalfDiskRootIcc_sInf_bounds_explicit hn hkn⟩

/-- **Explicit extended-real `⨅` bounds**: for all `1 ≤ n` and `k ≤ n`, the `ℝ≥0∞` infimum of
`ENNReal.ofReal ‖P'‖_{[-1,1]} / ENNReal.ofReal ‖P‖_{[-1,1]}` over
`P ∈ restrictedUpperHalfDiskRootIcc n k` lies between
`ENNReal.ofReal (1 / (808 * √2) * (n / (k + 1)) ^ (1 / 2))` and
`ENNReal.ofReal (6 * √30 * (n / (k + 1)) ^ (1 / 2))`. -/
theorem restrictedUpperHalfDiskRootIcc_iInf_bounds_explicit {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    ENNReal.ofReal (1 / (808 * Real.sqrt 2) * ((n : ℝ) / ((k : ℝ) + 1)) ^ (1 / 2 : ℝ)) ≤
      (⨅ P ∈ restrictedUpperHalfDiskRootIcc n k,
        ENNReal.ofReal (supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ))) /
          ENNReal.ofReal (supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)))) ∧
    (⨅ P ∈ restrictedUpperHalfDiskRootIcc n k,
        ENNReal.ofReal (supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ))) /
          ENNReal.ofReal (supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)))) ≤
      ENNReal.ofReal (6 * Real.sqrt 30 * ((n : ℝ) / ((k : ℝ) + 1)) ^ (1 / 2 : ℝ)) := by
  constructor
  · refine le_iInf₂ fun P hP ↦ ?_
    rw [← ENNReal.ofReal_div_of_pos (supNorm_pos_of_mem_restrictedUpperHalfDiskRootIcc hP)]
    exact ENNReal.ofReal_le_ofReal
      (supNorm_derivative_div_ge_of_mem_restrictedUpperHalfDiskRootIcc hkn hP)
  · obtain ⟨P, hP_mem, hP_ne, hroot, hle⟩ :=
      exists_mem_restrictedUpperHalfDiskComplex_root_Icc_supNorm_derivative_le hn hkn
    have hP : P ∈ restrictedUpperHalfDiskRootIcc n k := ⟨hP_mem, hP_ne, hroot⟩
    refine (iInf₂_le P hP).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (supNorm_pos_of_mem_restrictedUpperHalfDiskRootIcc hP)]
    exact ENNReal.ofReal_le_ofReal hle

/-- **Extended-real `⨅` reverse Markov bounds**: there exist absolute constants `c₁ > 0` and
`c₂ > 0` such that for all `1 ≤ n` and `k ≤ n`, the `ℝ≥0∞` infimum of
`ENNReal.ofReal ‖P'‖_{[-1,1]} / ENNReal.ofReal ‖P‖_{[-1,1]}` over
`P ∈ restrictedUpperHalfDiskRootIcc n k` lies between
`ENNReal.ofReal (c₁ * (n / (k + 1)) ^ (1 / 2))` and
`ENNReal.ofReal (c₂ * (n / (k + 1)) ^ (1 / 2))`. -/
theorem restrictedUpperHalfDiskRootIcc_iInf_bounds :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ ⦃n k : ℕ⦄, 1 ≤ n → k ≤ n →
      ENNReal.ofReal (c₁ * ((n : ℝ) / ((k : ℝ) + 1)) ^ (1 / 2 : ℝ)) ≤
        (⨅ P ∈ restrictedUpperHalfDiskRootIcc n k,
          ENNReal.ofReal (supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ))) /
            ENNReal.ofReal (supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)))) ∧
      (⨅ P ∈ restrictedUpperHalfDiskRootIcc n k,
          ENNReal.ofReal (supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ))) /
            ENNReal.ofReal (supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)))) ≤
        ENNReal.ofReal (c₂ * ((n : ℝ) / ((k : ℝ) + 1)) ^ (1 / 2 : ℝ)) :=
  ⟨1 / (808 * Real.sqrt 2), by positivity, 6 * Real.sqrt 30, by positivity,
    fun _ _ hn hkn ↦ restrictedUpperHalfDiskRootIcc_iInf_bounds_explicit hn hkn⟩

end AdmissibleInfimumBounds

/-! ### Boundary Counterexamples and Intended-Domain Non-Vacuity Witness -/

section CounterexamplesAndWitness

/-- At `n = 0, k = 0`, `restrictedUpperHalfDiskRootIcc 0 0` is empty because every polynomial of
degree at most `0` is constant and therefore cannot be simultaneously nonzero and vanish on
`[-1, 1]`. -/
theorem restrictedUpperHalfDiskRootIcc_zero_zero_eq_empty :
    restrictedUpperHalfDiskRootIcc 0 0 = ∅ := by
  ext P
  simp only [mem_restrictedUpperHalfDiskRootIcc_iff, Set.mem_empty_iff_false, iff_false, not_and,
    not_exists]
  intro hP hP0 a _ hev
  have hdeg0 : P.natDegree = 0 :=
    Nat.eq_zero_of_le_zero (natDegree_le_of_mem_restrictedUpperHalfDiskComplex hP)
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg0
  rw [eval_C] at hev
  exact hP0 (by simp [hev])

/-- At `n = 0, k = 0`, the extended-real infimum over `restrictedUpperHalfDiskRootIcc 0 0` equals
`⊤`, confirming the necessity of `1 ≤ n` for any finite upper bound at `n = 0`. -/
theorem iInf_restrictedUpperHalfDiskRootIcc_zero_zero :
    (⨅ P ∈ restrictedUpperHalfDiskRootIcc 0 0,
      ENNReal.ofReal (supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ))) /
        ENNReal.ofReal (supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)))) = ⊤ := by
  simp [restrictedUpperHalfDiskRootIcc_zero_zero_eq_empty]

/-- **Failure of antitonicity in `n` for fixed `k = 0`**: at `(n = 1, k = 0)`, the real `sInf` of
`‖P'‖_{[-1,1]} / ‖P‖_{[-1,1]}` over both `{P ∈ restrictedUpperHalfDiskComplex 1 0 | P ≠ 0}` and
`restrictedUpperHalfDiskRootIcc 1 0` is at most `1` (witnessed by `X`), whereas at
`(n = 1500, k = 0)` Komarov's inequality forces both infima to exceed `1`. -/
theorem not_antitone_sInf_restrictedUpperHalfDisk_fixed_k :
    sInf ((fun P : ℂ[X] ↦
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) /
            supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))) ''
        {P ∈ restrictedUpperHalfDiskComplex 1 0 | P ≠ 0}) ≤ 1 ∧
      sInf ((fun P : ℂ[X] ↦
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) /
            supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))) ''
        restrictedUpperHalfDiskRootIcc 1 0) ≤ 1 ∧
      1 < sInf ((fun P : ℂ[X] ↦
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) /
            supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))) ''
        {P ∈ restrictedUpperHalfDiskComplex 1500 0 | P ≠ 0}) ∧
      1 < sInf ((fun P : ℂ[X] ↦
          supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) /
            supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))) ''
        restrictedUpperHalfDiskRootIcc 1500 0) := by
  let ratio : ℂ[X] → ℝ := fun P ↦
    supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) /
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ))
  have hX_root : (X : ℂ[X]) ∈ restrictedUpperHalfDiskRootIcc 1 0 := by
    simpa using X_pow_mem_restrictedUpperHalfDiskRootIcc (n := 1) (k := 0) (m := 1)
      le_rfl le_rfl le_rfl
  have hX_sup : supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (X : ℂ[X]).eval (x : ℂ)) = 1 := by
    refine le_antisymm
      (supNorm_le_of_forall_norm_le zero_le_one fun x hx ↦ by simpa using abs_le.mpr hx) ?_
    have h1 := norm_eval_ofReal_le_supNorm_Icc (X : ℂ[X])
      (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    simpa using h1
  have hXd_sup :
      supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (X : ℂ[X]).derivative.eval (x : ℂ)) = 1 := by
    simp [derivative_X, supNorm_const (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))]
  have hX_ratio : ratio X = 1 := by dsimp [ratio]; rw [hXd_sup, hX_sup, div_one]
  have hX_full : (X : ℂ[X]) ∈ {P ∈ restrictedUpperHalfDiskComplex 1 0 | P ≠ 0} :=
    ⟨hX_root.1, hX_root.2.1⟩
  have h1_full : sInf (ratio '' {P ∈ restrictedUpperHalfDiskComplex 1 0 | P ≠ 0}) ≤ 1 :=
    (csInf_le (bddBelow_image_supNorm_derivative_div _)
      (Set.mem_image_of_mem ratio hX_full)).trans_eq hX_ratio
  have h1_root : sInf (ratio '' restrictedUpperHalfDiskRootIcc 1 0) ≤ 1 :=
    (csInf_le (bddBelow_image_supNorm_derivative_div _)
      (Set.mem_image_of_mem ratio hX_root)).trans_eq hX_ratio
  have hkom_const : (21 / 20 : ℝ) ≤
      2 / (3 * Real.sqrt (210 * Real.exp 1)) * Real.sqrt (1500 : ℕ) := by
    have hexp_pos : 0 < 210 * Real.exp 1 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hexp_pos.le, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h1500_pt : ∀ P : ℂ[X], P ∈ restrictedUpperHalfDiskComplex 1500 0 → P ≠ 0 →
      (21 / 20 : ℝ) ≤ ratio P := fun P hP hP0 ↦ by
    have hpos : 0 < supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) :=
      (supNorm_Icc_eval_ofReal_pos_iff (by norm_num : (-1 : ℝ) < 1)).mpr hP0
    exact hkom_const.trans ((le_div_iff₀ hpos).mpr (komarov_Icc_supNorm_le 1500 hP))
  have h1500_ne_root : (restrictedUpperHalfDiskRootIcc 1500 0).Nonempty :=
    nonempty_restrictedUpperHalfDiskRootIcc (by omega)
  have h1500_ne_full : ({P ∈ restrictedUpperHalfDiskComplex 1500 0 | P ≠ 0}).Nonempty := by
    obtain ⟨P, hP⟩ := h1500_ne_root
    exact ⟨P, hP.1, hP.2.1⟩
  have h1500_full : 1 < sInf (ratio '' {P ∈ restrictedUpperHalfDiskComplex 1500 0 | P ≠ 0}) := by
    refine (by norm_num : (1 : ℝ) < 21 / 20).trans_le (le_csInf (h1500_ne_full.image _) ?_)
    rintro _ ⟨P, ⟨hP, hP0⟩, rfl⟩
    exact h1500_pt P hP hP0
  have h1500_root : 1 < sInf (ratio '' restrictedUpperHalfDiskRootIcc 1500 0) := by
    refine (by norm_num : (1 : ℝ) < 21 / 20).trans_le (le_csInf (h1500_ne_root.image _) ?_)
    rintro _ ⟨P, hP, rfl⟩
    exact h1500_pt P hP.1 hP.2.1
  exact ⟨h1_full, h1_root, h1500_full, h1500_root⟩

/-- **Joint intended-domain non-vacuity witness**: at `n = 163000` and `k = 1`, the genuinely
complex degree-`163000` polynomial
`P = (X - 1) * (X - C (Complex.I / 2)) ^ 162998 * (X - C (2 * Complex.I))` simultaneously satisfies
all hypotheses of the small-defect and root-anchored reverse Markov theorems, belongs to
`restrictedUpperHalfDiskRootIcc 163000 1`, has a root at `1 ∈ [-1, 1]`, a strict interior root
`Complex.I / 2` in the open upper unit half-disk, a genuinely unrestricted outlier root
`2 * Complex.I ∉ Complex.closedUpperHalfUnitDisk`, and strictly positive uniform norms for both
`P` and `P.derivative` on `[-1, 1]`. -/
theorem intended_domain_nonvacuity_witness :
    let P : ℂ[X] := (X - 1) * (X - C (Complex.I / 2)) ^ 162998 * (X - C (2 * Complex.I))
    1 ≤ (1 : ℕ) ∧
      ((1 : ℕ) : ℝ) ≤ (163000 : ℝ) / 163000 ∧
      P.natDegree = 163000 ∧
      P ∈ restrictedUpperHalfDiskRootIcc 163000 1 ∧
      P ∈ restrictedUpperHalfDiskComplex 163000 1 ∧
      P ≠ 0 ∧
      P.eval 1 = 0 ∧
      Complex.I / 2 ∈ P.roots ∧
      0 < (Complex.I / 2).im ∧
      ‖Complex.I / 2‖ < 1 ∧
      2 * Complex.I ∈ P.roots ∧
      2 * Complex.I ∉ closedUpperHalfUnitDisk ∧
      0 < supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) ∧
      0 < supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) := by
  intro P
  let Q : ℂ[X] := (X - 1) * (X - C (Complex.I / 2)) ^ 162998
  let R : ℂ[X] := X - C (2 * Complex.I)
  have hX1_eq : (X - 1 : ℂ[X]) = X - C 1 := by simp
  have hmon1 : (X - 1 : ℂ[X]).Monic := hX1_eq ▸ monic_X_sub_C (1 : ℂ)
  have hdeg1 : (X - 1 : ℂ[X]).natDegree = 1 := by rw [hX1_eq, natDegree_X_sub_C]
  have hmon2 : ((X - C (Complex.I / 2)) ^ 162998).Monic :=
    (monic_X_sub_C (Complex.I / 2)).pow 162998
  have hdeg2 : ((X - C (Complex.I / 2)) ^ 162998).natDegree = 162998 := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hmonR : R.Monic := monic_X_sub_C (2 * Complex.I)
  have hdegR : R.natDegree = 1 := natDegree_X_sub_C (2 * Complex.I)
  have hmonQ : Q.Monic := hmon1.mul hmon2
  have hdegQ : Q.natDegree = 162999 := by
    dsimp [Q]
    rw [natDegree_mul hmon1.ne_zero hmon2.ne_zero, hdeg1, hdeg2]
  have hmonP : P.Monic := hmonQ.mul hmonR
  have hP_ne : P ≠ 0 := hmonP.ne_zero
  have hdegP : P.natDegree = 163000 := by
    change (Q * R).natDegree = 163000
    rw [natDegree_mul hmonQ.ne_zero hmonR.ne_zero, hdegQ, hdegR]
  have him_half : 0 < (Complex.I / 2).im := by simp
  have hnorm_half : ‖Complex.I / 2‖ < 1 := by
    rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
    norm_num
  have hhalf_mem : Complex.I / 2 ∈ closedUpperHalfUnitDisk :=
    mem_closedUpperHalfUnitDisk.mpr ⟨hnorm_half.le, him_half.le⟩
  have hQ_roots : ∀ z ∈ Q.roots, z ∈ closedUpperHalfUnitDisk := fun z hz ↦ by
    have hev : (z - 1) * (z - Complex.I / 2) ^ 162998 = 0 := by
      simpa [Q] using (mem_roots hmonQ.ne_zero).mp hz
    rcases mul_eq_zero.mp hev with hz1 | hz2
    · exact (sub_eq_zero.mp hz1) ▸ one_mem_closedUpperHalfUnitDisk
    · exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz2)) ▸ hhalf_mem
  have hR_deg : R ∈ degreeLE ℂ 1 := mem_degreeLE_nat_iff_natDegree_le.mpr hdegR.le
  have hP_mem_c : P ∈ restrictedUpperHalfDiskComplex 163000 1 :=
    (mem_restrictedUpperHalfDiskComplex_iff_exists_mul (by omega : 1 ≤ 163000)).mpr
      ⟨Q, R, rfl, hmonQ, hdegQ, hQ_roots, hR_deg⟩
  have hP_ev1 : P.eval 1 = 0 := by
    simp only [P, eval_mul, eval_sub, eval_X, eval_one, sub_self, zero_mul]
  have hP_root_mem : P ∈ restrictedUpperHalfDiskRootIcc 163000 1 :=
    ⟨hP_mem_c, hP_ne, ⟨1, by norm_num, by simpa using hP_ev1⟩⟩
  have hhalf_root : Complex.I / 2 ∈ P.roots := (mem_roots hP_ne).mpr <| by
    rw [IsRoot.def]
    simp only [P, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_one, sub_self,
      zero_pow (by omega : 162998 ≠ 0), mul_zero, zero_mul]
  have hout_root : 2 * Complex.I ∈ P.roots := (mem_roots hP_ne).mpr <| by
    rw [IsRoot.def]
    simp only [P, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero]
  have hout_not_mem : 2 * Complex.I ∉ closedUpperHalfUnitDisk := by
    rw [mem_closedUpperHalfUnitDisk, not_and_or]
    left
    simp
  have hS_pos : 0 < supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.eval (x : ℂ)) :=
    supNorm_pos_of_mem_restrictedUpperHalfDiskRootIcc hP_root_mem
  have hkn_le : ((1 : ℕ) : ℝ) ≤ (163000 : ℝ) / 163000 := by norm_num
  have hSd_pos : 0 < supNorm (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) := by
    have hthm := supNorm_Icc_le_supNorm_derivative_of_le_div le_rfl hkn_le hP_mem_c
    have hcoef_pos : 0 < 1 / 202 * (((163000 : ℝ) - ((1 : ℕ) : ℝ)) / (8 * ((1 : ℕ) : ℝ))) ^
        (1 / 2 : ℝ) := by positivity
    exact (mul_pos hcoef_pos hS_pos).trans_le hthm
  exact ⟨le_rfl, hkn_le, hdegP, hP_root_mem, hP_mem_c, hP_ne, hP_ev1, hhalf_root, him_half,
    hnorm_half, hout_root, hout_not_mem, hS_pos, hSd_pos⟩

end CounterexamplesAndWitness

end Papers.arxiv_1909_10118

end
