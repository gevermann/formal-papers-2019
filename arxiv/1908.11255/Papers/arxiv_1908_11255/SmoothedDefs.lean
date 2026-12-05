module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.CountingContinuous
public import Papers.arxiv_1908_11255.HeavyRegularization

import Mathlib.NumberTheory.Bertrand

/-!
# Shared Smoothed-Analysis Parameters, Rich/Poor Strata, and Mod-`p` Injectivity

Shared parameter definitions, rich/poor vector strata, Bertrand prime selection, and mod-`p`
injectivity on bounded Gaussian-integer boxes for Sections 3 and 4 of Vishesh Jain,
*Quantitative invertibility of random matrices: a combinatorial perspective* (`arXiv:1908.11255v3`).

## Main declarations

* `countingContinuousConst`, `countingContinuousConst_one_le`, `countingContinuousConst_spec`:
  canonical constant `C ≥ 1` witnessing the continuous inverse Littlewood–Offord counting bound
  (`counting_continuous`).
* `exists_odd_prime_Ioc`: Bertrand's postulate wrapper yielding an odd prime `p` in `(m, 2 * m]`
  for `2 ≤ m`.
* `modPrime_injOn_abs_lt_half`: injectivity of `modPrime p` on Gaussian-integer vectors whose
  real and imaginary parts have absolute value strictly less than `p / 2`.
* `diophantineConstC`, `diophantineConstSmall`, `refined_diophantine_explicit`:
  explicit constants `(C, c)` from `refined_diophantine_bound`.
* `exists_dyadic_step_le_of_increasing`, `exists_dyadic_level_of_mem_Ioc`:
  general pigeonhole ratio lemma and base-2 dyadic covering lemma for rich vector strata.
* `smoothedEps`, `smoothedBeta`, `smoothedScale`, `smoothedF`, `smoothedJ`, `smoothedL`:
  Section 4.3 smoothed-analysis parameters (`ε = 0.025`, `β = α / (2n + 1)`,
  `S(β) = ‖M‖ + β^{-1/2} n`, `f(β) = β / (200 * C_dioph)`, `J(β, n) = ⌊100 log(β⁻¹) / log n⌋`,
  `L(β) = ⌊log_2(β⁻¹)⌋`).
* `poorHeavy`, `richHeavy`, `richHeavyJ`, `richHeavyJL`, `approxRichHeavyJL`:
  heavy-tailed poor and rich unit-vector strata and Gaussian-integer approximations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`), Sections 3.3 and
4.3–4.5.

## Formalization notes

Uses `condGoodLevyConc` uniformly across `poorHeavy`/`richHeavy`/`richHeavyJ`/`richHeavyJL`
matching Sections 4.3 and 4.5, and uses base-2 logarithm cap `⌊log_2(β⁻¹)⌋` so the dyadic blocks
partition the full rich stratum.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Named constant for `counting_continuous`, Bertrand prime, and `modPrime` injectivity -/

/-- Canonical constant `C ≥ 1` (scaled by `16` for downstream dyadic union bounds) witnessing the
continuous inverse Littlewood–Offord counting theorem (`counting_continuous`) for all `Cξ`-good
complex probability laws. -/
def countingContinuousConst {Cξ : ℝ} (hCξ : 1 ≤ Cξ) : ℝ :=
  16 * (counting_continuous hCξ).choose

/-- Definitional expansion of `countingContinuousConst`. -/
theorem countingContinuousConst_def {Cξ : ℝ} (hCξ : 1 ≤ Cξ) :
    countingContinuousConst hCξ = 16 * (counting_continuous hCξ).choose := by
  rfl

/-- `16 ≤ countingContinuousConst hCξ`. -/
theorem countingContinuousConst_ge_sixteen {Cξ : ℝ} (hCξ : 1 ≤ Cξ) :
    16 ≤ countingContinuousConst hCξ := by
  have h1 : 1 ≤ (counting_continuous hCξ).choose := (counting_continuous hCξ).choose_spec.1
  rw [countingContinuousConst_def]
  linarith

/-- `1 ≤ countingContinuousConst hCξ`. -/
theorem countingContinuousConst_one_le {Cξ : ℝ} (hCξ : 1 ≤ Cξ) :
    1 ≤ countingContinuousConst hCξ :=
  le_trans (by norm_num) (countingContinuousConst_ge_sixteen hCξ)

/-- Raw constant `(counting_continuous hCξ).choose` is at most
`countingContinuousConst hCξ / 16`. -/
theorem choose_counting_continuous_le {Cξ : ℝ} (hCξ : 1 ≤ Cξ) :
    (counting_continuous hCξ).choose ≤ countingContinuousConst hCξ / 16 := by
  rw [countingContinuousConst_def]
  linarith

/-- `countingContinuousConst hμ.one_le` satisfies the full conclusion of `counting_continuous`
(with `(countingContinuousConst hμ.one_le / 16)` in the second base). -/
theorem countingContinuousConst_spec_div_sixteen {Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsGoodComplexLaw μ Cξ)
    (n s k p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hkC : 1000 * Cξ ≤ (k : ℝ)) (hks : (k : ℝ) ≤ Real.sqrt (s : ℝ))
    (hss : Real.sqrt (s : ℝ) ≤ (s : ℝ)) (hsn : (s : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρ_lb : countingContinuousConst hμ.one_le *
      max (Real.exp (-(s : ℝ) / (k : ℝ))) ((s : ℝ) ^ (-(k : ℝ) / 4)) ≤ ρ)
    (hp_lb : countingContinuousConst hμ.one_le * ρ⁻¹ ≤ (p : ℝ))
    (hp_ub : (p : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) :
    ((modPrime p '' latticeLevelSet n μ ρ).ncard : ℝ) ≤
      (5 * (n : ℝ) * (p : ℝ) ^ 2 / (s : ℝ)) ^ s +
        ((countingContinuousConst hμ.one_le / 16) * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ))) ^ n := by
  let C₀ := (counting_continuous hμ.one_le).choose
  have hC₀_le : C₀ ≤ countingContinuousConst hμ.one_le := by
    have h1 := (counting_continuous hμ.one_le).choose_spec.1
    dsimp [C₀]
    rw [countingContinuousConst_def]
    linarith
  have hmax_nn : 0 ≤ max (Real.exp (-(s : ℝ) / (k : ℝ))) ((s : ℝ) ^ (-(k : ℝ) / 4)) :=
    le_trans (Real.exp_pos _).le (le_max_left _ _)
  have hρ_lb₀ : C₀ * max (Real.exp (-(s : ℝ) / (k : ℝ))) ((s : ℝ) ^ (-(k : ℝ) / 4)) ≤ ρ :=
    (mul_le_mul_of_nonneg_right hC₀_le hmax_nn).trans hρ_lb
  have hp_lb₀ : C₀ * ρ⁻¹ ≤ (p : ℝ) :=
    (mul_le_mul_of_nonneg_right hC₀_le (inv_nonneg.mpr hρ0.le)).trans hp_lb
  have hmain := (counting_continuous hμ.one_le).choose_spec.2 hμ n s k p hp2 hkC hks hss hsn
    hρ0 hρ1 hρ_lb₀ hp_lb₀ hp_ub
  have heq : (counting_continuous hμ.one_le).choose = countingContinuousConst hμ.one_le / 16 := by
    rw [countingContinuousConst_def]
    ring
  change ((modPrime p '' latticeLevelSet n μ ρ).ncard : ℝ) ≤
      (5 * (n : ℝ) * (p : ℝ) ^ 2 / (s : ℝ)) ^ s +
        ((counting_continuous hμ.one_le).choose * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ))) ^ n at hmain
  rwa [heq] at hmain

/-- `countingContinuousConst hμ.one_le` satisfies the statement of `counting_continuous`. -/
theorem countingContinuousConst_spec {Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsGoodComplexLaw μ Cξ)
    (n s k p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hkC : 1000 * Cξ ≤ (k : ℝ)) (hks : (k : ℝ) ≤ Real.sqrt (s : ℝ))
    (hss : Real.sqrt (s : ℝ) ≤ (s : ℝ)) (hsn : (s : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρ_lb : countingContinuousConst hμ.one_le *
      max (Real.exp (-(s : ℝ) / (k : ℝ))) ((s : ℝ) ^ (-(k : ℝ) / 4)) ≤ ρ)
    (hp_lb : countingContinuousConst hμ.one_le * ρ⁻¹ ≤ (p : ℝ))
    (hp_ub : (p : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) :
    ((modPrime p '' latticeLevelSet n μ ρ).ncard : ℝ) ≤
      (5 * (n : ℝ) * (p : ℝ) ^ 2 / (s : ℝ)) ^ s +
        (countingContinuousConst hμ.one_le * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ))) ^ n := by
  have h1 := countingContinuousConst_spec_div_sixteen hμ n s k p hp2 hkC hks hss hsn
    hρ0 hρ1 hρ_lb hp_lb hp_ub
  have hC_pos : 0 ≤ countingContinuousConst hμ.one_le :=
    (countingContinuousConst_one_le hμ.one_le).trans' zero_le_one
  have hbase_le : (countingContinuousConst hμ.one_le / 16) * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ)) ≤
      countingContinuousConst hμ.one_le * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ)) := by
    gcongr
    linarith
  have hnn :
      0 ≤ (countingContinuousConst hμ.one_le / 16) * ρ⁻¹ / Real.sqrt ((s : ℝ) / (k : ℝ)) := by
    positivity
  linarith [pow_le_pow_left₀ hnn hbase_le n]

/-- Bertrand's postulate for odd primes: for every `m : ℕ` with `2 ≤ m`, there exists an odd prime
`p` satisfying `m < p` and `p ≤ 2 * m`. -/
theorem exists_odd_prime_Ioc {m : ℕ} (hm : 2 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ m < p ∧ p ≤ 2 * m := by
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  exact ⟨p, hp, by omega, hmp, hp2m⟩

private lemma int_eq_of_cast_zmod_eq {p : ℕ} {a b : ℤ}
    (ha : |(a : ℝ)| < (p : ℝ) / 2) (hb : |(b : ℝ)| < (p : ℝ) / 2)
    (heq : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hdvd : (p : ℤ) ∣ (a - b) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub b a p).mp heq.symm
  rcases hdvd with ⟨k, hk⟩
  have hdiff_lt : |(a - b : ℝ)| < (p : ℝ) := by
    have htri : |(a : ℝ) - (b : ℝ)| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_sub _ _
    linarith
  have hk_abs : |(k : ℝ)| * (p : ℝ) < (p : ℝ) := by
    have hcast : (a - b : ℝ) = (p : ℝ) * (k : ℝ) := by exact_mod_cast hk
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith [abs_nonneg (a : ℝ)]
    rw [hcast, abs_mul, abs_of_pos hp_pos, mul_comm] at hdiff_lt
    exact hdiff_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith [abs_nonneg (a : ℝ)]
  have hk_lt1 : |(k : ℝ)| < 1 := by nlinarith
  have hk_int : |k| < 1 := by exact_mod_cast hk_lt1
  have hk0 : k = 0 := abs_lt.mp hk_int |>.left |> fun h1 ↦ by
    have h2 := (abs_lt.mp hk_int).right
    omega
  rw [hk0, mul_zero] at hk
  omega

/-- `modPrime p` is injective on the set of Gaussian-integer vectors `v : Fin n → ℤ × ℤ` whose
coordinates have real and imaginary parts strictly smaller than `p / 2` in absolute value. -/
theorem modPrime_injOn_abs_lt_half (p n : ℕ) :
    Set.InjOn (modPrime p (n := n))
      {v : Fin n → ℤ × ℤ | ∀ i : Fin n,
        |((v i).1 : ℝ)| < (p : ℝ) / 2 ∧ |((v i).2 : ℝ)| < (p : ℝ) / 2} := by
  intro v hv w hw hvw
  funext i
  have hi := congrFun hvw i
  simp only [modPrime_apply, Prod.mk.injEq] at hi
  exact Prod.ext
    (int_eq_of_cast_zmod_eq (hv i).1 (hw i).1 hi.1)
    (int_eq_of_cast_zmod_eq (hv i).2 (hw i).2 hi.2)

/-! ### 2. Explicit Diophantine constants -/

/-- Canonical constant `C ≥ 1` witnessing `refined_diophantine_bound hCξ`. -/
def diophantineConstC {Cξ : ℝ} (hCξ : 1 ≤ Cξ) : ℝ :=
  (refined_diophantine_bound hCξ).choose

/-- Definitional expansion of `diophantineConstC`. -/
theorem diophantineConstC_def {Cξ : ℝ} (hCξ : 1 ≤ Cξ) :
    diophantineConstC hCξ = (refined_diophantine_bound hCξ).choose := by rfl

/-- `1 ≤ diophantineConstC hCξ`. -/
theorem one_le_diophantineConstC {Cξ : ℝ} (hCξ : 1 ≤ Cξ) :
    1 ≤ diophantineConstC hCξ :=
  (refined_diophantine_bound hCξ).choose_spec.1

/-- Canonical exponent constant `c > 0` witnessing `refined_diophantine_bound hCξ`. -/
def diophantineConstSmall {Cξ : ℝ} (hCξ : 1 ≤ Cξ) : ℝ :=
  (refined_diophantine_bound hCξ).choose_spec.2.choose

/-- Definitional expansion of `diophantineConstSmall`. -/
theorem diophantineConstSmall_def {Cξ : ℝ} (hCξ : 1 ≤ Cξ) :
    diophantineConstSmall hCξ = (refined_diophantine_bound hCξ).choose_spec.2.choose := by rfl

/-- `0 < diophantineConstSmall hCξ`. -/
theorem diophantineConstSmall_pos {Cξ : ℝ} (hCξ : 1 ≤ Cξ) :
    0 < diophantineConstSmall hCξ :=
  (refined_diophantine_bound hCξ).choose_spec.2.choose_spec.1

/-- Explicit-constant form of Proposition 2.8 (`refined_diophantine_bound`). -/
theorem refined_diophantine_explicit {Cξ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hμ : IsGoodComplexLaw μ Cξ) {n : ℕ} (v : Fin n → ℂ) {f g α : ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hα : 0 ≤ α)
    (hdist : ∀ η : ℂ, f ≤ ‖η‖ → ‖η‖ ≤ g → α ≤ gaussianIntDist (η • v)) (r : ℝ) :
    lawLevyConc v μ r ≤
      diophantineConstC hμ.one_le * Real.exp (Real.pi * r ^ 2) *
        (Real.exp (-diophantineConstSmall hμ.one_le * g ^ 2) +
          Real.exp (-diophantineConstSmall hμ.one_le * α ^ 2) + f) :=
  (refined_diophantine_bound hμ.one_le).choose_spec.2.choose_spec.2 hμ v hf hg hα hdist r

/-! ### 3. Pigeonhole and dyadic stratification helpers -/

/-- General pigeonhole ratio lemma for bounded monotone sequences: if `f` is nondecreasing with
`β < f 0`, `f (J + 1) ≤ 1`, and `1 < β * R ^ (J + 1)` (`0 < β`, `1 ≤ R`), then there exists
`j ≤ J` with `f (j + 1) ≤ R * f j`. -/
theorem exists_dyadic_step_le_of_increasing {f : ℕ → ℝ} {J : ℕ} {β R : ℝ}
    (hβ : 0 < β) (hR : 1 ≤ R) (hf_mono : ∀ j, f j ≤ f (j + 1))
    (hf0 : β < f 0) (hfJ : f (J + 1) ≤ 1) (hpow : 1 < β * R ^ (J + 1)) :
    ∃ j : ℕ, j ≤ J ∧ f (j + 1) ≤ R * f j := by
  by_contra hnone
  push Not at hnone
  have hf_pos : ∀ k : ℕ, 0 < f k := by
    intro k
    induction k with
    | zero => exact hβ.trans hf0
    | succ k ih => exact ih.trans_le (hf_mono k)
  have hgrow : ∀ k : ℕ, k ≤ J + 1 → R ^ k * f 0 ≤ f k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ J := Nat.lt_succ_iff.mp hk
      have h1 : R * (R ^ k * f 0) ≤ R * f k :=
        mul_le_mul_of_nonneg_left (ih (Nat.le_succ_of_le hk_le)) (zero_le_one.trans hR)
      have h2 := (hnone k hk_le).le
      calc R ^ (k + 1) * f 0 = R * (R ^ k * f 0) := by ring
        _ ≤ R * f k := h1
        _ ≤ f (k + 1) := h2
  have h1 : R ^ (J + 1) * β < R ^ (J + 1) * f 0 :=
    mul_lt_mul_of_pos_left hf0 (pow_pos (zero_lt_one.trans_le hR) _)
  have h2 := hgrow (J + 1) le_rfl
  linarith

/-- Base-2 dyadic covering for `(β, 1]`: every `ρ ∈ (β, 1]` with `0 < β` lies in
`(2 ^ (-(ℓ : ℝ) - 1), 2 ^ (-(ℓ : ℝ))]` for some `ℓ ≤ Nat.floor (Real.log β⁻¹ / Real.log 2)`. -/
theorem exists_dyadic_level_of_mem_Ioc {β ρ : ℝ} (hβ0 : 0 < β)
    (hlo : β < ρ) (hhi : ρ ≤ 1) :
    ∃ ℓ : ℕ, ℓ ≤ Nat.floor (Real.log β⁻¹ / Real.log 2) ∧
      (2 : ℝ) ^ (-(ℓ : ℝ) - 1) < ρ ∧ ρ ≤ (2 : ℝ) ^ (-(ℓ : ℝ)) := by
  have hρ_pos : 0 < ρ := hβ0.trans hlo
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let ℓ : ℕ := Nat.floor (Real.log ρ⁻¹ / Real.log 2)
  have hinv_ge1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ_pos).mpr hhi
  have ht_nn : 0 ≤ Real.log ρ⁻¹ / Real.log 2 := div_nonneg (Real.log_nonneg hinv_ge1) hlog2.le
  have hℓ_le : ℓ ≤ Nat.floor (Real.log β⁻¹ / Real.log 2) := by
    refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ hlog2.le)
    exact Real.log_le_log (inv_pos.mpr hρ_pos) (inv_anti₀ hβ0 hlo.le)
  refine ⟨ℓ, hℓ_le, ?_, ?_⟩
  · have hlt : Real.log ρ⁻¹ / Real.log 2 < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlog_lt : Real.log ρ⁻¹ < ((ℓ : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp hlt
    have hlog_neg : -((ℓ : ℝ) + 1) * Real.log 2 < Real.log ρ := by
      rw [Real.log_inv] at hlog_lt
      linarith
    have hexp : Real.exp ((-((ℓ : ℝ) + 1)) * Real.log 2) < ρ := by
      rw [← Real.exp_log hρ_pos]
      exact Real.exp_lt_exp.mpr hlog_neg
    have hpow : (2 : ℝ) ^ (-(ℓ : ℝ) - 1) = Real.exp ((-((ℓ : ℝ) + 1)) * Real.log 2) := by
      rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
      congr 1
      ring
    rwa [hpow]
  · have hle : (ℓ : ℝ) ≤ Real.log ρ⁻¹ / Real.log 2 := Nat.floor_le ht_nn
    have hlog_le : (ℓ : ℝ) * Real.log 2 ≤ Real.log ρ⁻¹ :=
      (le_div_iff₀ hlog2).mp hle
    have hlog_rho : Real.log ρ ≤ -(ℓ : ℝ) * Real.log 2 := by
      rw [Real.log_inv] at hlog_le
      linarith
    have hexp : ρ ≤ Real.exp (-(ℓ : ℝ) * Real.log 2) := by
      rw [← Real.exp_log hρ_pos]
      exact Real.exp_le_exp.mpr hlog_rho
    have hpow : (2 : ℝ) ^ (-(ℓ : ℝ)) = Real.exp (-(ℓ : ℝ) * Real.log 2) := by
      rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
    rwa [hpow]

/-! ### 4. Section 4.3 smoothed-analysis parameters and poor/rich strata -/

/-- Row-regularization exponent `ε = 0.025 = 1 / 40` from Section 4.3. -/
def smoothedEps : ℝ := 1 / 40

/-- Definitional expansion of `smoothedEps`. -/
theorem smoothedEps_def : smoothedEps = 1 / 40 := by rfl

/-- `0 < smoothedEps`. -/
theorem smoothedEps_pos : 0 < smoothedEps := by
  rw [smoothedEps_def]
  norm_num

/-- `smoothedEps < 1 / 2`. -/
theorem smoothedEps_lt_half : smoothedEps < (1 : ℝ) / 2 := by
  rw [smoothedEps_def]
  norm_num

/-- Auxiliary probability parameter `β := α / (2n + 1)` from Section 4.3. -/
def smoothedBeta (α : ℝ) (n : ℕ) : ℝ :=
  α / (2 * (n : ℝ) + 1)

/-- Definitional expansion of `smoothedBeta`. -/
theorem smoothedBeta_def (α : ℝ) (n : ℕ) :
    smoothedBeta α n = α / (2 * (n : ℝ) + 1) := by rfl

/-- Positivity of `smoothedBeta α n` when `0 < α`. -/
theorem smoothedBeta_pos {α : ℝ} (hα : 0 < α) (n : ℕ) : 0 < smoothedBeta α n := by
  rw [smoothedBeta_def]
  positivity

/-- `smoothedBeta α n ≤ α` when `0 ≤ α`, hence `smoothedBeta α n ≤ 1` when `α ≤ 1`. -/
theorem smoothedBeta_le_self {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : smoothedBeta α n ≤ α := by
  rw [smoothedBeta_def]
  exact div_le_self hα (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Operator-norm scale `S(β) := ‖M‖ + β^{-1/2} n` from Section 4.2. -/
def smoothedScale {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (β : ℝ) : ℝ :=
  ‖M‖ + β ^ (-(1 : ℝ) / 2) * (n : ℝ)

/-- Definitional expansion of `smoothedScale`. -/
theorem smoothedScale_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (β : ℝ) :
    smoothedScale M β = ‖M‖ + β ^ (-(1 : ℝ) / 2) * (n : ℝ) := by rfl

/-- Nonnegativity of `smoothedScale M β` when `0 ≤ β`. -/
theorem smoothedScale_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ smoothedScale M β := by
  rw [smoothedScale_def]
  have hrpow : 0 ≤ β ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hβ _
  positivity

/-- Positivity of `smoothedScale M β` when `0 < β` and `n ≠ 0`. -/
theorem smoothedScale_pos {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℂ)
    {β : ℝ} (hβ : 0 < β) : 0 < smoothedScale M β := by
  rw [smoothedScale_def]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hnorm : 0 ≤ ‖M‖ := norm_nonneg M
  have hpow : 0 < β ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hβ _
  positivity

/-- Lower Diophantine scale `f(β) := β / (200 * C_dioph)` from Section 4.3. -/
def smoothedF {Cξ : ℝ} (hCξ : 1 ≤ Cξ) (β : ℝ) : ℝ :=
  β / (200 * diophantineConstC hCξ)

/-- Definitional expansion of `smoothedF`. -/
theorem smoothedF_def {Cξ : ℝ} (hCξ : 1 ≤ Cξ) (β : ℝ) :
    smoothedF hCξ β = β / (200 * diophantineConstC hCξ) := by rfl

/-- Positivity of `smoothedF hCξ β` when `0 < β`. -/
theorem smoothedF_pos {Cξ : ℝ} (hCξ : 1 ≤ Cξ) {β : ℝ} (hβ : 0 < β) :
    0 < smoothedF hCξ β := by
  rw [smoothedF_def]
  have hC : 1 ≤ diophantineConstC hCξ := one_le_diophantineConstC hCξ
  positivity

/-- Upper bound `smoothedF hCξ β < 1` when `0 < β ≤ 1`. -/
theorem smoothedF_lt_one {Cξ : ℝ} (hCξ : 1 ≤ Cξ) {β : ℝ} (hβ1 : β ≤ 1) :
    smoothedF hCξ β < 1 := by
  rw [smoothedF_def, div_lt_one (by linarith [one_le_diophantineConstC hCξ])]
  linarith [one_le_diophantineConstC hCξ]

/-- Pigeonhole step cap `J(β, n) := ⌊100 * log(β⁻¹) / log n⌋` from Section 4.3. -/
def smoothedJ (β : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (100 * Real.log β⁻¹ / Real.log (n : ℝ))

/-- Definitional expansion of `smoothedJ`. -/
theorem smoothedJ_def (β : ℝ) (n : ℕ) :
    smoothedJ β n = Nat.floor (100 * Real.log β⁻¹ / Real.log (n : ℝ)) := by rfl

/-- Dyadic level cap `L(β) := ⌊log_2(β⁻¹)⌋`. -/
def smoothedL (β : ℝ) : ℕ :=
  Nat.floor (Real.log β⁻¹ / Real.log 2)

/-- Definitional expansion of `smoothedL`. -/
theorem smoothedL_def (β : ℝ) :
    smoothedL β = Nat.floor (Real.log β⁻¹ / Real.log 2) := by rfl

/-- Heavy-tailed **poor** unit vectors `P(β)`: `‖v‖₂ = 1` and
`condGoodLevyConc v μ ε (2 * η * S * √n) ≤ β`. -/
def poorHeavy (n : ℕ) (μ : Measure ℂ) (ε S β η : ℝ) : Set (Fin n → ℂ) :=
  {v | ‖WithLp.toLp 2 v‖ = 1 ∧
    condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ)) ≤ β}

/-- Definitional expansion of `poorHeavy`. -/
theorem poorHeavy_def (n : ℕ) (μ : Measure ℂ) (ε S β η : ℝ) :
    poorHeavy n μ ε S β η =
      {v | ‖WithLp.toLp 2 v‖ = 1 ∧
        condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ)) ≤ β} := by rfl

@[simp, grind =]
theorem mem_poorHeavy {n : ℕ} {μ : Measure ℂ} {ε S β η : ℝ} {v : Fin n → ℂ} :
    v ∈ poorHeavy n μ ε S β η ↔
      ‖WithLp.toLp 2 v‖ = 1 ∧
        condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ)) ≤ β :=
  Iff.rfl

/-- Heavy-tailed **rich** unit vectors `R(β)`: `‖v‖₂ = 1` and
`β < condGoodLevyConc v μ ε (2 * η * S * √n)`. -/
def richHeavy (n : ℕ) (μ : Measure ℂ) (ε S β η : ℝ) : Set (Fin n → ℂ) :=
  {v | ‖WithLp.toLp 2 v‖ = 1 ∧
    β < condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ))}

/-- Definitional expansion of `richHeavy`. -/
theorem richHeavy_def (n : ℕ) (μ : Measure ℂ) (ε S β η : ℝ) :
    richHeavy n μ ε S β η =
      {v | ‖WithLp.toLp 2 v‖ = 1 ∧
        β < condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ))} := by rfl

@[simp, grind =]
theorem mem_richHeavy {n : ℕ} {μ : Measure ℂ} {ε S β η : ℝ} {v : Fin n → ℂ} :
    v ∈ richHeavy n μ ε S β η ↔
      ‖WithLp.toLp 2 v‖ = 1 ∧
        β < condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ)) :=
  Iff.rfl

/-- Pigeonhole scale stratum `R_j(β)` in the heavy-tailed regime: rich vectors `v` for which
`condGoodLevyConc` grows by at most `n^{1/100}` from scale step `j` to `j + 1`. -/
def richHeavyJ (n : ℕ) (μ : Measure ℂ) (ε S β η f : ℝ) (j : ℕ) : Set (Fin n → ℂ) :=
  {v ∈ richHeavy n μ ε S β η |
    condGoodLevyConc v μ ε
        (2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ (j + 1)) ≤
      (n : ℝ) ^ ((1 : ℝ) / 100) *
        condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ j)}

/-- Definitional expansion of `richHeavyJ`. -/
theorem richHeavyJ_def (n : ℕ) (μ : Measure ℂ) (ε S β η f : ℝ) (j : ℕ) :
    richHeavyJ n μ ε S β η f j =
      {v ∈ richHeavy n μ ε S β η |
        condGoodLevyConc v μ ε
            (2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ (j + 1)) ≤
          (n : ℝ) ^ ((1 : ℝ) / 100) *
            condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ j)} := by
  rfl

@[simp, grind =]
theorem mem_richHeavyJ {n : ℕ} {μ : Measure ℂ} {ε S β η f : ℝ} {j : ℕ} {v : Fin n → ℂ} :
    v ∈ richHeavyJ n μ ε S β η f j ↔
      v ∈ richHeavy n μ ε S β η ∧
        condGoodLevyConc v μ ε
            (2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ (j + 1)) ≤
          (n : ℝ) ^ ((1 : ℝ) / 100) *
            condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ j) :=
  Iff.rfl

/-- Dyadic level refinement `R_{j, ℓ}(β)` in the heavy-tailed regime. -/
def richHeavyJL (n : ℕ) (μ : Measure ℂ) (ε S β η f : ℝ) (j ℓ : ℕ) : Set (Fin n → ℂ) :=
  {v ∈ richHeavyJ n μ ε S β η f j |
    (2 : ℝ) ^ (-(ℓ : ℝ) - 1) <
        condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ j) ∧
      condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ j) ≤
        (2 : ℝ) ^ (-(ℓ : ℝ))}

/-- Definitional expansion of `richHeavyJL`. -/
theorem richHeavyJL_def (n : ℕ) (μ : Measure ℂ) (ε S β η f : ℝ) (j ℓ : ℕ) :
    richHeavyJL n μ ε S β η f j ℓ =
      {v ∈ richHeavyJ n μ ε S β η f j |
        (2 : ℝ) ^ (-(ℓ : ℝ) - 1) <
            condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ j) ∧
          condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ j) ≤
            (2 : ℝ) ^ (-(ℓ : ℝ))} := by
  rfl

@[simp, grind =]
theorem mem_richHeavyJL {n : ℕ} {μ : Measure ℂ} {ε S β η f : ℝ} {j ℓ : ℕ}
    {v : Fin n → ℂ} :
    v ∈ richHeavyJL n μ ε S β η f j ℓ ↔
      v ∈ richHeavyJ n μ ε S β η f j ∧
        (2 : ℝ) ^ (-(ℓ : ℝ) - 1) <
            condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ j) ∧
          condGoodLevyConc v μ ε (2 * η * S * Real.sqrt (n : ℝ) * (2 * S * f⁻¹) ^ j) ≤
            (2 : ℝ) ^ (-(ℓ : ℝ)) :=
  Iff.rfl

/-- Gaussian-integer approximations `widetilde{R_{j, ℓ}}(β)` in the heavy-tailed regime. -/
def approxRichHeavyJL (n : ℕ) (μ : Measure ℂ) (ε S β η f : ℝ) (j ℓ : ℕ) :
    Set (Fin n → ℤ × ℤ) :=
  {w : Fin n → ℤ × ℤ |
    ∃ a ∈ richHeavyJL n μ ε S β η f j ℓ, ∃ D : ℂ,
      f ≤ ‖D‖ ∧ ‖D‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) ∧
      ‖WithLp.toLp 2 (((2 * η * S * Real.sqrt (n : ℝ))⁻¹ * (2 * S * f⁻¹) ^ (-((j : ℤ))) : ℂ) •
        (D • a) - gaussianIntVecToComplex w)‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20)}

/-- Definitional expansion of `approxRichHeavyJL`. -/
theorem approxRichHeavyJL_def (n : ℕ) (μ : Measure ℂ) (ε S β η f : ℝ) (j ℓ : ℕ) :
    approxRichHeavyJL n μ ε S β η f j ℓ =
      {w : Fin n → ℤ × ℤ |
        ∃ a ∈ richHeavyJL n μ ε S β η f j ℓ, ∃ D : ℂ,
          f ≤ ‖D‖ ∧ ‖D‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) ∧
          ‖WithLp.toLp 2 (((2 * η * S * Real.sqrt (n : ℝ))⁻¹ * (2 * S * f⁻¹) ^ (-((j : ℤ))) : ℂ) •
            (D • a) - gaussianIntVecToComplex w)‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20)} := by
  rfl

@[simp, grind =]
theorem mem_approxRichHeavyJL {n : ℕ} {μ : Measure ℂ} {ε S β η f : ℝ} {j ℓ : ℕ}
    {w : Fin n → ℤ × ℤ} :
    w ∈ approxRichHeavyJL n μ ε S β η f j ℓ ↔
      ∃ a ∈ richHeavyJL n μ ε S β η f j ℓ, ∃ D : ℂ,
        f ≤ ‖D‖ ∧ ‖D‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) ∧
        ‖WithLp.toLp 2 (((2 * η * S * Real.sqrt (n : ℝ))⁻¹ * (2 * S * f⁻¹) ^ (-((j : ℤ))) : ℂ) •
          (D • a) - gaussianIntVecToComplex w)‖ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) :=
  Iff.rfl

end Papers.arxiv_1908_11255

end
