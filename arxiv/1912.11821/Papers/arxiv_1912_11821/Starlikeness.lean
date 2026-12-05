module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koneri Chandrasekran, Devasir John
   Prabhakaran, "Geometric properties of Clausen's Hypergeometric Function
   $_3F_2(a,b,c;d,e;z)$", arXiv:1912.11821, https://arxiv.org/abs/1912.11821v1, DOI:
   https://doi.org/10.7153/jmi-2021-15-66. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1912_11821.Defs

/-!
# Starlikeness Results for `arXiv:1912.11821v1`

This module formalizes the disc-starlikeness theorems and counterexamples for the shifted Clausen
kernel `clausenShifted` and the Hadamard-product operator `clausenOp` from Chandrasekran and
Prabhakaran (`arXiv:1912.11821v1`), corresponding to `thm1eq0`, `thm2eq001`, `cor2eq1`, and
`thm3eq0` (`main.tex` lines 337–441):

- `thm1eq0` (repaired with `‖a‖ < 1`, `0 < b`, `0 < c`, `b ≠ c`), `thm1eq0_witness`, and
  `thm1eq0_counterexample`;
- `thm2eq001` (repaired with `‖a‖ < 2`, `b ≠ c`, `β < 1`), `thm2eq001_witness`, and
  `thm2eq001_counterexample`;
- `cor2eq1` (repaired with `‖a‖ < 2`, `‖a‖ ≠ 1`, `0 < b`, `0 < c`, `b ≠ c`, `β < 1`),
  `cor2eq1_witness`, and `cor2eq1_counterexample`;
- `thm3eq0_disproof` and `thm3eq0_hypotheses_nonvacuous` (refuting the mapping claim for
  `Complex.IsSchlicht`).

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_1912_11821

/-! ### Non-resonance and exact Gamma-ratio evaluation helpers -/

private lemma ofReal_add_one_add_nat_ne_zero {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (x : ℂ) + 1 + n ≠ 0 := by
  have hpos : 0 < x + 1 + (n : ℝ) := by positivity
  exact_mod_cast hpos.ne'

private lemma half_add_nat_ne_zero (n : ℕ) : (1 / 2 : ℝ) + n ≠ 0 := by positivity

private lemma three_quarters_add_nat_ne_zero (n : ℕ) : (3 / 4 : ℝ) + n ≠ 0 := by positivity

private lemma neg_half_add_nat_ne_zero (n : ℕ) : (-1 / 2 : ℝ) + n ≠ 0 := by
  intro h
  have hnat : (2 : ℝ) * (n : ℝ) = 1 := by linarith
  exact absurd (by exact_mod_cast hnat : 2 * n = 1) (by omega)

private lemma neg_three_halves_add_nat_ne_zero (n : ℕ) : (-3 / 2 : ℝ) + n ≠ 0 := by
  intro h
  have hnat : (2 : ℝ) * (n : ℝ) = 3 := by linarith
  exact absurd (by exact_mod_cast hnat : 2 * n = 3) (by omega)

private lemma gamma_ratio_eq {x b y r : ℝ} (hx : ∀ n : ℕ, x + n ≠ 0) (m : ℕ)
    (hb : b = ((m + 1 : ℕ) : ℝ)) (hy : y = x + ((m + 1 : ℕ) : ℝ))
    (hr : (m.factorial : ℝ) / (ascPochhammer ℝ (m + 1)).eval x = r) :
    Real.Gamma x * Real.Gamma b / Real.Gamma y = r := by
  subst hb hy
  exact (real_gamma_mul_gamma_succ_div hx m).trans hr

private lemma lhs_thm1eq0_one_fourth :
    ((1 : ℝ) * 2 / (2 - 1)) * Real.Gamma (1 - ‖(1 / 4 : ℂ)‖) *
      ((1 - 1) * Real.Gamma 1 / Real.Gamma (1 - ‖(1 / 4 : ℂ)‖ + 1) -
        (1 - 2) * Real.Gamma 2 / Real.Gamma (1 - ‖(1 / 4 : ℂ)‖ + 2)) = 32 / 21 := by
  have hnorm : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by simp
  have hr : Real.Gamma (3 / 4) * Real.Gamma 2 / Real.Gamma (11 / 4) = 16 / 21 :=
    gamma_ratio_eq three_quarters_add_nat_ne_zero 1 (by norm_num) (by norm_num)
      (by simp [ascPochhammer_succ_eval, Nat.factorial]; norm_num)
  rw [hnorm, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num,
    show (3 / 4 + 2 : ℝ) = 11 / 4 by norm_num]
  calc ((1 : ℝ) * 2 / (2 - 1)) * Real.Gamma (3 / 4) *
        ((1 - 1) * Real.Gamma 1 / Real.Gamma (3 / 4 + 1) -
          (1 - 2) * Real.Gamma 2 / Real.Gamma (11 / 4))
      = 2 * (Real.Gamma (3 / 4) * Real.Gamma 2 / Real.Gamma (11 / 4)) := by ring
    _ = 32 / 21 := by rw [hr]; norm_num

private lemma lhs_thm2eq001_half_two_three :
    ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
      (((2 - 1) / (2 - 1)) * Real.Gamma 2 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 2) -
        ((3 - 1) / (3 - 1)) * Real.Gamma 3 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3)) = 8 / 5 := by
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hr2 : Real.Gamma (1 / 2) * Real.Gamma 2 / Real.Gamma (5 / 2) = 4 / 3 :=
    gamma_ratio_eq half_add_nat_ne_zero 1 (by norm_num) (by norm_num)
      (by simp [ascPochhammer_succ_eval, Nat.factorial]; norm_num)
  have hr3 : Real.Gamma (1 / 2) * Real.Gamma 3 / Real.Gamma (7 / 2) = 16 / 15 :=
    gamma_ratio_eq half_add_nat_ne_zero 2 (by norm_num) (by norm_num)
      (by simp [ascPochhammer_succ_eval, Nat.factorial]; norm_num)
  rw [hnorm, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    show (1 / 2 + 2 : ℝ) = 5 / 2 by norm_num, show (1 / 2 + 3 : ℝ) = 7 / 2 by norm_num]
  calc ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 / 2) *
        (((2 - 1) / (2 - 1)) * Real.Gamma 2 / Real.Gamma (5 / 2) -
          ((3 - 1) / (3 - 1)) * Real.Gamma 3 / Real.Gamma (7 / 2))
      = 6 * (Real.Gamma (1 / 2) * Real.Gamma 2 / Real.Gamma (5 / 2) -
          Real.Gamma (1 / 2) * Real.Gamma 3 / Real.Gamma (7 / 2)) := by ring
    _ = 8 / 5 := by rw [hr2, hr3]; norm_num

private lemma lhs_thm2eq001_five_halves :
    ((3 : ℝ) * 4 / (4 - 3)) * Real.Gamma (1 - ‖(5 / 2 : ℂ)‖) *
      (((3 - 1) / (3 - 1)) * Real.Gamma 3 / Real.Gamma (1 - ‖(5 / 2 : ℂ)‖ + 3) -
        ((4 - 1) / (4 - 1)) * Real.Gamma 4 / Real.Gamma (1 - ‖(5 / 2 : ℂ)‖ + 4)) = -64 := by
  have hnorm : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by simp
  have hr3 : Real.Gamma (-3 / 2) * Real.Gamma 3 / Real.Gamma (3 / 2) = 16 / 3 :=
    gamma_ratio_eq neg_three_halves_add_nat_ne_zero 2 (by norm_num) (by norm_num)
      (by simp [ascPochhammer_succ_eval, Nat.factorial]; norm_num)
  have hr4 : Real.Gamma (-3 / 2) * Real.Gamma 4 / Real.Gamma (5 / 2) = 32 / 3 :=
    gamma_ratio_eq neg_three_halves_add_nat_ne_zero 3 (by norm_num) (by norm_num)
      (by simp [ascPochhammer_succ_eval, Nat.factorial]; norm_num)
  rw [hnorm, show (1 - 5 / 2 : ℝ) = -3 / 2 by norm_num,
    show (-3 / 2 + 3 : ℝ) = 3 / 2 by norm_num, show (-3 / 2 + 4 : ℝ) = 5 / 2 by norm_num]
  calc ((3 : ℝ) * 4 / (4 - 3)) * Real.Gamma (-3 / 2) *
        (((3 - 1) / (3 - 1)) * Real.Gamma 3 / Real.Gamma (3 / 2) -
          ((4 - 1) / (4 - 1)) * Real.Gamma 4 / Real.Gamma (5 / 2))
      = 12 * (Real.Gamma (-3 / 2) * Real.Gamma 3 / Real.Gamma (3 / 2) -
          Real.Gamma (-3 / 2) * Real.Gamma 4 / Real.Gamma (5 / 2)) := by ring
    _ = -64 := by rw [hr3, hr4]; norm_num

/-! ### Starlikeness of the shifted Clausen kernel -/

/-- Repaired sufficient condition for `clausenShifted a (b : ℂ) (c : ℂ)` to belong to
`Complex.IsDiscStarlike lam`, requiring `‖a‖ < 1`, `0 < b`, `0 < c`, `b ≠ c`, and `0 < lam`. -/
theorem thm1eq0 {a : ℂ} {b c lam : ℝ} (ha : ‖a‖ < 1) (hb : 0 < b) (hc : 0 < c)
    (hbc : b ≠ c) (hlam : 0 < lam)
    (hle : (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        ((lam - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          (lam - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤ 2 * lam) :
    Complex.IsDiscStarlike lam (clausenShifted a (b : ℂ) (c : ℂ)) := by
  have hna : Complex.IsNormalizedAnalytic (clausenShifted a (b : ℂ) (c : ℂ)) :=
    isNormalizedAnalytic_clausenShifted a
      (ofReal_add_one_add_nat_ne_zero hb) (ofReal_add_one_add_nat_ne_zero hc)
  have hs1 := hasSum_succ_mul_clausenTermReal ha hb hc hbc
  have hs0 := hasSum_clausenTermReal (by linarith : ‖a‖ < 2) ha.ne hb hc hbc
  have hsum_val :
      ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        ((1 - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          (1 - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c))) +
      (lam - 1) * ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        (Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) - Real.Gamma c / Real.Gamma (1 - ‖a‖ + c))) =
      (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        ((lam - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          (lam - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) := by ring
  have hcomb :
      HasSum (fun n : ℕ ↦ ((n : ℝ) + lam) * clausenTermReal ‖a‖ b c n)
        ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((lam - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (lam - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c))) := by
    have hadd := hs1.add (hs0.mul_left (lam - 1))
    rw [hsum_val] at hadd
    exact hadd.congr_fun fun n ↦ by ring
  have htail :
      HasSum (fun n : ℕ ↦ ((n : ℝ) + 1 + lam) * clausenTermReal ‖a‖ b c (n + 1))
        ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((lam - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (lam - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) - lam) := by
    have ht := hasSum_tail_one_of_hasSum hcomb
    rw [Nat.cast_zero, zero_add, clausenTermReal_zero, mul_one] at ht
    exact ht.congr_fun fun n ↦ by push_cast; ring
  have hle_term : ∀ n : ℕ,
      ((n : ℝ) + 1 + lam) *
        ‖Complex.taylorCoeffZero (clausenShifted a (b : ℂ) (c : ℂ)) (n + 2)‖ ≤
      ((n : ℝ) + 1 + lam) * clausenTermReal ‖a‖ b c (n + 1) := fun n ↦
    mul_le_mul_of_nonneg_left (norm_taylorCoeffZero_clausenShifted_succ_le a hb hc (n + 1))
      (by positivity)
  have hsum :
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1 + lam) *
        ‖Complex.taylorCoeffZero (clausenShifted a (b : ℂ) (c : ℂ)) (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_term htail.summable
  have htsum :
      (∑' n : ℕ, ((n : ℝ) + 1 + lam) *
        ‖Complex.taylorCoeffZero (clausenShifted a (b : ℂ) (c : ℂ)) (n + 2)‖) ≤ lam := by
    have hts := hsum.tsum_le_tsum hle_term htail.summable
    rw [htail.tsum_eq] at hts
    linarith
  exact Complex.isDiscStarlike_of_tsum_le hlam hna hsum htsum

/-- Concrete non-vacuity witness for `thm1eq0` at `a = 1 / 4`, `b = 1`, `c = 2`, `lam = 1`. -/
theorem thm1eq0_witness :
    (1 / 4 : ℂ) ≠ 0 ∧ ‖(1 / 4 : ℂ)‖ < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      ‖(1 / 4 : ℂ)‖ - 1 < 1 ∧ ‖(1 / 4 : ℂ)‖ - 1 < 2 ∧ (1 : ℝ) ≠ 2 ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      ((1 : ℝ) * 2 / (2 - 1)) * Real.Gamma (1 - ‖(1 / 4 : ℂ)‖) *
        ((1 - 1) * Real.Gamma 1 / Real.Gamma (1 - ‖(1 / 4 : ℂ)‖ + 1) -
          (1 - 2) * Real.Gamma 2 / Real.Gamma (1 - ‖(1 / 4 : ℂ)‖ + 2)) = 32 / 21 ∧
      ((1 : ℝ) * 2 / (2 - 1)) * Real.Gamma (1 - ‖(1 / 4 : ℂ)‖) *
        ((1 - 1) * Real.Gamma 1 / Real.Gamma (1 - ‖(1 / 4 : ℂ)‖ + 1) -
          (1 - 2) * Real.Gamma 2 / Real.Gamma (1 - ‖(1 / 4 : ℂ)‖ + 2)) ≤ 2 * 1 ∧
      Complex.IsDiscStarlike 1 (clausenShifted (1 / 4) 1 2) := by
  have hnorm : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by simp
  have hlhs := lhs_thm1eq0_one_fourth
  refine ⟨by norm_num, by rw [hnorm]; norm_num, by norm_num, by norm_num,
    by rw [hnorm]; norm_num, by rw [hnorm]; norm_num, by norm_num, by norm_num, by norm_num,
    hlhs, by linarith, ?_⟩
  simpa using thm1eq0 (a := (1 / 4 : ℂ)) (b := 1) (c := 2) (lam := 1)
    (by rw [hnorm]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith)

/-- Counterexample refuting the unrepaired starlikeness claim for `clausenShifted` without
`‖a‖ < 1`, witnessed at `a = 3 / 2`, `b = 5`, `c = 6`, `lam = 1`. -/
theorem thm1eq0_counterexample :
    ¬ (∀ (a : ℂ) (b c lam : ℝ), a ≠ 0 → 0 < b → 0 < c → ‖a‖ - 1 < b → ‖a‖ - 1 < c → b ≠ c →
        0 < lam → lam ≤ 1 →
        (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((lam - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (lam - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤ 2 * lam →
        Complex.IsDiscStarlike lam (clausenShifted a (b : ℂ) (c : ℂ))) := by
  intro h
  have hnorm : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by simp
  have hr5 : Real.Gamma (-1 / 2) * Real.Gamma 5 / Real.Gamma (9 / 2) = -256 / 35 :=
    gamma_ratio_eq neg_half_add_nat_ne_zero 4 (by norm_num) (by norm_num)
      (by simp [ascPochhammer_succ_eval, Nat.factorial]; norm_num)
  have hr6 : Real.Gamma (-1 / 2) * Real.Gamma 6 / Real.Gamma (11 / 2) = -512 / 63 :=
    gamma_ratio_eq neg_half_add_nat_ne_zero 5 (by norm_num) (by norm_num)
      (by simp [ascPochhammer_succ_eval, Nat.factorial]; norm_num)
  have hlhs :
      ((5 : ℝ) * 6 / (6 - 5)) * Real.Gamma (1 - ‖(3 / 2 : ℂ)‖) *
        ((1 - 5) * Real.Gamma 5 / Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 5) -
          (1 - 6) * Real.Gamma 6 / Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 6)) = -1024 / 3 := by
    rw [hnorm, show (1 - 3 / 2 : ℝ) = -1 / 2 by norm_num,
      show (-1 / 2 + 5 : ℝ) = 9 / 2 by norm_num, show (-1 / 2 + 6 : ℝ) = 11 / 2 by norm_num]
    calc ((5 : ℝ) * 6 / (6 - 5)) * Real.Gamma (-1 / 2) *
          ((1 - 5) * Real.Gamma 5 / Real.Gamma (9 / 2) -
            (1 - 6) * Real.Gamma 6 / Real.Gamma (11 / 2))
        = 30 * ((-4) * (Real.Gamma (-1 / 2) * Real.Gamma 5 / Real.Gamma (9 / 2)) -
            (-5) * (Real.Gamma (-1 / 2) * Real.Gamma 6 / Real.Gamma (11 / 2))) := by ring
      _ = -1024 / 3 := by rw [hr5, hr6]; norm_num
  have hstar := h (3 / 2) 5 6 1 (by norm_num) (by norm_num) (by norm_num)
    (by rw [hnorm]; norm_num) (by rw [hnorm]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith)
  have hle := hstar.norm_taylorCoeffZero_two_le
  rw [taylorCoeffZero_clausenShifted_two (3 / 2)
    (ofReal_add_one_add_nat_ne_zero (by norm_num : (0 : ℝ) < 5))
    (ofReal_add_one_add_nat_ne_zero (by norm_num : (0 : ℝ) < 6))] at hle
  have hc2 : (3 / 2 : ℂ) * ((5 : ℝ) : ℂ) * ((6 : ℝ) : ℂ) /
      ((((5 : ℝ) : ℂ) + 1) * (((6 : ℝ) : ℂ) + 1)) = ((15 / 14 : ℝ) : ℂ) := by norm_num
  rw [hc2, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hle
  linarith

/-! ### Starlikeness of `clausenOp` on rotated bounded turning functions -/

/-- Repaired sufficient condition for `clausenOp a (b : ℂ) (c : ℂ)` to map
`Complex.IsRotatedBoundedTurning β` into `Complex.IsDiscStarlike lam`, requiring `‖a‖ < 2`,
`‖a‖ ≠ 1`, `b ≠ 1`, `c ≠ 1`, `0 < b`, `0 < c`, `b ≠ c`, `0 < lam`, and `β < 1`. -/
theorem thm2eq001 {a : ℂ} {b c lam β : ℝ} (ha : ‖a‖ < 2) (ha1 : ‖a‖ ≠ 1) (hb1 : b ≠ 1)
    (hc1 : c ≠ 1) (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c) (hlam : 0 < lam) (hβ : β < 1)
    (hle : (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        (((b - lam) / (b - 1)) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          ((c - lam) / (c - 1)) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤
      lam * (1 + 1 / (2 * (1 - β))) +
        (lam - 1) * b * c / ((‖a‖ - 1) * (b - 1) * (c - 1))) :
    ∀ f : ℂ → ℂ, Complex.IsRotatedBoundedTurning β f →
      Complex.IsDiscStarlike lam (clausenOp a (b : ℂ) (c : ℂ) f) := by
  intro f hf
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hna : Complex.IsNormalizedAnalytic (clausenOp a (b : ℂ) (c : ℂ) f) :=
    isNormalizedAnalytic_clausenOp a (ofReal_add_one_add_nat_ne_zero hb)
      (ofReal_add_one_add_nat_ne_zero hc) hf.isNormalizedAnalytic
  have hs0 := hasSum_clausenTermReal ha ha1 hb hc hbc
  have hsdiv := hasSum_clausenTermReal_div_succ (by linarith : ‖a‖ < 3) ha1
    (by linarith : ‖a‖ ≠ 2) hb1 hc1 hb hc hbc
  have hgamma2 : Real.Gamma (2 - ‖a‖) = (1 - ‖a‖) * Real.Gamma (1 - ‖a‖) := by
    have h1a : 1 - ‖a‖ ≠ 0 := sub_ne_zero.mpr ha1.symm
    rw [show (2 - ‖a‖ : ℝ) = (1 - ‖a‖) + 1 by ring, Real.Gamma_add_one h1a]
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have ha1' : ‖a‖ - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hb1' : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hc1' : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have hsum_val :
      ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        (Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) - Real.Gamma c / Real.Gamma (1 - ‖a‖ + c))) +
      (lam - 1) * ((b * c / ((‖a‖ - 1) * (b - 1) * (c - 1))) *
        (Real.Gamma (2 - ‖a‖) / (c - b) *
          ((c - 1) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (b - 1) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) - 1)) =
      (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        (((b - lam) / (b - 1)) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          ((c - lam) / (c - 1)) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) -
        (lam - 1) * b * c / ((‖a‖ - 1) * (b - 1) * (c - 1)) := by
    rw [hgamma2]
    field_simp
    ring
  have hcomb :
      HasSum (fun n : ℕ ↦
        clausenTermReal ‖a‖ b c n + (lam - 1) * (clausenTermReal ‖a‖ b c n / ((n : ℝ) + 1)))
        ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          (((b - lam) / (b - 1)) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            ((c - lam) / (c - 1)) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) -
          (lam - 1) * b * c / ((‖a‖ - 1) * (b - 1) * (c - 1))) := by
    have hadd := hs0.add (hsdiv.mul_left (lam - 1))
    rwa [hsum_val] at hadd
  have htail := hasSum_tail_one_of_hasSum hcomb
  rw [Nat.cast_zero, zero_add, clausenTermReal_zero, div_one, mul_one,
    show 1 + (lam - 1) = lam by ring] at htail
  have hscaled := htail.mul_left (2 * (1 - β))
  have hbound_sum :
      2 * (1 - β) * ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        (((b - lam) / (b - 1)) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          ((c - lam) / (c - 1)) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) -
        (lam - 1) * b * c / ((‖a‖ - 1) * (b - 1) * (c - 1)) - lam) ≤ lam := by
    have hdiff :
        (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          (((b - lam) / (b - 1)) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            ((c - lam) / (c - 1)) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) -
          (lam - 1) * b * c / ((‖a‖ - 1) * (b - 1) * (c - 1)) - lam ≤
        lam / (2 * (1 - β)) := by
      have : lam * (1 + 1 / (2 * (1 - β))) - lam = lam / (2 * (1 - β)) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by field_simp)
  have hle_term : ∀ n : ℕ,
      ((n : ℝ) + 1 + lam) *
        ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖ ≤
      2 * (1 - β) * (clausenTermReal ‖a‖ b c (n + 1) +
        (lam - 1) * (clausenTermReal ‖a‖ b c (n + 1) / (((n + 1 : ℕ) : ℝ) + 1))) := fun n ↦ by
    have htc := norm_taylorCoeffZero_clausenOp_succ_le a hb hc
      hf.isNormalizedAnalytic.differentiableOn (n + 1)
    have hcoeff := hf.norm_taylorCoeffZero_le (by omega : 2 ≤ n + 2)
    have hcn := clausenTermReal_nonneg (norm_nonneg a) hb hc (n + 1)
    have hmul :
        ((n : ℝ) + 1 + lam) *
          ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖ ≤
        ((n : ℝ) + 1 + lam) * (clausenTermReal ‖a‖ b c (n + 1) *
          (2 * (1 - β) / ((n + 2 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (htc.trans (mul_le_mul_of_nonneg_left hcoeff hcn)) (by positivity)
    refine hmul.trans_eq ?_
    have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hsum :
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1 + lam) *
        ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_term hscaled.summable
  have htsum :
      (∑' n : ℕ, ((n : ℝ) + 1 + lam) *
        ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖) ≤ lam :=
    (hsum.tsum_le_tsum hle_term hscaled.summable).trans
      (by rw [hscaled.tsum_eq]; exact hbound_sum)
  exact Complex.isDiscStarlike_of_tsum_le hlam hna hsum htsum

/-- Concrete non-vacuity witness for `thm2eq001` at `a = 1 / 2`, `b = 2`, `c = 3`, `lam = 1`,
`β = 19 / 20`, and `f = id`. -/
theorem thm2eq001_witness :
    (1 / 2 : ℂ) ≠ 0 ∧ ‖(1 / 2 : ℂ)‖ < 2 ∧ ‖(1 / 2 : ℂ)‖ ≠ 1 ∧ (2 : ℝ) ≠ 1 ∧ (3 : ℝ) ≠ 1 ∧
      (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧ ‖(1 / 2 : ℂ)‖ - 1 < 2 ∧ ‖(1 / 2 : ℂ)‖ - 1 < 3 ∧
      (2 : ℝ) ≠ 3 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (19 / 20 : ℝ) < 1 ∧
      ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
        (((2 - 1) / (2 - 1)) * Real.Gamma 2 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 2) -
          ((3 - 1) / (3 - 1)) * Real.Gamma 3 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3)) = 8 / 5 ∧
      ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
        (((2 - 1) / (2 - 1)) * Real.Gamma 2 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 2) -
          ((3 - 1) / (3 - 1)) * Real.Gamma 3 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3)) ≤
        (1 : ℝ) * (1 + 1 / (2 * (1 - (19 / 20 : ℝ)))) +
          (1 - 1) * 2 * 3 / ((‖(1 / 2 : ℂ)‖ - 1) * (2 - 1) * (3 - 1)) ∧
      Complex.IsRotatedBoundedTurning (19 / 20) id ∧
      Complex.IsDiscStarlike 1 (clausenOp (1 / 2) 2 3 id) := by
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hlhs := lhs_thm2eq001_half_two_three
  have hid : Complex.IsRotatedBoundedTurning (19 / 20) id :=
    Complex.isRotatedBoundedTurning_id (by norm_num)
  exact ⟨by norm_num, by rw [hnorm]; norm_num, by rw [hnorm]; norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by rw [hnorm]; norm_num, by rw [hnorm]; norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hlhs, by rw [hlhs]; norm_num, hid, by
    simpa using thm2eq001 (a := (1 / 2 : ℂ)) (b := 2) (c := 3) (lam := 1) (β := 19 / 20)
      (by rw [hnorm]; norm_num) (by rw [hnorm]; norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hlhs]; norm_num) id hid⟩

/-- Counterexample refuting the unrepaired `clausenOp` starlikeness claim on
`Complex.IsRotatedBoundedTurning` without `‖a‖ < 2`, witnessed at `a = 5 / 2`, `b = 3`, `c = 4`,
`lam = 1`, `β = 0`, and `f = Complex.rotatedBoundedTurningExtremal 0`. -/
theorem thm2eq001_counterexample :
    ¬ (∀ (a : ℂ) (b c lam β : ℝ), a ≠ 0 → 0 < b → 0 < c → ‖a‖ ≠ 1 → b ≠ 1 → c ≠ 1 →
        ‖a‖ - 1 < b → ‖a‖ - 1 < c → b ≠ c → 0 < lam → lam ≤ 1 → β < 1 →
        (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          (((b - lam) / (b - 1)) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            ((c - lam) / (c - 1)) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤
          lam * (1 + 1 / (2 * (1 - β))) +
            (lam - 1) * b * c / ((‖a‖ - 1) * (b - 1) * (c - 1)) →
        ∀ f : ℂ → ℂ, Complex.IsRotatedBoundedTurning β f →
          Complex.IsDiscStarlike lam (clausenOp a (b : ℂ) (c : ℂ) f)) := by
  intro h
  have hnorm : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by simp
  have hlhs := lhs_thm2eq001_five_halves
  have hbt : Complex.IsRotatedBoundedTurning 0 (Complex.rotatedBoundedTurningExtremal 0) :=
    Complex.isRotatedBoundedTurning_logOneSub (by norm_num)
  have hstar := h (5 / 2) 3 4 1 0 (by norm_num) (by norm_num) (by norm_num)
    (by rw [hnorm]; norm_num) (by norm_num) (by norm_num) (by rw [hnorm]; norm_num)
    (by rw [hnorm]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hlhs]; norm_num) (Complex.rotatedBoundedTurningExtremal 0) hbt
  have hle := hstar.norm_taylorCoeffZero_two_le
  rw [taylorCoeffZero_clausenOp_two (5 / 2)
    (ofReal_add_one_add_nat_ne_zero (by norm_num : (0 : ℝ) < 3))
    (ofReal_add_one_add_nat_ne_zero (by norm_num : (0 : ℝ) < 4))
    hbt.isNormalizedAnalytic.differentiableOn] at hle
  rw [norm_mul, Complex.norm_taylorCoeffZero_rotatedBoundedTurningExtremal (by norm_num)
    (by norm_num : 2 ≤ 2)] at hle
  have hc2 : (5 / 2 : ℂ) * ((3 : ℝ) : ℂ) * ((4 : ℝ) : ℂ) /
      ((((3 : ℝ) : ℂ) + 1) * (((4 : ℝ) : ℂ) + 1)) = ((3 / 2 : ℝ) : ℂ) := by norm_num
  rw [hc2, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hle
  norm_num at hle

/-! ### Special case `lam = 1` on rotated bounded turning functions -/

/-- Repaired sufficient condition for `clausenOp a (b : ℂ) (c : ℂ)` to map
`Complex.IsRotatedBoundedTurning β` into `Complex.IsDiscStarlike 1`, requiring `‖a‖ < 2`,
`‖a‖ ≠ 1`, `0 < b`, `0 < c`, `b ≠ c`, and `β < 1`. -/
theorem cor2eq1 {a : ℂ} {b c β : ℝ} (ha : ‖a‖ < 2) (ha1 : ‖a‖ ≠ 1) (hb : 0 < b) (hc : 0 < c)
    (hbc : b ≠ c) (hβ : β < 1)
    (hle : (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        (Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤ 1 + 1 / (2 * (1 - β))) :
    ∀ f : ℂ → ℂ, Complex.IsRotatedBoundedTurning β f →
      Complex.IsDiscStarlike 1 (clausenOp a (b : ℂ) (c : ℂ) f) := by
  intro f hf
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hna : Complex.IsNormalizedAnalytic (clausenOp a (b : ℂ) (c : ℂ) f) :=
    isNormalizedAnalytic_clausenOp a (ofReal_add_one_add_nat_ne_zero hb)
      (ofReal_add_one_add_nat_ne_zero hc) hf.isNormalizedAnalytic
  have htail := hasSum_tail_one_of_hasSum (hasSum_clausenTermReal ha ha1 hb hc hbc)
  rw [clausenTermReal_zero] at htail
  have hscaled := htail.mul_left (2 * (1 - β))
  have hbound_sum :
      2 * (1 - β) * ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        (Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) - 1) ≤ 1 := by
    have hdiff :
        (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          (Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) - 1 ≤ 1 / (2 * (1 - β)) := by linarith
    exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by field_simp)
  have hle_term : ∀ n : ℕ,
      ((n : ℝ) + 1 + 1) * ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖ ≤
        2 * (1 - β) * clausenTermReal ‖a‖ b c (n + 1) := fun n ↦ by
    have htc := norm_taylorCoeffZero_clausenOp_succ_le a hb hc
      hf.isNormalizedAnalytic.differentiableOn (n + 1)
    have hcoeff := hf.norm_taylorCoeffZero_le (by omega : 2 ≤ n + 2)
    have hcn := clausenTermReal_nonneg (norm_nonneg a) hb hc (n + 1)
    have hmul :
        ((n : ℝ) + 1 + 1) * ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖ ≤
          ((n : ℝ) + 1 + 1) *
            (clausenTermReal ‖a‖ b c (n + 1) * (2 * (1 - β) / ((n + 2 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (htc.trans (mul_le_mul_of_nonneg_left hcoeff hcn)) (by positivity)
    refine hmul.trans_eq ?_
    have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hsum :
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1 + 1) *
        ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_term hscaled.summable
  have htsum :
      (∑' n : ℕ, ((n : ℝ) + 1 + 1) *
        ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖) ≤ 1 :=
    (hsum.tsum_le_tsum hle_term hscaled.summable).trans
      (by rw [hscaled.tsum_eq]; exact hbound_sum)
  exact Complex.isDiscStarlike_of_tsum_le one_pos hna hsum htsum

/-- Concrete non-vacuity witness for `cor2eq1` at `a = 1 / 2`, `b = 2`, `c = 3`, `β = 19 / 20`,
and `f = id`. -/
theorem cor2eq1_witness :
    (1 / 2 : ℂ) ≠ 0 ∧ ‖(1 / 2 : ℂ)‖ < 2 ∧ ‖(1 / 2 : ℂ)‖ ≠ 1 ∧ (2 : ℝ) ≠ 1 ∧ (3 : ℝ) ≠ 1 ∧
      (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧ ‖(1 / 2 : ℂ)‖ - 1 < 2 ∧ ‖(1 / 2 : ℂ)‖ - 1 < 3 ∧
      (2 : ℝ) ≠ 3 ∧ (19 / 20 : ℝ) < 1 ∧
      ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
        (Real.Gamma 2 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 2) -
          Real.Gamma 3 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3)) = 8 / 5 ∧
      ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
        (Real.Gamma 2 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 2) -
          Real.Gamma 3 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3)) ≤
        1 + 1 / (2 * (1 - (19 / 20 : ℝ))) ∧
      Complex.IsRotatedBoundedTurning (19 / 20) id ∧
      Complex.IsDiscStarlike 1 (clausenOp (1 / 2) 2 3 id) := by
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hlhs :
      ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
        (Real.Gamma 2 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 2) -
          Real.Gamma 3 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3)) = 8 / 5 := by
    have h := lhs_thm2eq001_half_two_three
    rwa [div_self (by norm_num : (2 - 1 : ℝ) ≠ 0), div_self (by norm_num : (3 - 1 : ℝ) ≠ 0),
      one_mul, one_mul] at h
  have hid : Complex.IsRotatedBoundedTurning (19 / 20) id :=
    Complex.isRotatedBoundedTurning_id (by norm_num)
  exact ⟨by norm_num, by rw [hnorm]; norm_num, by rw [hnorm]; norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by rw [hnorm]; norm_num, by rw [hnorm]; norm_num, by norm_num,
    by norm_num, hlhs, by rw [hlhs]; norm_num, hid, by
    simpa using cor2eq1 (a := (1 / 2 : ℂ)) (b := 2) (c := 3) (β := 19 / 20)
      (by rw [hnorm]; norm_num) (by rw [hnorm]; norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [hlhs]; norm_num) id hid⟩

/-- Counterexample refuting the unrepaired `lam = 1` corollary without `‖a‖ < 2`, witnessed at
`a = 5 / 2`, `b = 3`, `c = 4`, `β = 0`, and `f = Complex.rotatedBoundedTurningExtremal 0`. -/
theorem cor2eq1_counterexample :
    ¬ (∀ (a : ℂ) (b c β : ℝ), a ≠ 0 → 0 < b → 0 < c → ‖a‖ ≠ 1 → b ≠ 1 → c ≠ 1 →
        ‖a‖ - 1 < b → ‖a‖ - 1 < c → b ≠ c → β < 1 →
        (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          (Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤ 1 + 1 / (2 * (1 - β)) →
        ∀ f : ℂ → ℂ, Complex.IsRotatedBoundedTurning β f →
          Complex.IsDiscStarlike 1 (clausenOp a (b : ℂ) (c : ℂ) f)) := by
  intro h
  have hnorm : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by simp
  have hlhs :
      ((3 : ℝ) * 4 / (4 - 3)) * Real.Gamma (1 - ‖(5 / 2 : ℂ)‖) *
        (Real.Gamma 3 / Real.Gamma (1 - ‖(5 / 2 : ℂ)‖ + 3) -
          Real.Gamma 4 / Real.Gamma (1 - ‖(5 / 2 : ℂ)‖ + 4)) = -64 := by
    have h := lhs_thm2eq001_five_halves
    rwa [div_self (by norm_num : (3 - 1 : ℝ) ≠ 0), div_self (by norm_num : (4 - 1 : ℝ) ≠ 0),
      one_mul, one_mul] at h
  have hbt : Complex.IsRotatedBoundedTurning 0 (Complex.rotatedBoundedTurningExtremal 0) :=
    Complex.isRotatedBoundedTurning_logOneSub (by norm_num)
  have hstar := h (5 / 2) 3 4 0 (by norm_num) (by norm_num) (by norm_num)
    (by rw [hnorm]; norm_num) (by norm_num) (by norm_num) (by rw [hnorm]; norm_num)
    (by rw [hnorm]; norm_num) (by norm_num) (by norm_num) (by rw [hlhs]; norm_num)
    (Complex.rotatedBoundedTurningExtremal 0) hbt
  have hle := hstar.norm_taylorCoeffZero_two_le
  rw [taylorCoeffZero_clausenOp_two (5 / 2)
    (ofReal_add_one_add_nat_ne_zero (by norm_num : (0 : ℝ) < 3))
    (ofReal_add_one_add_nat_ne_zero (by norm_num : (0 : ℝ) < 4))
    hbt.isNormalizedAnalytic.differentiableOn] at hle
  rw [norm_mul, Complex.norm_taylorCoeffZero_rotatedBoundedTurningExtremal (by norm_num)
    (by norm_num : 2 ≤ 2)] at hle
  have hc2 : (5 / 2 : ℂ) * ((3 : ℝ) : ℂ) * ((4 : ℝ) : ℂ) /
      ((((3 : ℝ) : ℂ) + 1) * (((4 : ℝ) : ℂ) + 1)) = ((3 / 2 : ℝ) : ℂ) := by norm_num
  rw [hc2, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hle
  norm_num at hle

/-! ### Refutation of the `Complex.IsSchlicht` to `Complex.IsDiscStarlike` mapping claim -/

private lemma lhs_thm3eq0_half :
    ((3 : ℝ) * 4 / (4 - 3)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
      ((1 - 3) * (1 / 2 - 3) * Real.Gamma 3 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3) -
        (1 - 4) * (1 / 2 - 4) * Real.Gamma 4 /
          Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 4)) = -256 / 5 := by
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hr3 : Real.Gamma (1 / 2) * Real.Gamma 3 / Real.Gamma (7 / 2) = 16 / 15 :=
    gamma_ratio_eq half_add_nat_ne_zero 2 (by norm_num) (by norm_num)
      (by simp [ascPochhammer_succ_eval, Nat.factorial]; norm_num)
  have hr4 : Real.Gamma (1 / 2) * Real.Gamma 4 / Real.Gamma (9 / 2) = 32 / 35 :=
    gamma_ratio_eq half_add_nat_ne_zero 3 (by norm_num) (by norm_num)
      (by simp [ascPochhammer_succ_eval, Nat.factorial]; norm_num)
  rw [hnorm, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    show (1 / 2 + 3 : ℝ) = 7 / 2 by norm_num, show (1 / 2 + 4 : ℝ) = 9 / 2 by norm_num]
  calc ((3 : ℝ) * 4 / (4 - 3)) * Real.Gamma (1 / 2) *
        ((1 - 3) * (1 / 2 - 3) * Real.Gamma 3 / Real.Gamma (7 / 2) -
          (1 - 4) * (1 / 2 - 4) * Real.Gamma 4 / Real.Gamma (9 / 2))
      = 12 * (5 * (Real.Gamma (1 / 2) * Real.Gamma 3 / Real.Gamma (7 / 2)) -
          (21 / 2) * (Real.Gamma (1 / 2) * Real.Gamma 4 / Real.Gamma (9 / 2))) := by ring
    _ = -256 / 5 := by rw [hr3, hr4]; norm_num

/-- Disproof of the source paper's `Complex.IsSchlicht`-to-`Complex.IsDiscStarlike` mapping claim
for `clausenOp`, witnessed at `a = 1 / 2`, `b = 3`, `c = 4`, `lam = 1 / 2`, and
`f = Complex.koebeFun`. -/
theorem thm3eq0_disproof :
    ¬ (∀ (a : ℂ) (b c lam : ℝ), a ≠ 0 → 0 < b → 0 < c → ‖a‖ - 1 < b → ‖a‖ - 1 < c → b ≠ c →
        0 < lam → lam ≤ 1 →
        (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((1 - b) * (lam - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (1 - c) * (lam - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤ 2 * lam →
        ∀ f : ℂ → ℂ, Complex.IsSchlicht f →
          Complex.IsDiscStarlike lam (clausenOp a (b : ℂ) (c : ℂ) f)) := by
  intro h
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hstar := h (1 / 2) 3 4 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hnorm]; norm_num) (by rw [hnorm]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [lhs_thm3eq0_half]; norm_num) Complex.koebeFun Complex.isSchlicht_koebeFun
  have hle := hstar.norm_taylorCoeffZero_two_le
  rw [taylorCoeffZero_clausenOp_two (1 / 2)
    (ofReal_add_one_add_nat_ne_zero (by norm_num : (0 : ℝ) < 3))
    (ofReal_add_one_add_nat_ne_zero (by norm_num : (0 : ℝ) < 4))
    Complex.isSchlicht_koebeFun.differentiableOn, taylorCoeffZero_koebeFun_two] at hle
  have hc2 : (1 / 2 : ℂ) * ((3 : ℝ) : ℂ) * ((4 : ℝ) : ℂ) /
      ((((3 : ℝ) : ℂ) + 1) * (((4 : ℝ) : ℂ) + 1)) * 2 = ((3 / 5 : ℝ) : ℂ) := by norm_num
  rw [hc2, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hle
  norm_num at hle

/-- Non-vacuity witness showing that all standing and local hypotheses of `thm3eq0_disproof` are
jointly inhabited at `a = 1 / 2`, `b = 3`, `c = 4`, `lam = 1 / 2`, and `f = Complex.koebeFun`. -/
theorem thm3eq0_hypotheses_nonvacuous :
    ∃ (a : ℂ) (b c lam : ℝ) (f : ℂ → ℂ),
      a ≠ 0 ∧ 0 < b ∧ 0 < c ∧ ‖a‖ - 1 < b ∧ ‖a‖ - 1 < c ∧ b ≠ c ∧ 0 < lam ∧ lam ≤ 1 ∧
        (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((1 - b) * (lam - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (1 - c) * (lam - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤ 2 * lam ∧
        Complex.IsSchlicht f := by
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  refine ⟨1 / 2, 3, 4, 1 / 2, Complex.koebeFun, by norm_num, by norm_num, by norm_num,
    by rw [hnorm]; norm_num, by rw [hnorm]; norm_num, by norm_num, by norm_num, by norm_num,
    by rw [lhs_thm3eq0_half]; norm_num, Complex.isSchlicht_koebeFun⟩

end Papers.arxiv_1912_11821
