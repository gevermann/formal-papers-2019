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
# Convexity Results for `arXiv:1912.11821v1`

This module formalizes the disc-convexity theorems, witnesses, counterexamples, and
refutations for the shifted Clausen kernel `clausenShifted` and the Hadamard-product operator
`clausenOp` from Section 4 (`main.tex` lines 442–491) of
Chandrasekran and Prabhakaran (`arXiv:1912.11821v1`):

- `thm10eq1_disproof` and `thm10eq1_hypotheses_nonvacuous`: standard-axiom refutation of the
  literal kernel disc-convexity criterion together with a joint
  non-vacuity witness for all standing and local hypotheses;
- `thm11eq0` (repaired with `‖a‖ < 1`, `0 < b`, `0 < c`, `b ≠ c`, `0 < lam`, `β < 1`),
  `thm11eq0_witness`, and `thm11eq0_counterexample`: sharp sufficient condition mapping
  `Complex.IsRotatedBoundedTurning β` into `Complex.IsDiscConvex lam` via `clausenOp`,
  paired with a positive witness and a counterexample showing `‖a‖ - 1 < b, c` does not
  suffice when `‖a‖ ≥ 1`;
- `thm12eq0_disproof` and `thm12eq0_hypotheses_nonvacuous`: standard-axiom refutation of the
  literal mapping claim from `Complex.IsSchlicht` into `Complex.IsDiscConvex lam` together with
  a joint non-vacuity witness for all standing and local
  hypotheses.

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

private lemma neg_half_add_nat_ne_zero (n : ℕ) : (-1 / 2 : ℝ) + n ≠ 0 := by
  intro h
  have hnat : (2 : ℝ) * (n : ℝ) = 1 := by linarith
  exact absurd (by exact_mod_cast hnat : 2 * n = 1) (by omega)

private lemma gamma_ratio_eq {x b y r : ℝ} (hx : ∀ n : ℕ, x + n ≠ 0) (m : ℕ)
    (hb : b = ((m + 1 : ℕ) : ℝ)) (hy : y = x + ((m + 1 : ℕ) : ℝ))
    (hr : (m.factorial : ℝ) / (ascPochhammer ℝ (m + 1)).eval x = r) :
    Real.Gamma x * Real.Gamma b / Real.Gamma y = r := by
  subst hb hy
  exact (real_gamma_mul_gamma_succ_div hx m).trans hr

private lemma lhs_thm10eq1_half :
    ((3 : ℝ) * 4 / (4 - 3)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
      ((1 - 3) * (1 / 2 - 3) * Real.Gamma 3 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3) -
        (1 - 3) * (1 / 2 - 4) * Real.Gamma 4 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 4)) =
      -64 / 5 := by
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
          (1 - 3) * (1 / 2 - 4) * Real.Gamma 4 / Real.Gamma (9 / 2))
      = 12 * (5 * (Real.Gamma (1 / 2) * Real.Gamma 3 / Real.Gamma (7 / 2)) -
          7 * (Real.Gamma (1 / 2) * Real.Gamma 4 / Real.Gamma (9 / 2))) := by ring
    _ = -64 / 5 := by rw [hr3, hr4]; norm_num

private lemma lhs_thm11eq0_half_two_three :
    ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
      ((1 - 2) * Real.Gamma 2 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 2) -
        (1 - 3) * Real.Gamma 3 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3)) = 24 / 5 := by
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
        ((1 - 2) * Real.Gamma 2 / Real.Gamma (5 / 2) -
          (1 - 3) * Real.Gamma 3 / Real.Gamma (7 / 2))
      = 6 * ((-1) * (Real.Gamma (1 / 2) * Real.Gamma 2 / Real.Gamma (5 / 2)) -
          (-2) * (Real.Gamma (1 / 2) * Real.Gamma 3 / Real.Gamma (7 / 2))) := by ring
    _ = 24 / 5 := by rw [hr2, hr3]; norm_num

private lemma lhs_thm11eq0_three_halves :
    ((3 : ℝ) * 4 / (4 - 3)) * Real.Gamma (1 - ‖(3 / 2 : ℂ)‖) *
      ((1 - 3) * Real.Gamma 3 / Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 3) -
        (1 - 4) * Real.Gamma 4 / Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 4)) = -512 / 5 := by
  have hnorm : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by simp
  have hr3 : Real.Gamma (-1 / 2) * Real.Gamma 3 / Real.Gamma (5 / 2) = -16 / 3 :=
    gamma_ratio_eq neg_half_add_nat_ne_zero 2 (by norm_num) (by norm_num)
      (by simp [ascPochhammer_succ_eval, Nat.factorial]; norm_num)
  have hr4 : Real.Gamma (-1 / 2) * Real.Gamma 4 / Real.Gamma (7 / 2) = -32 / 5 :=
    gamma_ratio_eq neg_half_add_nat_ne_zero 3 (by norm_num) (by norm_num)
      (by simp [ascPochhammer_succ_eval, Nat.factorial]; norm_num)
  rw [hnorm, show (1 - 3 / 2 : ℝ) = -1 / 2 by norm_num,
    show (-1 / 2 + 3 : ℝ) = 5 / 2 by norm_num, show (-1 / 2 + 4 : ℝ) = 7 / 2 by norm_num]
  calc ((3 : ℝ) * 4 / (4 - 3)) * Real.Gamma (-1 / 2) *
        ((1 - 3) * Real.Gamma 3 / Real.Gamma (5 / 2) -
          (1 - 4) * Real.Gamma 4 / Real.Gamma (7 / 2))
      = 12 * ((-2) * (Real.Gamma (-1 / 2) * Real.Gamma 3 / Real.Gamma (5 / 2)) -
          (-3) * (Real.Gamma (-1 / 2) * Real.Gamma 4 / Real.Gamma (7 / 2))) := by ring
    _ = -512 / 5 := by rw [hr3, hr4]; norm_num

private lemma lhs_thm12eq0_three_halves :
    ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(3 / 2 : ℂ)‖) *
      ((2 ^ 2 - 2 - 2 ^ 3 + (1 / 2 : ℝ) * (1 - 2) ^ 2) * Real.Gamma 2 /
          Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 2) -
        (3 ^ 2 - 3 - 3 ^ 3 + (1 / 2 : ℝ) * (1 - 3) ^ 2) * Real.Gamma 3 /
          Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 3)) = -476 := by
  have hnorm : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by simp
  have hr2 : Real.Gamma (-1 / 2) * Real.Gamma 2 / Real.Gamma (3 / 2) = -4 :=
    gamma_ratio_eq neg_half_add_nat_ne_zero 1 (by norm_num) (by norm_num)
      (by simp [ascPochhammer_succ_eval, Nat.factorial]; norm_num)
  have hr3 : Real.Gamma (-1 / 2) * Real.Gamma 3 / Real.Gamma (5 / 2) = -16 / 3 :=
    gamma_ratio_eq neg_half_add_nat_ne_zero 2 (by norm_num) (by norm_num)
      (by simp [ascPochhammer_succ_eval, Nat.factorial]; norm_num)
  rw [hnorm, show (1 - 3 / 2 : ℝ) = -1 / 2 by norm_num,
    show (-1 / 2 + 2 : ℝ) = 3 / 2 by norm_num, show (-1 / 2 + 3 : ℝ) = 5 / 2 by norm_num]
  calc ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (-1 / 2) *
        ((2 ^ 2 - 2 - 2 ^ 3 + (1 / 2 : ℝ) * (1 - 2) ^ 2) * Real.Gamma 2 / Real.Gamma (3 / 2) -
          (3 ^ 2 - 3 - 3 ^ 3 + (1 / 2 : ℝ) * (1 - 3) ^ 2) * Real.Gamma 3 /
            Real.Gamma (5 / 2))
      = 6 * ((-11 / 2) * (Real.Gamma (-1 / 2) * Real.Gamma 2 / Real.Gamma (3 / 2)) -
          (-19) * (Real.Gamma (-1 / 2) * Real.Gamma 3 / Real.Gamma (5 / 2))) := by ring
    _ = -476 := by rw [hr2, hr3]; norm_num

/-! ### Refutation of the shifted Clausen kernel convexity claim -/

/-- Disproof of the source paper's Gamma-ratio sufficient condition for `clausenShifted` to
belong to `Complex.IsDiscConvex`, witnessed at `a = 1 / 2`, `b = 3`, `c = 4`, and
`lam = 1 / 2`. -/
theorem thm10eq1_disproof :
    ¬ (∀ (a : ℂ) (b c lam : ℝ), a ≠ 0 → 0 < b → 0 < c → ‖a‖ - 1 < b → ‖a‖ - 1 < c → b ≠ c →
        0 < lam → lam ≤ 1 →
        (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((1 - b) * (lam - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (1 - b) * (lam - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤ 2 * lam →
        Complex.IsDiscConvex lam (clausenShifted a (b : ℂ) (c : ℂ))) := by
  intro h
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hconv := h (1 / 2) 3 4 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hnorm]; norm_num) (by rw [hnorm]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [lhs_thm10eq1_half]; norm_num)
  have hle := hconv.norm_taylorCoeffZero_two_le
  rw [taylorCoeffZero_clausenShifted_two (1 / 2)
    (ofReal_add_one_add_nat_ne_zero (by norm_num : (0 : ℝ) < 3))
    (ofReal_add_one_add_nat_ne_zero (by norm_num : (0 : ℝ) < 4))] at hle
  have hc2 : (1 / 2 : ℂ) * ((3 : ℝ) : ℂ) * ((4 : ℝ) : ℂ) /
      ((((3 : ℝ) : ℂ) + 1) * (((4 : ℝ) : ℂ) + 1)) = ((3 / 10 : ℝ) : ℂ) := by norm_num
  rw [hc2, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hle
  norm_num at hle

/-- Non-vacuity witness showing that all standing and local hypotheses of the kernel convexity
refutation are jointly inhabited at `a = 1 / 2`, `b = 3`, `c = 4`, and `lam = 1 / 2`. -/
theorem thm10eq1_hypotheses_nonvacuous :
    ∃ (a : ℂ) (b c lam : ℝ),
      a ≠ 0 ∧ 0 < b ∧ 0 < c ∧ ‖a‖ - 1 < b ∧ ‖a‖ - 1 < c ∧ b ≠ c ∧ 0 < lam ∧ lam ≤ 1 ∧
        (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((1 - b) * (lam - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (1 - b) * (lam - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤ 2 * lam := by
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  exact ⟨1 / 2, 3, 4, 1 / 2, by norm_num, by norm_num, by norm_num,
    by rw [hnorm]; norm_num, by rw [hnorm]; norm_num, by norm_num, by norm_num, by norm_num,
    by rw [lhs_thm10eq1_half]; norm_num⟩

/-! ### Convexity of `clausenOp` on rotated bounded turning functions -/

/-- Repaired sufficient condition for `clausenOp a (b : ℂ) (c : ℂ)` to map
`Complex.IsRotatedBoundedTurning β` into `Complex.IsDiscConvex lam`, requiring `‖a‖ < 1`,
`0 < b`, `0 < c`, `b ≠ c`, `0 < lam`, and `β < 1`. -/
theorem thm11eq0 {a : ℂ} {b c lam β : ℝ} (ha : ‖a‖ < 1) (hb : 0 < b) (hc : 0 < c)
    (hbc : b ≠ c) (hlam : 0 < lam) (hβ : β < 1)
    (hle : (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        ((lam - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          (lam - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤
      lam * (1 / (2 * (1 - β)) + 1)) :
    ∀ f : ℂ → ℂ, Complex.IsRotatedBoundedTurning β f →
      Complex.IsDiscConvex lam (clausenOp a (b : ℂ) (c : ℂ) f) := by
  intro f hf
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hna : Complex.IsNormalizedAnalytic (clausenOp a (b : ℂ) (c : ℂ) f) :=
    isNormalizedAnalytic_clausenOp a (ofReal_add_one_add_nat_ne_zero hb)
      (ofReal_add_one_add_nat_ne_zero hc) hf.isNormalizedAnalytic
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
      HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * clausenTermReal ‖a‖ b c n +
          (lam - 1) * clausenTermReal ‖a‖ b c n)
        ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((lam - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (lam - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c))) := by
    have hadd := hs1.add (hs0.mul_left (lam - 1))
    rwa [hsum_val] at hadd
  have htail := hasSum_tail_one_of_hasSum hcomb
  rw [Nat.cast_zero, zero_add, clausenTermReal_zero, one_mul, mul_one,
    show (1 : ℝ) + (lam - 1) = lam by ring] at htail
  have hscaled := htail.mul_left (2 * (1 - β))
  have hbound_sum :
      2 * (1 - β) * ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        ((lam - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          (lam - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) - lam) ≤ lam := by
    have hdiff :
        (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((lam - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (lam - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) - lam ≤
        lam / (2 * (1 - β)) := by
      have : lam * (1 / (2 * (1 - β)) + 1) - lam = lam / (2 * (1 - β)) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by field_simp)
  have hle_term : ∀ n : ℕ,
      ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1 + lam) *
        ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖ ≤
      2 * (1 - β) * ((((n + 1 : ℕ) : ℝ) + 1) * clausenTermReal ‖a‖ b c (n + 1) +
        (lam - 1) * clausenTermReal ‖a‖ b c (n + 1)) := fun n ↦ by
    have htc := norm_taylorCoeffZero_clausenOp_succ_le a hb hc
      hf.isNormalizedAnalytic.differentiableOn (n + 1)
    have hcoeff := hf.norm_taylorCoeffZero_le (by omega : 2 ≤ n + 2)
    have hcn := clausenTermReal_nonneg (norm_nonneg a) hb hc (n + 1)
    have hmul :
        ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1 + lam) *
          ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖ ≤
        ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1 + lam) * (clausenTermReal ‖a‖ b c (n + 1) *
          (2 * (1 - β) / ((n + 2 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (htc.trans (mul_le_mul_of_nonneg_left hcoeff hcn)) (by positivity)
    refine hmul.trans_eq ?_
    have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hsum :
      Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1 + lam) *
        ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_term hscaled.summable
  have htsum :
      (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1 + lam) *
        ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖) ≤ lam :=
    (hsum.tsum_le_tsum hle_term hscaled.summable).trans
      (by rw [hscaled.tsum_eq]; exact hbound_sum)
  exact Complex.isDiscConvex_of_tsum_le hlam hna hsum htsum

/-- Concrete non-vacuity witness for the repaired rotated bounded turning convexity theorem at
`a = 1 / 2`, `b = 2`, `c = 3`, `lam = 1`, `β = 19 / 20`, and `f = id`. -/
theorem thm11eq0_witness :
    (1 / 2 : ℂ) ≠ 0 ∧ ‖(1 / 2 : ℂ)‖ < 1 ∧ ‖(1 / 2 : ℂ)‖ ≠ 1 ∧ (2 : ℝ) ≠ 1 ∧ (3 : ℝ) ≠ 1 ∧
      (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧ ‖(1 / 2 : ℂ)‖ - 1 < 2 ∧ ‖(1 / 2 : ℂ)‖ - 1 < 3 ∧
      (2 : ℝ) ≠ 3 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 19 / 20 ∧ (19 / 20 : ℝ) < 1 ∧
      ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
        ((1 - 2) * Real.Gamma 2 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 2) -
          (1 - 3) * Real.Gamma 3 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3)) = 24 / 5 ∧
      ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
        ((1 - 2) * Real.Gamma 2 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 2) -
          (1 - 3) * Real.Gamma 3 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3)) ≤
        (1 : ℝ) * (1 / (2 * (1 - (19 / 20 : ℝ))) + 1) ∧
      Complex.IsRotatedBoundedTurning (19 / 20) id ∧
      Complex.IsDiscConvex 1 (clausenOp (1 / 2) 2 3 id) := by
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hlhs := lhs_thm11eq0_half_two_three
  have hid : Complex.IsRotatedBoundedTurning (19 / 20) id :=
    Complex.isRotatedBoundedTurning_id (by norm_num)
  exact ⟨by norm_num, by rw [hnorm]; norm_num, by rw [hnorm]; norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by rw [hnorm]; norm_num, by rw [hnorm]; norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hlhs, by rw [hlhs]; norm_num, hid, by
    simpa using thm11eq0 (a := (1 / 2 : ℂ)) (b := 2) (c := 3) (lam := 1) (β := 19 / 20)
      (by rw [hnorm]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hlhs]; norm_num) id hid⟩

/-- Counterexample refuting the unrepaired rotated bounded turning convexity claim for
`clausenOp` without `‖a‖ < 1`, witnessed at `a = 3 / 2`, `b = 3`, `c = 4`, `lam = 1`, `β = 0`,
and `f = Complex.rotatedBoundedTurningExtremal 0`. -/
theorem thm11eq0_counterexample :
    ¬ (∀ (a : ℂ) (b c lam β : ℝ), a ≠ 0 → 0 < b → 0 < c → ‖a‖ ≠ 1 → b ≠ 1 → c ≠ 1 →
        ‖a‖ - 1 < b → ‖a‖ - 1 < c → b ≠ c → 0 < lam → lam ≤ 1 → 0 ≤ β → β < 1 →
        (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((lam - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (lam - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤
          lam * (1 / (2 * (1 - β)) + 1) →
        ∀ f : ℂ → ℂ, Complex.IsRotatedBoundedTurning β f →
          Complex.IsDiscConvex lam (clausenOp a (b : ℂ) (c : ℂ) f)) := by
  intro h
  have hnorm : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by simp
  have hbt : Complex.IsRotatedBoundedTurning 0 (Complex.rotatedBoundedTurningExtremal 0) :=
    Complex.isRotatedBoundedTurning_logOneSub (by norm_num)
  have hconv := h (3 / 2) 3 4 1 0 (by norm_num) (by norm_num) (by norm_num)
    (by rw [hnorm]; norm_num) (by norm_num) (by norm_num) (by rw [hnorm]; norm_num)
    (by rw [hnorm]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [lhs_thm11eq0_three_halves]; norm_num)
    (Complex.rotatedBoundedTurningExtremal 0) hbt
  have hle := hconv.norm_taylorCoeffZero_two_le
  rw [taylorCoeffZero_clausenOp_two (3 / 2)
    (ofReal_add_one_add_nat_ne_zero (by norm_num : (0 : ℝ) < 3))
    (ofReal_add_one_add_nat_ne_zero (by norm_num : (0 : ℝ) < 4))
    hbt.isNormalizedAnalytic.differentiableOn] at hle
  rw [norm_mul, Complex.norm_taylorCoeffZero_rotatedBoundedTurningExtremal (by norm_num)
    (by norm_num : 2 ≤ 2)] at hle
  have hc2 : (3 / 2 : ℂ) * ((3 : ℝ) : ℂ) * ((4 : ℝ) : ℂ) /
      ((((3 : ℝ) : ℂ) + 1) * (((4 : ℝ) : ℂ) + 1)) = ((9 / 10 : ℝ) : ℂ) := by norm_num
  rw [hc2, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hle
  norm_num at hle

/-! ### Refutation of the `Complex.IsSchlicht` to `Complex.IsDiscConvex` mapping claim -/

/-- Disproof of the source paper's mapping claim from `Complex.IsSchlicht` into
`Complex.IsDiscConvex` for `clausenOp`, witnessed at `a = 3 / 2`, `b = 2`, `c = 3`, `lam = 1 / 2`,
and `f = Complex.koebeFun`. -/
theorem thm12eq0_disproof :
    ¬ (∀ (a : ℂ) (b c lam : ℝ), a ≠ 0 → 0 < b → 0 < c → ‖a‖ - 1 < b → ‖a‖ - 1 < c → b ≠ c →
        0 < lam → lam ≤ 1 →
        (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((b ^ 2 - b - b ^ 3 + lam * (1 - b) ^ 2) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (c ^ 2 - c - c ^ 3 + lam * (1 - c) ^ 2) * Real.Gamma c /
              Real.Gamma (1 - ‖a‖ + c)) ≤ 2 * lam →
        ∀ f : ℂ → ℂ, Complex.IsSchlicht f →
          Complex.IsDiscConvex lam (clausenOp a (b : ℂ) (c : ℂ) f)) := by
  intro h
  have hnorm : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by simp
  have hconv := h (3 / 2) 2 3 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hnorm]; norm_num) (by rw [hnorm]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [lhs_thm12eq0_three_halves]; norm_num) Complex.koebeFun Complex.isSchlicht_koebeFun
  have hle := hconv.norm_taylorCoeffZero_two_le
  rw [taylorCoeffZero_clausenOp_two (3 / 2)
    (ofReal_add_one_add_nat_ne_zero (by norm_num : (0 : ℝ) < 2))
    (ofReal_add_one_add_nat_ne_zero (by norm_num : (0 : ℝ) < 3))
    Complex.isSchlicht_koebeFun.differentiableOn, taylorCoeffZero_koebeFun_two] at hle
  have hc2 : (3 / 2 : ℂ) * ((2 : ℝ) : ℂ) * ((3 : ℝ) : ℂ) /
      ((((2 : ℝ) : ℂ) + 1) * (((3 : ℝ) : ℂ) + 1)) * 2 = ((3 / 2 : ℝ) : ℂ) := by norm_num
  rw [hc2, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hle
  norm_num at hle

/-- Non-vacuity witness showing that all standing and local hypotheses of the univalent
convexity refutation are jointly inhabited at `a = 3 / 2`, `b = 2`, `c = 3`, `lam = 1 / 2`,
and `f = Complex.koebeFun`. -/
theorem thm12eq0_hypotheses_nonvacuous :
    ∃ (a : ℂ) (b c lam : ℝ) (f : ℂ → ℂ),
      a ≠ 0 ∧ 0 < b ∧ 0 < c ∧ ‖a‖ - 1 < b ∧ ‖a‖ - 1 < c ∧ b ≠ c ∧ 0 < lam ∧ lam ≤ 1 ∧
        (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((b ^ 2 - b - b ^ 3 + lam * (1 - b) ^ 2) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (c ^ 2 - c - c ^ 3 + lam * (1 - c) ^ 2) * Real.Gamma c /
              Real.Gamma (1 - ‖a‖ + c)) ≤ 2 * lam ∧
        Complex.IsSchlicht f := by
  have hnorm : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by simp
  exact ⟨3 / 2, 2, 3, 1 / 2, Complex.koebeFun, by norm_num, by norm_num, by norm_num,
    by rw [hnorm]; norm_num, by rw [hnorm]; norm_num, by norm_num, by norm_num, by norm_num,
    by rw [lhs_thm12eq0_three_halves]; norm_num, Complex.isSchlicht_koebeFun⟩

end Papers.arxiv_1912_11821
