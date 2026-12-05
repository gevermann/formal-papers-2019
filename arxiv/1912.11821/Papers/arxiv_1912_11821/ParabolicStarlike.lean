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
# Inclusion Properties in the Parabolic Starlike Class for `arXiv:1912.11821v1`

This module formalizes Section 5 of Chandrasekran and Prabhakaran (`arXiv:1912.11821v1`),
concerning inclusion of `clausenShifted` and `clausenOp` in Rønning's class
`Complex.IsParabolicStarlike` ($\mathcal{S}_p$):

1. `thm4eq0`: repaired sufficient condition (`‖a‖ < 1`, `0 < b`, `0 < c`, `b ≠ c`) for
   `clausenShifted a (b : ℂ) (c : ℂ)` to belong to `Complex.IsParabolicStarlike`, paired with
   the sharp boundary witness `thm4eq0_witness` and the counterexample `thm4eq0_counterexample`
   showing that the original `‖a‖ - 1 < b, c` hypotheses do not suffice when `‖a‖ ≥ 1`.
2. `thm5eq0`: repaired mapping theorem (`‖a‖ < 2`, `‖a‖ ≠ 1`, `0 < b, c`, `b, c ≠ 1`,
   `b ≠ c`, `β < 1`) sending `Complex.IsRotatedBoundedTurning β` into
   `Complex.IsParabolicStarlike` via `clausenOp`, paired with the positive witness
   `thm5eq0_witness` and the counterexample `thm5eq0_counterexample` when `‖a‖ ≥ 2`.
3. `thm6eq0_disproof` and `thm6eq0_hypotheses_nonvacuous`: standard-axioms refutation showing that
   the literal condition does not force `clausenOp a (b : ℂ) (c : ℂ)` to map
   `Complex.IsSchlicht` into `Complex.IsParabolicStarlike` even when `0 < ‖a‖ < 1` and
   `0 < b, c`, together with a joint non-vacuity witness for all standing and local hypotheses.

## Source correspondence

In `main.tex` (Section 5, lines 541–594):
- : `thm4eq0`, `thm4eq0_witness`, `thm4eq0_counterexample`.
- : `thm5eq0`, `thm5eq0_witness`, `thm5eq0_counterexample`.
- : `thm6eq0_hypotheses_nonvacuous`, `thm6eq0_disproof`.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Metric Set Topology PaperLib

namespace Papers.arxiv_1912_11821

/-! ### Private arithmetic and Gamma-evaluation helpers -/

private lemma ofReal_add_one_add_nat_ne_zero_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (x : ℂ) + 1 + n ≠ 0 := by
  have hpos : 0 < x + 1 + (n : ℝ) := by positivity
  exact_mod_cast hpos.ne'

private lemma two_mul_add_two_sub_one_cast (n : ℕ) :
    ((2 * (n + 2) - 1 : ℕ) : ℝ) = 2 * (((n + 1 : ℕ) : ℝ) + 1) - 1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * (n + 2))]
  push_cast
  ring

private lemma two_mul_add_two_sub_one_div (n : ℕ) :
    ((2 * (n + 2) - 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) = 2 - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
  rw [two_mul_add_two_sub_one_cast,
    show ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
  have hne : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]

private lemma div_two_add_nat_ne_zero (k : ℤ) (hk : k % 2 ≠ 0) (n : ℕ) :
    (k : ℝ) / 2 + n ≠ 0 := by
  intro h
  have h2 : (2 : ℤ) * (n : ℤ) = -k := by
    exact_mod_cast (by linarith : (2 : ℝ) * (n : ℝ) = -(k : ℝ))
  omega

private lemma norm_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx]

/-! ### Parabolic starlikeness of `clausenShifted` (`thm4eq0`) -/

/-- Repaired sufficiency criterion for `clausenShifted a (b : ℂ) (c : ℂ)`: for `‖a‖ < 1`,
`0 < b`, `0 < c`, and `b ≠ c`, the Gamma-ratio bound implies
`Complex.IsParabolicStarlike (clausenShifted a (b : ℂ) (c : ℂ))`. -/
theorem thm4eq0 {a : ℂ} {b c : ℝ} (ha : ‖a‖ < 1) (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c)
    (hle :
      (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        ((1 - 2 * b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          (1 - 2 * c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤ 2) :
    Complex.IsParabolicStarlike (clausenShifted a (b : ℂ) (c : ℂ)) := by
  have hfA : Complex.IsNormalizedAnalytic (clausenShifted a (b : ℂ) (c : ℂ)) :=
    isNormalizedAnalytic_clausenShifted a
      (ofReal_add_one_add_nat_ne_zero_of_pos hb) (ofReal_add_one_add_nat_ne_zero_of_pos hc)
  let g : ℕ → ℝ := fun m ↦
    2 * (((m : ℝ) + 1) * clausenTermReal ‖a‖ b c m) - clausenTermReal ‖a‖ b c m
  have hg0 : g 0 = 1 := by
    simp only [g, Nat.cast_zero, zero_add, one_mul, clausenTermReal_zero]
    norm_num
  have h1 := hasSum_succ_mul_clausenTermReal ha hb hc hbc
  have h2 := hasSum_clausenTermReal (by linarith : ‖a‖ < 2) (by linarith : ‖a‖ ≠ 1) hb hc hbc
  have hg_sum :
      HasSum g
        ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((1 - 2 * b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (1 - 2 * c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c))) := by
    have hs := (h1.mul_left 2).sub h2
    have hid :
        2 * ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((1 - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (1 - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c))) -
          (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
            (Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
              Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) =
          (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
            ((1 - 2 * b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
              (1 - 2 * c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) := by
      simp only [mul_div_assoc]
      ring
    rwa [hid] at hs
  have htail := hasSum_tail_one_of_hasSum hg_sum
  rw [hg0] at htail
  have hle_term : ∀ n : ℕ,
      ((2 * (n + 2) - 1 : ℕ) : ℝ) *
        ‖Complex.taylorCoeffZero (clausenShifted a (b : ℂ) (c : ℂ)) (n + 2)‖ ≤ g (n + 1) :=
    fun n ↦ by
      have hcoeff :
          ‖Complex.taylorCoeffZero (clausenShifted a (b : ℂ) (c : ℂ)) (n + 2)‖ ≤
            clausenTermReal ‖a‖ b c (n + 1) :=
        norm_taylorCoeffZero_clausenShifted_succ_le a hb hc (n + 1)
      have hgn : g (n + 1) = ((2 * (n + 2) - 1 : ℕ) : ℝ) * clausenTermReal ‖a‖ b c (n + 1) := by
        dsimp only [g]
        rw [two_mul_add_two_sub_one_cast]
        ring
      rw [hgn]
      gcongr
  have hsum : Summable (fun n : ℕ ↦
      ((2 * (n + 2) - 1 : ℕ) : ℝ) *
        ‖Complex.taylorCoeffZero (clausenShifted a (b : ℂ) (c : ℂ)) (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_term htail.summable
  have hle_tsum :
      (∑' n : ℕ, ((2 * (n + 2) - 1 : ℕ) : ℝ) *
        ‖Complex.taylorCoeffZero (clausenShifted a (b : ℂ) (c : ℂ)) (n + 2)‖) ≤ 1 := by
    have hts := hsum.tsum_le_tsum hle_term htail.summable
    rw [htail.tsum_eq] at hts
    linarith
  exact Complex.isParabolicStarlike_of_tsum_le hfA hsum hle_tsum

/-- Non-vacuity and sharpness witness for `thm4eq0` at `a = 1 / 2`, `b = 1 / 2`, `c = 1`, where
the left-hand side equals `2`. -/
theorem thm4eq0_witness :
    ‖(1 / 2 : ℂ)‖ < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) ≠ 1 ∧
      ((1 / 2 : ℝ) * 1 / (1 - 1 / 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
        ((1 - 2 * (1 / 2 : ℝ)) * Real.Gamma (1 / 2) / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 1 / 2) -
          (1 - 2 * (1 : ℝ)) * Real.Gamma 1 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 1)) = 2 ∧
      Complex.IsParabolicStarlike (clausenShifted (1 / 2) (1 / 2) 1) := by
  have ha_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact norm_ofReal_nonneg (by norm_num)
  have hGhalf : Real.Gamma (1 / 2 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have hG32 : Real.Gamma (1 - (1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    rw [show (1 : ℝ) - 1 / 2 + 1 = (1 / 2 : ℝ) + 1 by ring,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hlhs :
      ((1 / 2 : ℝ) * 1 / (1 - 1 / 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
        ((1 - 2 * (1 / 2 : ℝ)) * Real.Gamma (1 / 2) / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 1 / 2) -
          (1 - 2 * (1 : ℝ)) * Real.Gamma 1 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 1)) = 2 := by
    rw [ha_norm, hG32, Real.Gamma_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
    have hzero : 1 - 2 * (1 / 2 : ℝ) = 0 := by norm_num
    rw [hzero, zero_mul, zero_div, zero_sub]
    field_simp [hGhalf]
    ring
  have hstar : Complex.IsParabolicStarlike
      (clausenShifted (1 / 2 : ℂ) (((1 / 2 : ℝ) : ℂ)) (((1 : ℝ) : ℂ))) :=
    thm4eq0 (a := (1 / 2 : ℂ)) (b := 1 / 2) (c := 1)
      (by rw [ha_norm]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hlhs])
  refine ⟨by rw [ha_norm]; norm_num, by norm_num, by norm_num, by norm_num, hlhs, ?_⟩
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one] using hstar

/-- Counterexample showing that the literal criterion for `clausenShifted` fails without the
restriction `‖a‖ < 1`, even with `0 < b` and `0 < c`, witnessed by `a = 3 / 2`, `b = 5`, `c = 6`
(`lhs = -14848 / 21 ≤ 2`, while `‖taylorCoeffZero _ 2‖ = 15 / 14 > 1`). -/
theorem thm4eq0_counterexample :
    ¬ (∀ (a : ℂ) (b c : ℝ), a ≠ 0 → 0 < b → 0 < c → ‖a‖ - 1 < b → ‖a‖ - 1 < c → b ≠ c →
      (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        ((1 - 2 * b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          (1 - 2 * c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤ 2 →
      Complex.IsParabolicStarlike (clausenShifted a (b : ℂ) (c : ℂ))) := by
  intro h
  have ha_norm : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact norm_ofReal_nonneg (by norm_num)
  have hx : ∀ n : ℕ, (-1 / 2 : ℝ) + n ≠ 0 := by
    simpa using div_two_add_nat_ne_zero (-1) (by decide)
  have hG5 := real_gamma_mul_gamma_succ_div hx 4
  have hG6 := real_gamma_mul_gamma_succ_div hx 5
  norm_num [ascPochhammer_succ_eval, Nat.factorial] at hG5 hG6
  have hlhs :
      ((5 : ℝ) * 6 / (6 - 5)) * Real.Gamma (1 - ‖(3 / 2 : ℂ)‖) *
        ((1 - 2 * 5) * Real.Gamma 5 / Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 5) -
          (1 - 2 * 6) * Real.Gamma 6 / Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 6)) ≤ 2 := by
    rw [ha_norm]
    have hsplit :
        ((5 : ℝ) * 6 / (6 - 5)) * Real.Gamma (1 - 3 / 2) *
          ((1 - 2 * 5) * Real.Gamma 5 / Real.Gamma (1 - 3 / 2 + 5) -
            (1 - 2 * 6) * Real.Gamma 6 / Real.Gamma (1 - 3 / 2 + 6)) =
          30 * ((-9) * (Real.Gamma (-(1 / 2)) * 24 / Real.Gamma (9 / 2)) -
            (-11) * (Real.Gamma (-(1 / 2)) * 120 / Real.Gamma (11 / 2))) := by
      norm_num
      ring
    rw [hsplit, hG5, hG6]
    norm_num
  have hp := h (3 / 2 : ℂ) 5 6 (by norm_num) (by norm_num) (by norm_num)
    (by rw [ha_norm]; norm_num) (by rw [ha_norm]; norm_num) (by norm_num) hlhs
  have hbd := _root_.Complex.IsParabolicStarlike.norm_taylorCoeffZero_two_le hp
  have hb5 : ∀ n : ℕ, ((5 : ℝ) : ℂ) + 1 + n ≠ 0 :=
    ofReal_add_one_add_nat_ne_zero_of_pos (by norm_num)
  have hc6 : ∀ n : ℕ, ((6 : ℝ) : ℂ) + 1 + n ≠ 0 :=
    ofReal_add_one_add_nat_ne_zero_of_pos (by norm_num)
  rw [taylorCoeffZero_clausenShifted_two (3 / 2) hb5 hc6] at hbd
  have hval : (3 / 2 : ℂ) * ((5 : ℝ) : ℂ) * ((6 : ℝ) : ℂ) /
      ((((5 : ℝ) : ℂ) + 1) * (((6 : ℝ) : ℂ) + 1)) = ((15 / 14 : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [hval, norm_ofReal_nonneg (by norm_num)] at hbd
  linarith

/-! ### Mapping `IsRotatedBoundedTurning` into `IsParabolicStarlike` (`thm5eq0`) -/

/-- Repaired mapping criterion (`thm5eq0`): for `‖a‖ < 2`, `‖a‖ ≠ 1`, `b ≠ 1`, `c ≠ 1`,
`0 < b`, `0 < c`, `b ≠ c`, and `β < 1`, the Gamma-ratio condition implies that
`clausenOp a (b : ℂ) (c : ℂ)` maps `Complex.IsRotatedBoundedTurning β` into
`Complex.IsParabolicStarlike`. -/
theorem thm5eq0 {a : ℂ} {b c β : ℝ} (ha : ‖a‖ < 2) (ha1 : ‖a‖ ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1)
    (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c) (hβ : β < 1)
    (hle :
      (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        (((2 * b - 1) / (b - 1)) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          ((2 * c - 1) / (c - 1)) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) +
        b * c / ((‖a‖ - 1) * (b - 1) * (c - 1)) ≤ 1 / (2 * (1 - β)) + 1)
    (f : ℂ → ℂ) (hf : Complex.IsRotatedBoundedTurning β f) :
    Complex.IsParabolicStarlike (clausenOp a (b : ℂ) (c : ℂ) f) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hfA : Complex.IsNormalizedAnalytic (clausenOp a (b : ℂ) (c : ℂ) f) :=
    isNormalizedAnalytic_clausenOp a (ofReal_add_one_add_nat_ne_zero_of_pos hb)
      (ofReal_add_one_add_nat_ne_zero_of_pos hc) hf.isNormalizedAnalytic
  let g : ℕ → ℝ := fun m ↦
    2 * clausenTermReal ‖a‖ b c m - clausenTermReal ‖a‖ b c m / ((m : ℝ) + 1)
  have hg0 : g 0 = 1 := by
    simp only [g, clausenTermReal_zero, Nat.cast_zero, zero_add, div_one]
    norm_num
  have hs1 := hasSum_clausenTermReal ha ha1 hb hc hbc
  have hs2 := hasSum_clausenTermReal_div_succ (by linarith : ‖a‖ < 3) ha1
    (by linarith : ‖a‖ ≠ 2) hb1 hc1 hb hc hbc
  have hg_sum :
      HasSum g
        ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          (((2 * b - 1) / (b - 1)) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            ((2 * c - 1) / (c - 1)) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) +
          b * c / ((‖a‖ - 1) * (b - 1) * (c - 1))) := by
    have hs := (hs1.mul_left 2).sub hs2
    have hG2a : Real.Gamma (2 - ‖a‖) = (1 - ‖a‖) * Real.Gamma (1 - ‖a‖) := by
      rw [show 2 - ‖a‖ = (1 - ‖a‖) + 1 by ring,
        Real.Gamma_add_one (sub_ne_zero.mpr ha1.symm)]
    have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
    have ha1' : ‖a‖ - 1 ≠ 0 := sub_ne_zero.mpr ha1
    have hb1' : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
    have hc1' : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
    have hid :
        2 * ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          (Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            Real.Gamma c / Real.Gamma (1 - ‖a‖ + c))) -
          (b * c / ((‖a‖ - 1) * (b - 1) * (c - 1))) *
            (Real.Gamma (2 - ‖a‖) / (c - b) *
              ((c - 1) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
                (b - 1) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) - 1) =
          (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
            (((2 * b - 1) / (b - 1)) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
              ((2 * c - 1) / (c - 1)) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) +
            b * c / ((‖a‖ - 1) * (b - 1) * (c - 1)) := by
      rw [mul_div_assoc (c - 1), mul_div_assoc (b - 1),
        mul_div_assoc ((2 * b - 1) / (b - 1)), mul_div_assoc ((2 * c - 1) / (c - 1)), hG2a]
      set Gb : ℝ := Real.Gamma b / Real.Gamma (1 - ‖a‖ + b)
      set Gc : ℝ := Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)
      field_simp [hcb, ha1', hb1', hc1']
      ring
    change HasSum g _ at hs
    rwa [hid] at hs
  have htail := (hasSum_tail_one_of_hasSum hg_sum).mul_left (2 * (1 - β))
  rw [hg0] at htail
  have hle_term : ∀ n : ℕ,
      ((2 * (n + 2) - 1 : ℕ) : ℝ) *
        ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖ ≤
          2 * (1 - β) * g (n + 1) := fun n ↦ by
    have h1 := norm_taylorCoeffZero_clausenOp_succ_le a hb hc
      hf.isNormalizedAnalytic.differentiableOn (n + 1)
    have h2 : ‖Complex.taylorCoeffZero f (n + 2)‖ ≤ 2 * (1 - β) / ((n + 2 : ℕ) : ℝ) :=
      hf.norm_taylorCoeffZero_le (n := n + 2) (by omega)
    have hcn : 0 ≤ clausenTermReal ‖a‖ b c (n + 1) :=
      clausenTermReal_nonneg (norm_nonneg a) hb hc (n + 1)
    have hgn : g (n + 1) =
        (((2 * (n + 2) - 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) *
          clausenTermReal ‖a‖ b c (n + 1) := by
      dsimp only [g]
      rw [two_mul_add_two_sub_one_div]
      ring
    calc ((2 * (n + 2) - 1 : ℕ) : ℝ) *
          ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖
        ≤ ((2 * (n + 2) - 1 : ℕ) : ℝ) *
            (clausenTermReal ‖a‖ b c (n + 1) * ‖Complex.taylorCoeffZero f (n + 2)‖) := by
          gcongr
      _ ≤ ((2 * (n + 2) - 1 : ℕ) : ℝ) *
            (clausenTermReal ‖a‖ b c (n + 1) * (2 * (1 - β) / ((n + 2 : ℕ) : ℝ))) := by
          gcongr
      _ = 2 * (1 - β) * g (n + 1) := by
          rw [hgn]
          ring
  have hsum : Summable (fun n : ℕ ↦
      ((2 * (n + 2) - 1 : ℕ) : ℝ) *
        ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_term htail.summable
  have hle_rhs :
      2 * (1 - β) *
        ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          (((2 * b - 1) / (b - 1)) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            ((2 * c - 1) / (c - 1)) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) +
          b * c / ((‖a‖ - 1) * (b - 1) * (c - 1)) - 1) ≤ 1 := by
    have hsub := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hle)
      (by positivity : 0 ≤ 2 * (1 - β))
    have h2β : 2 * (1 - β) ≠ 0 := by linarith
    rwa [mul_one_div_cancel h2β] at hsub
  have hle_tsum :
      (∑' n : ℕ, ((2 * (n + 2) - 1 : ℕ) : ℝ) *
        ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖) ≤ 1 := by
    have hts := hsum.tsum_le_tsum hle_term htail.summable
    rw [htail.tsum_eq] at hts
    exact hts.trans hle_rhs
  exact Complex.isParabolicStarlike_of_tsum_le hfA hsum hle_tsum

/-- Positive witness for `thm5eq0` at `a = 1 / 2`, `b = 2`, `c = 3`, `β = 19 / 20`, `f = id`,
showing joint satisfiability with `lhs = 2 ≤ 11`. -/
theorem thm5eq0_witness :
    ‖(1 / 2 : ℂ)‖ < 2 ∧ ‖(1 / 2 : ℂ)‖ ≠ 1 ∧ (2 : ℝ) ≠ 1 ∧ (3 : ℝ) ≠ 1 ∧
      (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧ (2 : ℝ) ≠ 3 ∧ (19 / 20 : ℝ) < 1 ∧
      ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
        (((2 * 2 - 1) / (2 - 1)) * Real.Gamma 2 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 2) -
          ((2 * 3 - 1) / (3 - 1)) * Real.Gamma 3 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3)) +
        (2 : ℝ) * 3 / ((‖(1 / 2 : ℂ)‖ - 1) * (2 - 1) * (3 - 1)) = 2 ∧
      (2 : ℝ) ≤ 1 / (2 * (1 - 19 / 20)) + 1 ∧
      Complex.IsRotatedBoundedTurning (19 / 20) id ∧
      Complex.IsParabolicStarlike (clausenOp (1 / 2) 2 3 id) := by
  have ha_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact norm_ofReal_nonneg (by norm_num)
  have hx : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hG2 := real_gamma_mul_gamma_succ_div hx 1
  have hG3 := real_gamma_mul_gamma_succ_div hx 2
  norm_num [ascPochhammer_succ_eval, Nat.factorial] at hG2 hG3
  have hlhs :
      ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
        (((2 * 2 - 1) / (2 - 1)) * Real.Gamma 2 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 2) -
          ((2 * 3 - 1) / (3 - 1)) * Real.Gamma 3 / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3)) +
        (2 : ℝ) * 3 / ((‖(1 / 2 : ℂ)‖ - 1) * (2 - 1) * (3 - 1)) = 2 := by
    rw [ha_norm]
    have hsplit :
        ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - 1 / 2) *
          (((2 * 2 - 1) / (2 - 1)) * Real.Gamma 2 / Real.Gamma (1 - 1 / 2 + 2) -
            ((2 * 3 - 1) / (3 - 1)) * Real.Gamma 3 / Real.Gamma (1 - 1 / 2 + 3)) +
          (2 : ℝ) * 3 / ((1 / 2 - 1) * (2 - 1) * (3 - 1)) =
          6 * (3 * (Real.Gamma (1 / 2) / Real.Gamma (5 / 2)) -
            (5 / 2) * (Real.Gamma (1 / 2) * 2 / Real.Gamma (7 / 2))) - 6 := by
      norm_num
      ring
    rw [hsplit, hG2, hG3]
    norm_num
  have hrot := Complex.isRotatedBoundedTurning_id (by norm_num : (19 / 20 : ℝ) < 1)
  have hstar : Complex.IsParabolicStarlike
      (clausenOp (1 / 2 : ℂ) (((2 : ℝ) : ℂ)) (((3 : ℝ) : ℂ)) id) :=
    thm5eq0 (a := (1 / 2 : ℂ)) (b := 2) (c := 3) (β := 19 / 20)
      (by rw [ha_norm]; norm_num) (by rw [ha_norm]; norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hlhs]; norm_num) id hrot
  refine ⟨by rw [ha_norm]; norm_num, by rw [ha_norm]; norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hlhs, by norm_num, hrot, ?_⟩
  simpa only [Complex.ofReal_ofNat] using hstar

/-- Counterexample showing that the literal mapping criterion `thm5eq0` fails without `‖a‖ < 2`,
witnessed by `a = 5 / 2`, `b = 3`, `c = 4`, `β = 0`, and
`f = Complex.rotatedBoundedTurningExtremal 0` (`lhs = -412 / 3 ≤ 3 / 2`, while
`‖taylorCoeffZero _ 2‖ = 3 / 2 > 1`). -/
theorem thm5eq0_counterexample :
    ¬ (∀ (a : ℂ) (b c β : ℝ), a ≠ 0 → 0 < b → 0 < c → ‖a‖ ≠ 1 → b ≠ 1 → c ≠ 1 →
      ‖a‖ - 1 < b → ‖a‖ - 1 < c → b ≠ c → β < 1 →
      ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        (((2 * b - 1) / (b - 1)) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          ((2 * c - 1) / (c - 1)) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) +
        b * c / ((‖a‖ - 1) * (b - 1) * (c - 1)) ≤ 1 / (2 * (1 - β)) + 1) →
      ∀ f : ℂ → ℂ, Complex.IsRotatedBoundedTurning β f →
        Complex.IsParabolicStarlike (clausenOp a (b : ℂ) (c : ℂ) f)) := by
  intro h
  have ha_norm : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by
    rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact norm_ofReal_nonneg (by norm_num)
  have hx : ∀ n : ℕ, (-3 / 2 : ℝ) + n ≠ 0 := by
    simpa using div_two_add_nat_ne_zero (-3) (by decide)
  have hG3 := real_gamma_mul_gamma_succ_div hx 2
  have hG4 := real_gamma_mul_gamma_succ_div hx 3
  norm_num [ascPochhammer_succ_eval, Nat.factorial] at hG3 hG4
  have hlhs :
      ((3 : ℝ) * 4 / (4 - 3)) * Real.Gamma (1 - ‖(5 / 2 : ℂ)‖) *
        (((2 * 3 - 1) / (3 - 1)) * Real.Gamma 3 / Real.Gamma (1 - ‖(5 / 2 : ℂ)‖ + 3) -
          ((2 * 4 - 1) / (4 - 1)) * Real.Gamma 4 / Real.Gamma (1 - ‖(5 / 2 : ℂ)‖ + 4)) +
        (3 : ℝ) * 4 / ((‖(5 / 2 : ℂ)‖ - 1) * (3 - 1) * (4 - 1)) ≤ 1 / (2 * (1 - 0)) + 1 := by
    rw [ha_norm]
    have hsplit :
        ((3 : ℝ) * 4 / (4 - 3)) * Real.Gamma (1 - 5 / 2) *
          (((2 * 3 - 1) / (3 - 1)) * Real.Gamma 3 / Real.Gamma (1 - 5 / 2 + 3) -
            ((2 * 4 - 1) / (4 - 1)) * Real.Gamma 4 / Real.Gamma (1 - 5 / 2 + 4)) +
          (3 : ℝ) * 4 / ((5 / 2 - 1) * (3 - 1) * (4 - 1)) =
          12 * ((5 / 2) * (Real.Gamma (-(3 / 2)) * 2 / Real.Gamma (3 / 2)) -
            (7 / 3) * (Real.Gamma (-(3 / 2)) * 6 / Real.Gamma (5 / 2))) + 4 / 3 := by
      norm_num
      ring
    rw [hsplit, hG3, hG4]
    norm_num
  have hrot := Complex.isRotatedBoundedTurning_logOneSub (by norm_num : (0 : ℝ) < 1)
  have hp := h (5 / 2 : ℂ) 3 4 0 (by norm_num) (by norm_num) (by norm_num)
    (by rw [ha_norm]; norm_num) (by norm_num) (by norm_num)
    (by rw [ha_norm]; norm_num) (by rw [ha_norm]; norm_num) (by norm_num) (by norm_num)
    hlhs (Complex.rotatedBoundedTurningExtremal 0) hrot
  have hbd := _root_.Complex.IsParabolicStarlike.norm_taylorCoeffZero_two_le hp
  have hb3 : ∀ n : ℕ, ((3 : ℝ) : ℂ) + 1 + n ≠ 0 :=
    ofReal_add_one_add_nat_ne_zero_of_pos (by norm_num)
  have hc4 : ∀ n : ℕ, ((4 : ℝ) : ℂ) + 1 + n ≠ 0 :=
    ofReal_add_one_add_nat_ne_zero_of_pos (by norm_num)
  rw [taylorCoeffZero_clausenOp_two (5 / 2) hb3 hc4 hrot.isNormalizedAnalytic.differentiableOn,
    Complex.taylorCoeffZero_rotatedBoundedTurningExtremal 0 le_rfl] at hbd
  have hval : ((5 / 2 : ℂ) * ((3 : ℝ) : ℂ) * ((4 : ℝ) : ℂ) /
      ((((3 : ℝ) : ℂ) + 1) * (((4 : ℝ) : ℂ) + 1))) *
      ((((2 * (1 - 0) : ℝ) : ℂ)) / ((2 : ℕ) : ℂ)) = ((3 / 2 : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [hval, norm_ofReal_nonneg (by norm_num)] at hbd
  linarith

/-! ### Refuted inclusion from `IsSchlicht` into `IsParabolicStarlike` (`thm6eq0`) -/

private lemma thm6eq0_witness_hyps :
    (3 / 4 : ℂ) ≠ 0 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 6 ∧
      ‖(3 / 4 : ℂ)‖ - 1 < (4 : ℝ) ∧ ‖(3 / 4 : ℂ)‖ - 1 < (6 : ℝ) ∧ (4 : ℝ) ≠ 6 ∧
      ((4 : ℝ) * 6 / (6 - 4)) * Real.Gamma (1 - ‖(3 / 4 : ℂ)‖) *
        ((1 - 4) * (1 - 2 * 4) * Real.Gamma 4 / Real.Gamma (1 - ‖(3 / 4 : ℂ)‖ + 4) -
          (1 - 6) * (1 - 2 * 6) * Real.Gamma 6 / Real.Gamma (1 - ‖(3 / 4 : ℂ)‖ + 6)) ≤ 2 ∧
      Complex.IsSchlicht Complex.koebeFun := by
  have ha_norm : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by
    rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; rfl]
    exact norm_ofReal_nonneg (by norm_num)
  have hx : ∀ n : ℕ, (1 / 4 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hG4 := real_gamma_mul_gamma_succ_div hx 3
  have hG6 := real_gamma_mul_gamma_succ_div hx 5
  norm_num [ascPochhammer_succ_eval, Nat.factorial] at hG4 hG6
  have hlhs :
      ((4 : ℝ) * 6 / (6 - 4)) * Real.Gamma (1 - ‖(3 / 4 : ℂ)‖) *
        ((1 - 4) * (1 - 2 * 4) * Real.Gamma 4 / Real.Gamma (1 - ‖(3 / 4 : ℂ)‖ + 4) -
          (1 - 6) * (1 - 2 * 6) * Real.Gamma 6 / Real.Gamma (1 - ‖(3 / 4 : ℂ)‖ + 6)) ≤ 2 := by
    rw [ha_norm]
    have hsplit :
        ((4 : ℝ) * 6 / (6 - 4)) * Real.Gamma (1 - 3 / 4) *
          ((1 - 4) * (1 - 2 * 4) * Real.Gamma 4 / Real.Gamma (1 - 3 / 4 + 4) -
            (1 - 6) * (1 - 2 * 6) * Real.Gamma 6 / Real.Gamma (1 - 3 / 4 + 6)) =
          12 * (21 * (Real.Gamma (1 / 4) * 6 / Real.Gamma (17 / 4)) -
            55 * (Real.Gamma (1 / 4) * 120 / Real.Gamma (25 / 4))) := by
      norm_num
      ring
    rw [hsplit, hG4, hG6]
    norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, by rw [ha_norm]; norm_num,
    by rw [ha_norm]; norm_num, by norm_num, hlhs, Complex.isSchlicht_koebeFun⟩

/-- Non-vacuity witness for `thm6eq0_disproof`: `(a, b, c, f) = (3 / 4, 4, 6, Complex.koebeFun)`
jointly satisfies every standing and local hypothesis of `thm6eq0_disproof`. -/
theorem thm6eq0_hypotheses_nonvacuous :
    (3 / 4 : ℂ) ≠ 0 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 6 ∧
      ‖(3 / 4 : ℂ)‖ - 1 < (4 : ℝ) ∧ ‖(3 / 4 : ℂ)‖ - 1 < (6 : ℝ) ∧ (4 : ℝ) ≠ 6 ∧
      ((4 : ℝ) * 6 / (6 - 4)) * Real.Gamma (1 - ‖(3 / 4 : ℂ)‖) *
        ((1 - 4) * (1 - 2 * 4) * Real.Gamma 4 / Real.Gamma (1 - ‖(3 / 4 : ℂ)‖ + 4) -
          (1 - 6) * (1 - 2 * 6) * Real.Gamma 6 / Real.Gamma (1 - ‖(3 / 4 : ℂ)‖ + 6)) ≤ 2 ∧
      Complex.IsSchlicht Complex.koebeFun :=
  thm6eq0_witness_hyps

/-- Refutation of `thm6eq0`: even for `0 < ‖a‖ < 1` and `0 < b, c`, the stated Gamma-ratio
inequality fails to imply that `clausenOp a (b : ℂ) (c : ℂ)` maps `Complex.IsSchlicht` into
`Complex.IsParabolicStarlike`, witnessed by `a = 3 / 4`, `b = 4`, `c = 6`, and
`f = Complex.koebeFun` (`lhs = -20690944 / 23205 ≤ 2`, while
`‖taylorCoeffZero _ 2‖ = 36 / 35 > 1`). -/
theorem thm6eq0_disproof :
    ¬ (∀ (a : ℂ) (b c : ℝ), a ≠ 0 → 0 < b → 0 < c → ‖a‖ - 1 < b → ‖a‖ - 1 < c → b ≠ c →
      (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        ((1 - b) * (1 - 2 * b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          (1 - c) * (1 - 2 * c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤ 2 →
      ∀ f : ℂ → ℂ, Complex.IsSchlicht f →
        Complex.IsParabolicStarlike (clausenOp a (b : ℂ) (c : ℂ) f)) := by
  intro h
  obtain ⟨ha0, hb0, hc0, hab, hac, hbc, hlhs, hkoebe⟩ := thm6eq0_witness_hyps
  have hp := h (3 / 4 : ℂ) 4 6 ha0 hb0 hc0 hab hac hbc hlhs Complex.koebeFun hkoebe
  have hbd := _root_.Complex.IsParabolicStarlike.norm_taylorCoeffZero_two_le hp
  have hb4 : ∀ n : ℕ, ((4 : ℝ) : ℂ) + 1 + n ≠ 0 :=
    ofReal_add_one_add_nat_ne_zero_of_pos (by norm_num)
  have hc6 : ∀ n : ℕ, ((6 : ℝ) : ℂ) + 1 + n ≠ 0 :=
    ofReal_add_one_add_nat_ne_zero_of_pos (by norm_num)
  rw [taylorCoeffZero_clausenOp_two (3 / 4) hb4 hc6 hkoebe.differentiableOn,
    taylorCoeffZero_koebeFun_two] at hbd
  have hval : ((3 / 4 : ℂ) * ((4 : ℝ) : ℂ) * ((6 : ℝ) : ℂ) /
      ((((4 : ℝ) : ℂ) + 1) * (((6 : ℝ) : ℂ) + 1))) * 2 = ((36 / 35 : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [hval, norm_ofReal_nonneg (by norm_num)] at hbd
  linarith

end Papers.arxiv_1912_11821
