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
# Uniform Convexity Results for `arXiv:1912.11821v1`

This module formalizes Section 4 of Chandrasekran and Prabhakaran (`arXiv:1912.11821v1`),
concerning admissibility and mapping into Goodman's uniformly convex class
`Complex.IsUniformlyConvex` ($\mathcal{UCV}$):

1. `thm7eq1_hypotheses_nonvacuous` and `thm7eq1_disproof`: standard-axioms refutation showing
   that the literal condition does not force
   `clausenShifted a (b : ℂ) (c : ℂ)` to belong to `Complex.IsUniformlyConvex` even when
   `0 < ‖a‖ < 1` and `0 < b, c`, together with a joint non-vacuity witness for all standing and
   local hypotheses.
2. `thm8eq0`: repaired mapping theorem (`‖a‖ < 1`, `0 < b`, `0 < c`, `b ≠ c`, `β < 1`) sending
   `Complex.IsRotatedBoundedTurning β` into `Complex.IsUniformlyConvex` via `clausenOp`, paired
   with the positive witness `thm8eq0_witness` and the counterexample `thm8eq0_counterexample`
   when `‖a‖ ≥ 1`.
3. `thm9eq0_hypotheses_nonvacuous` and `thm9eq0_disproof`: standard-axioms refutation showing that
   the literal condition does not force `clausenOp a (b : ℂ) (c : ℂ)` to map
   `Complex.IsSchlicht` into `Complex.IsUniformlyConvex`, together with a joint non-vacuity
   witness for all standing and local hypotheses.

## Source correspondence

In `main.tex` (Section 4, lines 492–540):
- : `thm7eq1_hypotheses_nonvacuous`, `thm7eq1_disproof`.
- : `thm8eq0`, `thm8eq0_witness`, `thm8eq0_counterexample`.
- : `thm9eq0_hypotheses_nonvacuous`, `thm9eq0_disproof`.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_1912_11821

/-! ### Private arithmetic and Gamma-evaluation helpers -/

private lemma ofReal_add_one_add_nat_ne_zero_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (x : ℂ) + 1 + n ≠ 0 := by
  have hpos : 0 < x + 1 + (n : ℝ) := by positivity
  exact_mod_cast hpos.ne'

private lemma div_two_add_nat_ne_zero (k : ℤ) (hk : k % 2 ≠ 0) (n : ℕ) :
    (k : ℝ) / 2 + n ≠ 0 := by
  intro h
  have h2 : (2 : ℤ) * (n : ℤ) = -k := by
    exact_mod_cast (by linarith : (2 : ℝ) * (n : ℝ) = -(k : ℝ))
  omega

private lemma norm_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx]

/-! ### Refuted uniform convexity of `clausenShifted` -/

private lemma thm7eq1_witness_hyps :
    (3 / 4 : ℂ) ≠ 0 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 6 ∧
      ‖(3 / 4 : ℂ)‖ - 1 < (4 : ℝ) ∧ ‖(3 / 4 : ℂ)‖ - 1 < (6 : ℝ) ∧ (4 : ℝ) ≠ 6 ∧
      ((4 : ℝ) * 6 / (6 - 4)) * Real.Gamma (1 - ‖(3 / 4 : ℂ)‖) *
        ((1 - 6) * Real.Gamma (6 + 1) / Real.Gamma (1 - ‖(3 / 4 : ℂ)‖ + 6) -
          (1 - 4) * Real.Gamma (4 + 1) / Real.Gamma (1 - ‖(3 / 4 : ℂ)‖ + 4)) ≤ 1 / 3 := by
  have ha_norm : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by
    rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; rfl]
    exact norm_ofReal_nonneg (by norm_num)
  have hx : ∀ n : ℕ, (1 / 4 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hG4 := real_gamma_mul_gamma_succ_div hx 3
  have hG6 := real_gamma_mul_gamma_succ_div hx 5
  norm_num [ascPochhammer_succ_eval, Nat.factorial] at hG4 hG6
  have hG5 : Real.Gamma ((4 : ℝ) + 1) = 4 * Real.Gamma 4 :=
    Real.Gamma_add_one (by norm_num : (4 : ℝ) ≠ 0)
  have hG7 : Real.Gamma ((6 : ℝ) + 1) = 6 * Real.Gamma 6 :=
    Real.Gamma_add_one (by norm_num : (6 : ℝ) ≠ 0)
  have hlhs :
      ((4 : ℝ) * 6 / (6 - 4)) * Real.Gamma (1 - ‖(3 / 4 : ℂ)‖) *
        ((1 - 6) * Real.Gamma (6 + 1) / Real.Gamma (1 - ‖(3 / 4 : ℂ)‖ + 6) -
          (1 - 4) * Real.Gamma (4 + 1) / Real.Gamma (1 - ‖(3 / 4 : ℂ)‖ + 4)) ≤ 1 / 3 := by
    rw [ha_norm, hG7, hG5]
    have hsplit :
        ((4 : ℝ) * 6 / (6 - 4)) * Real.Gamma (1 - 3 / 4) *
          ((1 - 6) * (6 * Real.Gamma 6) / Real.Gamma (1 - 3 / 4 + 6) -
            (1 - 4) * (4 * Real.Gamma 4) / Real.Gamma (1 - 3 / 4 + 4)) =
          12 * ((-30) * (Real.Gamma (1 / 4) * 120 / Real.Gamma (25 / 4)) -
            (-12) * (Real.Gamma (1 / 4) * 6 / Real.Gamma (17 / 4))) := by
      norm_num
      ring
    rw [hsplit, hG4, hG6]
    norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, by rw [ha_norm]; norm_num,
    by rw [ha_norm]; norm_num, by norm_num, hlhs⟩

/-- Non-vacuity witness showing that `(a, b, c) = (3 / 4, 4, 6)` jointly satisfies every standing
and local hypothesis of the literal admissibility condition for `clausenShifted`. -/
theorem thm7eq1_hypotheses_nonvacuous :
    (3 / 4 : ℂ) ≠ 0 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 6 ∧
      ‖(3 / 4 : ℂ)‖ - 1 < (4 : ℝ) ∧ ‖(3 / 4 : ℂ)‖ - 1 < (6 : ℝ) ∧ (4 : ℝ) ≠ 6 ∧
      ((4 : ℝ) * 6 / (6 - 4)) * Real.Gamma (1 - ‖(3 / 4 : ℂ)‖) *
        ((1 - 6) * Real.Gamma (6 + 1) / Real.Gamma (1 - ‖(3 / 4 : ℂ)‖ + 6) -
          (1 - 4) * Real.Gamma (4 + 1) / Real.Gamma (1 - ‖(3 / 4 : ℂ)‖ + 4)) ≤ 1 / 3 :=
  thm7eq1_witness_hyps

/-- Refutation of the literal uniform-convexity admissibility condition for `clausenShifted`:
even with `0 < ‖a‖ < 1` and `0 < b, c`, the stated Gamma-ratio inequality does not imply
`Complex.IsUniformlyConvex (clausenShifted a (b : ℂ) (c : ℂ))`, witnessed by `a = 3 / 4`,
`b = 4`, `c = 6` (`lhs = -3629056 / 7735 ≤ 1 / 3`, while `‖taylorCoeffZero _ 2‖ = 18 / 35`). -/
theorem thm7eq1_disproof :
    ¬ (∀ (a : ℂ) (b c : ℝ), a ≠ 0 → 0 < b → 0 < c → ‖a‖ - 1 < b → ‖a‖ - 1 < c → b ≠ c →
      (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        ((1 - c) * Real.Gamma (c + 1) / Real.Gamma (1 - ‖a‖ + c) -
          (1 - b) * Real.Gamma (b + 1) / Real.Gamma (1 - ‖a‖ + b)) ≤ 1 / 3 →
      Complex.IsUniformlyConvex (clausenShifted a (b : ℂ) (c : ℂ))) := by
  intro h
  obtain ⟨ha0, hb0, hc0, hab, hac, hbc, hlhs⟩ := thm7eq1_witness_hyps
  have hucv := h (3 / 4 : ℂ) 4 6 ha0 hb0 hc0 hab hac hbc hlhs
  have hbd := hucv.norm_taylorCoeffZero_two_le
  have hb4 : ∀ n : ℕ, ((4 : ℝ) : ℂ) + 1 + n ≠ 0 :=
    ofReal_add_one_add_nat_ne_zero_of_pos (by norm_num)
  have hc6 : ∀ n : ℕ, ((6 : ℝ) : ℂ) + 1 + n ≠ 0 :=
    ofReal_add_one_add_nat_ne_zero_of_pos (by norm_num)
  rw [taylorCoeffZero_clausenShifted_two (3 / 4) hb4 hc6] at hbd
  have hval : (3 / 4 : ℂ) * ((4 : ℝ) : ℂ) * ((6 : ℝ) : ℂ) /
      ((((4 : ℝ) : ℂ) + 1) * (((6 : ℝ) : ℂ) + 1)) = ((18 / 35 : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [hval, norm_ofReal_nonneg (by norm_num)] at hbd
  linarith

/-! ### Mapping `IsRotatedBoundedTurning` into `IsUniformlyConvex` -/

/-- Repaired mapping criterion: for `‖a‖ < 1`, `0 < b`, `0 < c`, `b ≠ c`, and `β < 1`, the
Gamma-ratio bound implies that `clausenOp a (b : ℂ) (c : ℂ)` maps
`Complex.IsRotatedBoundedTurning β` into `Complex.IsUniformlyConvex`. -/
theorem thm8eq0 {a : ℂ} {b c β : ℝ} (ha : ‖a‖ < 1) (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c)
    (hβ : β < 1)
    (hle :
      (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        (Real.Gamma (c + 1) / Real.Gamma (1 - ‖a‖ + c) -
          Real.Gamma (b + 1) / Real.Gamma (1 - ‖a‖ + b)) ≤ 1 / (6 * (1 - β)))
    (f : ℂ → ℂ) (hf : Complex.IsRotatedBoundedTurning β f) :
    Complex.IsUniformlyConvex (clausenOp a (b : ℂ) (c : ℂ) f) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hfA : Complex.IsNormalizedAnalytic (clausenOp a (b : ℂ) (c : ℂ) f) :=
    isNormalizedAnalytic_clausenOp a (ofReal_add_one_add_nat_ne_zero_of_pos hb)
      (ofReal_add_one_add_nat_ne_zero_of_pos hc) hf.isNormalizedAnalytic
  let g : ℕ → ℝ := fun m ↦ (m : ℝ) * clausenTermReal ‖a‖ b c m
  have hg0 : g 0 = 0 := by simp [g]
  have h1 := hasSum_succ_mul_clausenTermReal ha hb hc hbc
  have h2 := hasSum_clausenTermReal (by linarith : ‖a‖ < 2) (by linarith : ‖a‖ ≠ 1) hb hc hbc
  have hg_sum :
      HasSum g
        ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          (Real.Gamma (c + 1) / Real.Gamma (1 - ‖a‖ + c) -
            Real.Gamma (b + 1) / Real.Gamma (1 - ‖a‖ + b))) := by
    have hs : HasSum g _ := (h1.sub h2).congr_fun fun m ↦ by
      dsimp only [g]
      ring
    have hid :
        (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          ((1 - b) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
            (1 - c) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) -
          (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
            (Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
              Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) =
          (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
            (Real.Gamma (c + 1) / Real.Gamma (1 - ‖a‖ + c) -
              Real.Gamma (b + 1) / Real.Gamma (1 - ‖a‖ + b)) := by
      rw [Real.Gamma_add_one hb.ne', Real.Gamma_add_one hc.ne']
      simp only [mul_div_assoc]
      ring
    rwa [hid] at hs
  have htail := (hasSum_tail_one_of_hasSum hg_sum).mul_left (2 * (1 - β))
  rw [hg0, sub_zero] at htail
  have hle_term : ∀ n : ℕ,
      ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
        ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖ ≤
          2 * (1 - β) * g (n + 1) := fun n ↦ by
    have hcoeff1 := norm_taylorCoeffZero_clausenOp_succ_le a hb hc
      hf.isNormalizedAnalytic.differentiableOn (n + 1)
    have hcoeff2 : ‖Complex.taylorCoeffZero f (n + 2)‖ ≤ 2 * (1 - β) / ((n + 2 : ℕ) : ℝ) :=
      hf.norm_taylorCoeffZero_le (n := n + 2) (by omega)
    have hcn : 0 ≤ clausenTermReal ‖a‖ b c (n + 1) :=
      clausenTermReal_nonneg (norm_nonneg a) hb hc (n + 1)
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hgn : g (n + 1) = ((n + 1 : ℕ) : ℝ) * clausenTermReal ‖a‖ b c (n + 1) := rfl
    calc ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
          ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖
        ≤ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
            (clausenTermReal ‖a‖ b c (n + 1) * ‖Complex.taylorCoeffZero f (n + 2)‖) := by
          gcongr
      _ ≤ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
            (clausenTermReal ‖a‖ b c (n + 1) * (2 * (1 - β) / ((n + 2 : ℕ) : ℝ))) := by
          gcongr
      _ = 2 * (1 - β) * g (n + 1) := by
          rw [hgn]
          field_simp [hn2]
  have hsum : Summable (fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
        ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_term htail.summable
  have hle_rhs :
      2 * (1 - β) *
        ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
          (Real.Gamma (c + 1) / Real.Gamma (1 - ‖a‖ + c) -
            Real.Gamma (b + 1) / Real.Gamma (1 - ‖a‖ + b))) ≤ 1 / 3 := by
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * (1 - β))
    have h13 : 2 * (1 - β) * (1 / (6 * (1 - β))) = 1 / 3 := by
      field_simp [h1β.ne']
      norm_num
    rwa [h13] at hmul
  have hle_tsum :
      (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
        ‖Complex.taylorCoeffZero (clausenOp a (b : ℂ) (c : ℂ) f) (n + 2)‖) ≤ 1 / 3 := by
    have hts := hsum.tsum_le_tsum hle_term htail.summable
    rw [htail.tsum_eq] at hts
    exact hts.trans hle_rhs
  exact Complex.isUniformlyConvex_of_tsum_mul_pred_le hfA hsum hle_tsum

/-- Positive witness for the repaired mapping criterion at `a = 1 / 2`, `b = 2`, `c = 3`,
`β = 19 / 20`, and `f = id`, showing joint satisfiability with `lhs = 16 / 5 ≤ 10 / 3`. -/
theorem thm8eq0_witness :
    (1 / 2 : ℂ) ≠ 0 ∧ ‖(1 / 2 : ℂ)‖ < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧
      ‖(1 / 2 : ℂ)‖ - 1 < (2 : ℝ) ∧ ‖(1 / 2 : ℂ)‖ - 1 < (3 : ℝ) ∧ (2 : ℝ) ≠ 3 ∧
      (0 : ℝ) ≤ 19 / 20 ∧ (19 / 20 : ℝ) < 1 ∧
      ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
        (Real.Gamma (3 + 1) / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3) -
          Real.Gamma (2 + 1) / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 2)) = 16 / 5 ∧
      (16 / 5 : ℝ) ≤ 1 / (6 * (1 - 19 / 20)) ∧
      Complex.IsRotatedBoundedTurning (19 / 20) id ∧
      Complex.IsUniformlyConvex (clausenOp (1 / 2) 2 3 id) := by
  have ha_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact norm_ofReal_nonneg (by norm_num)
  have hx : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hG2 := real_gamma_mul_gamma_succ_div hx 1
  have hG3 := real_gamma_mul_gamma_succ_div hx 2
  norm_num [ascPochhammer_succ_eval, Nat.factorial] at hG2 hG3
  have hG21 : Real.Gamma ((2 : ℝ) + 1) = 2 * Real.Gamma 2 :=
    Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0)
  have hG31 : Real.Gamma ((3 : ℝ) + 1) = 3 * Real.Gamma 3 :=
    Real.Gamma_add_one (by norm_num : (3 : ℝ) ≠ 0)
  have hlhs :
      ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(1 / 2 : ℂ)‖) *
        (Real.Gamma (3 + 1) / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 3) -
          Real.Gamma (2 + 1) / Real.Gamma (1 - ‖(1 / 2 : ℂ)‖ + 2)) = 16 / 5 := by
    rw [ha_norm, hG31, hG21]
    have hsplit :
        ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - 1 / 2) *
          (3 * Real.Gamma 3 / Real.Gamma (1 - 1 / 2 + 3) -
            2 * Real.Gamma 2 / Real.Gamma (1 - 1 / 2 + 2)) =
          6 * (3 * (Real.Gamma (1 / 2) * 2 / Real.Gamma (7 / 2)) -
            2 * (Real.Gamma (1 / 2) / Real.Gamma (5 / 2))) := by
      norm_num
      ring
    rw [hsplit, hG2, hG3]
    norm_num
  have hrot := Complex.isRotatedBoundedTurning_id (by norm_num : (19 / 20 : ℝ) < 1)
  have hucv : Complex.IsUniformlyConvex
      (clausenOp (1 / 2 : ℂ) (((2 : ℝ) : ℂ)) (((3 : ℝ) : ℂ)) id) :=
    thm8eq0 (a := (1 / 2 : ℂ)) (b := 2) (c := 3) (β := 19 / 20)
      (by rw [ha_norm]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hlhs]; norm_num) id hrot
  refine ⟨by norm_num, by rw [ha_norm]; norm_num, by norm_num, by norm_num,
    by rw [ha_norm]; norm_num, by rw [ha_norm]; norm_num, by norm_num, by norm_num, by norm_num,
    hlhs, by norm_num, hrot, ?_⟩
  simpa only [Complex.ofReal_ofNat] using hucv

/-- Counterexample showing that the literal mapping condition fails without the restriction
`‖a‖ < 1`, witnessed by `a = 3 / 2`, `b = 3`, `c = 4`, `β = 0`, and
`f = Complex.rotatedBoundedTurningExtremal 0` (`lhs = -576 / 5 ≤ 1 / 6`, while
`‖taylorCoeffZero _ 2‖ = 9 / 10 > 1 / 2`). -/
theorem thm8eq0_counterexample :
    ¬ (∀ (a : ℂ) (b c β : ℝ), a ≠ 0 → 0 < b → 0 < c → ‖a‖ - 1 < b → ‖a‖ - 1 < c → b ≠ c →
      0 ≤ β → β < 1 →
      ((b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        (Real.Gamma (c + 1) / Real.Gamma (1 - ‖a‖ + c) -
          Real.Gamma (b + 1) / Real.Gamma (1 - ‖a‖ + b)) ≤ 1 / (6 * (1 - β))) →
      ∀ f : ℂ → ℂ, Complex.IsRotatedBoundedTurning β f →
        Complex.IsUniformlyConvex (clausenOp a (b : ℂ) (c : ℂ) f)) := by
  intro h
  have ha_norm : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact norm_ofReal_nonneg (by norm_num)
  have hx : ∀ n : ℕ, (-1 / 2 : ℝ) + n ≠ 0 := by
    simpa using div_two_add_nat_ne_zero (-1) (by decide)
  have hG3 := real_gamma_mul_gamma_succ_div hx 2
  have hG4 := real_gamma_mul_gamma_succ_div hx 3
  norm_num [ascPochhammer_succ_eval, Nat.factorial] at hG3 hG4
  have hG31 : Real.Gamma ((3 : ℝ) + 1) = 3 * Real.Gamma 3 :=
    Real.Gamma_add_one (by norm_num : (3 : ℝ) ≠ 0)
  have hG41 : Real.Gamma ((4 : ℝ) + 1) = 4 * Real.Gamma 4 :=
    Real.Gamma_add_one (by norm_num : (4 : ℝ) ≠ 0)
  have hlhs :
      ((3 : ℝ) * 4 / (4 - 3)) * Real.Gamma (1 - ‖(3 / 2 : ℂ)‖) *
        (Real.Gamma (4 + 1) / Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 4) -
          Real.Gamma (3 + 1) / Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 3)) ≤ 1 / (6 * (1 - 0)) := by
    rw [ha_norm, hG41, hG31]
    have hsplit :
        ((3 : ℝ) * 4 / (4 - 3)) * Real.Gamma (1 - 3 / 2) *
          (4 * Real.Gamma 4 / Real.Gamma (1 - 3 / 2 + 4) -
            3 * Real.Gamma 3 / Real.Gamma (1 - 3 / 2 + 3)) =
          12 * (4 * (Real.Gamma (-(1 / 2)) * 6 / Real.Gamma (7 / 2)) -
            3 * (Real.Gamma (-(1 / 2)) * 2 / Real.Gamma (5 / 2))) := by
      norm_num
      ring
    rw [hsplit, hG3, hG4]
    norm_num
  have hrot := Complex.isRotatedBoundedTurning_logOneSub (by norm_num : (0 : ℝ) < 1)
  have hucv := h (3 / 2 : ℂ) 3 4 0 (by norm_num) (by norm_num) (by norm_num)
    (by rw [ha_norm]; norm_num) (by rw [ha_norm]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) hlhs (Complex.rotatedBoundedTurningExtremal 0) hrot
  have hbd := hucv.norm_taylorCoeffZero_two_le
  have hb3 : ∀ n : ℕ, ((3 : ℝ) : ℂ) + 1 + n ≠ 0 :=
    ofReal_add_one_add_nat_ne_zero_of_pos (by norm_num)
  have hc4 : ∀ n : ℕ, ((4 : ℝ) : ℂ) + 1 + n ≠ 0 :=
    ofReal_add_one_add_nat_ne_zero_of_pos (by norm_num)
  rw [taylorCoeffZero_clausenOp_two (3 / 2) hb3 hc4 hrot.isNormalizedAnalytic.differentiableOn,
    Complex.taylorCoeffZero_rotatedBoundedTurningExtremal 0 le_rfl] at hbd
  have hval : ((3 / 2 : ℂ) * ((3 : ℝ) : ℂ) * ((4 : ℝ) : ℂ) /
      ((((3 : ℝ) : ℂ) + 1) * (((4 : ℝ) : ℂ) + 1))) *
      ((((2 * (1 - 0) : ℝ) : ℂ)) / ((2 : ℕ) : ℂ)) = ((9 / 10 : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [hval, norm_ofReal_nonneg (by norm_num)] at hbd
  linarith

/-! ### Refuted inclusion from `IsSchlicht` into `IsUniformlyConvex` -/

private lemma thm9eq0_witness_hyps :
    (3 / 2 : ℂ) ≠ 0 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧
      ‖(3 / 2 : ℂ)‖ - 1 < (2 : ℝ) ∧ ‖(3 / 2 : ℂ)‖ - 1 < (3 : ℝ) ∧ (2 : ℝ) ≠ 3 ∧
      ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(3 / 2 : ℂ)‖) *
        (((2 : ℝ) ^ 2 - 2 - 2 ^ 3) * Real.Gamma 2 / Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 2) -
          ((3 : ℝ) ^ 2 - 3 - 3 ^ 3) * Real.Gamma 3 /
            Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 3)) ≤ 1 / 3 ∧
      Complex.IsSchlicht Complex.koebeFun := by
  have ha_norm : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact norm_ofReal_nonneg (by norm_num)
  have hx : ∀ n : ℕ, (-1 / 2 : ℝ) + n ≠ 0 := by
    simpa using div_two_add_nat_ne_zero (-1) (by decide)
  have hG2 := real_gamma_mul_gamma_succ_div hx 1
  have hG3 := real_gamma_mul_gamma_succ_div hx 2
  norm_num [ascPochhammer_succ_eval, Nat.factorial] at hG2 hG3
  have hlhs :
      ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(3 / 2 : ℂ)‖) *
        (((2 : ℝ) ^ 2 - 2 - 2 ^ 3) * Real.Gamma 2 / Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 2) -
          ((3 : ℝ) ^ 2 - 3 - 3 ^ 3) * Real.Gamma 3 /
            Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 3)) ≤ 1 / 3 := by
    rw [ha_norm]
    have hsplit :
        ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - 3 / 2) *
          (((2 : ℝ) ^ 2 - 2 - 2 ^ 3) * Real.Gamma 2 / Real.Gamma (1 - 3 / 2 + 2) -
            ((3 : ℝ) ^ 2 - 3 - 3 ^ 3) * Real.Gamma 3 / Real.Gamma (1 - 3 / 2 + 3)) =
          6 * ((-6) * (Real.Gamma (-(1 / 2)) / Real.Gamma (3 / 2)) -
            (-21) * (Real.Gamma (-(1 / 2)) * 2 / Real.Gamma (5 / 2))) := by
      norm_num
      ring
    rw [hsplit, hG2, hG3]
    norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, by rw [ha_norm]; norm_num,
    by rw [ha_norm]; norm_num, by norm_num, hlhs, Complex.isSchlicht_koebeFun⟩

/-- Non-vacuity witness showing that `(a, b, c, f) = (3 / 2, 2, 3, Complex.koebeFun)` jointly
satisfies every standing and local hypothesis of the univalent-to-uniformly-convex mapping claim.
-/
theorem thm9eq0_hypotheses_nonvacuous :
    (3 / 2 : ℂ) ≠ 0 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧
      ‖(3 / 2 : ℂ)‖ - 1 < (2 : ℝ) ∧ ‖(3 / 2 : ℂ)‖ - 1 < (3 : ℝ) ∧ (2 : ℝ) ≠ 3 ∧
      ((2 : ℝ) * 3 / (3 - 2)) * Real.Gamma (1 - ‖(3 / 2 : ℂ)‖) *
        (((2 : ℝ) ^ 2 - 2 - 2 ^ 3) * Real.Gamma 2 / Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 2) -
          ((3 : ℝ) ^ 2 - 3 - 3 ^ 3) * Real.Gamma 3 /
            Real.Gamma (1 - ‖(3 / 2 : ℂ)‖ + 3)) ≤ 1 / 3 ∧
      Complex.IsSchlicht Complex.koebeFun :=
  thm9eq0_witness_hyps

/-- Refutation of the univalent-to-uniformly-convex mapping claim: the stated Gamma-ratio
inequality fails to imply that `clausenOp a (b : ℂ) (c : ℂ)` maps `Complex.IsSchlicht` into
`Complex.IsUniformlyConvex`, witnessed by `a = 3 / 2`, `b = 2`, `c = 3`, and
`f = Complex.koebeFun` (`lhs = -528 ≤ 1 / 3`, while `‖taylorCoeffZero _ 2‖ = 3 / 2 > 1 / 2`). -/
theorem thm9eq0_disproof :
    ¬ (∀ (a : ℂ) (b c : ℝ), a ≠ 0 → 0 < b → 0 < c → ‖a‖ - 1 < b → ‖a‖ - 1 < c → b ≠ c →
      (b * c / (c - b)) * Real.Gamma (1 - ‖a‖) *
        ((b ^ 2 - b - b ^ 3) * Real.Gamma b / Real.Gamma (1 - ‖a‖ + b) -
          (c ^ 2 - c - c ^ 3) * Real.Gamma c / Real.Gamma (1 - ‖a‖ + c)) ≤ 1 / 3 →
      ∀ f : ℂ → ℂ, Complex.IsSchlicht f →
        Complex.IsUniformlyConvex (clausenOp a (b : ℂ) (c : ℂ) f)) := by
  intro h
  obtain ⟨ha0, hb0, hc0, hab, hac, hbc, hlhs, hkoebe⟩ := thm9eq0_witness_hyps
  have hucv := h (3 / 2 : ℂ) 2 3 ha0 hb0 hc0 hab hac hbc hlhs Complex.koebeFun hkoebe
  have hbd := hucv.norm_taylorCoeffZero_two_le
  have hb2 : ∀ n : ℕ, ((2 : ℝ) : ℂ) + 1 + n ≠ 0 :=
    ofReal_add_one_add_nat_ne_zero_of_pos (by norm_num)
  have hc3 : ∀ n : ℕ, ((3 : ℝ) : ℂ) + 1 + n ≠ 0 :=
    ofReal_add_one_add_nat_ne_zero_of_pos (by norm_num)
  rw [taylorCoeffZero_clausenOp_two (3 / 2) hb2 hc3 hkoebe.differentiableOn,
    taylorCoeffZero_koebeFun_two] at hbd
  have hval : ((3 / 2 : ℂ) * ((2 : ℝ) : ℂ) * ((3 : ℝ) : ℂ) /
      ((((2 : ℝ) : ℂ) + 1) * (((3 : ℝ) : ℂ) + 1))) * 2 = ((3 / 2 : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [hval, norm_ofReal_nonneg (by norm_num)] at hbd
  linarith

end Papers.arxiv_1912_11821
