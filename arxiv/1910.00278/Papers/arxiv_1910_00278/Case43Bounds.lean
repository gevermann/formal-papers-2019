module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Innocent Ndikubwayo, "Around a Conjecture
   of K. Tran", arXiv:1910.00278, https://arxiv.org/abs/1910.00278. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_00278.Defs

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Section 4 `(4, 3)` Case: Generating-Function Bounds and IVT Root-Counting for `H43`

This module provides the unconditional generating-function decomposition, four-regime uniform tail
bounds, and IVT positive-real root-counting for the reduced polynomial `H43 n` from Section 4 of
Innocent Ndikubwayo's *Around a Conjecture of K. Tran* (`arXiv:1910.00278v1`), proved under
standard Lean axioms:

1. **Generating-function split**: `den * U_m = W_m + V_m` for the rescaled `(4, 3)` recurrence
   `U_m = R^m P_m(1, w)` at sample angles `φ ∈ (π/4, π/3)` with `w^4 = trig43 (2 * φ)`.
2. **Four-regime uniform tail bound**: `|V_n| < 4 * cos φ` for all `n ≥ 12` at the interior
   sample angles `φ_k = k * π / (n + 3)`.
3. **Monotonicity, sign alternation, and root-counting**: strict positivity, continuity, and strict
   monotonicity of `φ ↦ trig43 (2 * φ)` on `[π/4, π/3)`, surjectivity onto `(0, ∞)`
   (`exists_phi_trig43_two_mul_eq`), and exact complex root positivity (`H43_complex_root_mem_Ioi`,
   `H43_complex_root_eq_ofReal_trig43`) for `n ≠ 1, 2, 5`.

## Main declarations

- `trig43_two_mul_pos`, `trig43_two_mul_continuousOn`, `trig43_two_mul_strictMonoOn`,
  `exists_phi_trig43_two_mul_eq`
- `H43_complex_root_mem_Ioi`, `H43_complex_root_eq_ofReal_trig43`

## Source correspondence

- `After_Review-6-clean.tex` (`arXiv:1910.00278v1`), Section 4:
  - `(4, 3)` range and root-counting setup: `trig43_two_mul_pos`, `trig43_two_mul_continuousOn`,
    `trig43_two_mul_strictMonoOn`, `exists_phi_trig43_two_mul_eq`, `H43_complex_root_mem_Ioi`,
    `H43_complex_root_eq_ofReal_trig43`.
-/

public section

namespace Papers.arxiv_1910_00278

open Polynomial

/-! ### Section 1: Generating-Function Split for `(4, 3)` Sample Points -/

section GeneratingSplit

private lemma cos_mem_Ioo_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3)) :
    1 / 2 < Real.cos φ ∧ Real.cos φ < Real.sqrt 2 / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : φ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hpi4 : Real.pi / 4 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hpi3 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos h1 hpi3 hφ.2
  · simpa [Real.cos_pi_div_four] using Real.strictAntiOn_cos hpi4 h1 hφ.1

private lemma sin_pos_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3)) :
    0 < Real.sin φ :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hφ.1])
    (by linarith [Real.pi_pos, hφ.2])

private lemma trig43_two_mul_eq {φ : ℝ} (hφ : φ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3)) :
    trig43 (2 * φ) =
      (4 * Real.cos φ * (1 - 2 * Real.cos φ ^ 2)) ^ 4 / (4 * Real.cos φ ^ 2 - 1) ^ 3 := by
  obtain ⟨hc1, hc2⟩ := cos_mem_Ioo_of_mem_Ioo hφ
  have hsq : Real.cos φ ^ 2 < 1 / 2 := by
    have h2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hcos2 : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := Real.cos_two_mul φ
  have hne : Real.cos (2 * φ) ≠ 1 := by linarith
  rw [trig43_eq (2 * φ) hne, hcos2]
  ring

private noncomputable def seqW (φ : ℝ) (m : ℕ) : ℝ :=
  let c := Real.cos φ
  ((2 - 4 * c ^ 2 + 16 * c ^ 4) * Real.sin (((m + 1 : ℕ) : ℝ) * φ) +
    (-8 * c ^ 3) * Real.sin ((m : ℝ) * φ)) / Real.sin φ

private noncomputable def seqV (c : ℝ) : ℕ → ℝ
  | 0 => 2 - 12 * c ^ 2 + 32 * c ^ 4
  | 1 => -4 * c + 16 * c ^ 3 - 32 * c ^ 5
  | m + 2 => -2 * c * seqV c (m + 1) - (4 * c ^ 2 - 1) * seqV c m

private lemma seqV_add_two (c : ℝ) (m : ℕ) :
    seqV c (m + 2) = -2 * c * seqV c (m + 1) - (4 * c ^ 2 - 1) * seqV c m :=
  rfl

private lemma sin_nat_succ_add_sin_nat (φ : ℝ) (m : ℕ) :
    Real.sin (((m + 2 : ℕ) : ℝ) * φ) + Real.sin ((m : ℝ) * φ) =
      2 * Real.cos φ * Real.sin (((m + 1 : ℕ) : ℝ) * φ) := by
  have h1 : (((m + 2 : ℕ) : ℝ) * φ) = (((m + 1 : ℕ) : ℝ) * φ) + φ := by push_cast; ring
  have h2 : (m : ℝ) * φ = (((m + 1 : ℕ) : ℝ) * φ) - φ := by push_cast; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

private lemma seqW_rec (φ : ℝ) (m : ℕ) :
    seqW φ (m + 2) = 2 * Real.cos φ * seqW φ (m + 1) - seqW φ m := by
  dsimp only [seqW]
  by_cases hs : Real.sin φ = 0
  · simp [hs]
  · have hA : Real.sin (((m + 3 : ℕ) : ℝ) * φ) + Real.sin (((m + 1 : ℕ) : ℝ) * φ) =
        2 * Real.cos φ * Real.sin (((m + 2 : ℕ) : ℝ) * φ) :=
      sin_nat_succ_add_sin_nat φ (m + 1)
    have hB : Real.sin (((m + 2 : ℕ) : ℝ) * φ) + Real.sin ((m : ℝ) * φ) =
        2 * Real.cos φ * Real.sin (((m + 1 : ℕ) : ℝ) * φ) :=
      sin_nat_succ_add_sin_nat φ m
    field_simp [hs]
    push_cast at hA hB ⊢
    ring_nf at hA hB ⊢
    linear_combination (2 - 4 * Real.cos φ ^ 2 + 16 * Real.cos φ ^ 4) * hA +
      (-8 * Real.cos φ ^ 3) * hB

private lemma seqW_zero (φ : ℝ) (hs : Real.sin φ ≠ 0) :
    seqW φ 0 = 2 - 4 * Real.cos φ ^ 2 + 16 * Real.cos φ ^ 4 := by
  simp only [seqW, Nat.cast_zero, zero_add, Nat.cast_one, one_mul, zero_mul, Real.sin_zero,
    mul_zero, add_zero]
  field_simp [hs]

private lemma seqW_one (φ : ℝ) (hs : Real.sin φ ≠ 0) :
    seqW φ 1 = 4 * Real.cos φ - 16 * Real.cos φ ^ 3 + 32 * Real.cos φ ^ 5 := by
  simp only [seqW, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, one_mul, Real.sin_two_mul]
  field_simp [hs]
  ring

private lemma den_mul_seqU_eq_seqW_add_seqV {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3)) (m : ℕ) :
    let c := Real.cos φ; let a := 4 * c ^ 2 - 1; let R := Real.sqrt (Real.sqrt a)
    let w := 4 * c * (1 - 2 * c ^ 2) / R ^ 3
    4 * (1 - 4 * c ^ 2 + 12 * c ^ 4) * (R ^ m * threeTermRecSeq (1 : ℝ) w 4 3 m) =
      seqW φ m + seqV c m := by
  intro c a R w
  obtain ⟨hc1, hc2⟩ := cos_mem_Ioo_of_mem_Ioo hφ
  have ha_pos : 0 < a := by dsimp [a, c]; nlinarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha_pos)
  have hR4 : R ^ 4 = a := by
    dsimp [R]
    rw [show (Real.sqrt (Real.sqrt a)) ^ 4 = ((Real.sqrt (Real.sqrt a)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg a), Real.sq_sqrt ha_pos.le]
  have hwR3 : w * R ^ 3 = 4 * c * (1 - 2 * c ^ 2) := div_mul_cancel₀ _ (pow_ne_zero 3 hR_pos.ne')
  have hs_ne : Real.sin φ ≠ 0 := (sin_pos_of_mem_Ioo hφ).ne'
  set U : ℕ → ℝ := fun k ↦ R ^ k * threeTermRecSeq (1 : ℝ) w 4 3 k
  have hU0 : U 0 = 1 := by simp [U]
  have hU1 : U 1 = 0 := by
    simp [U, threeTermRecSeq_of_pos_of_lt (by decide : 0 < 1) (by decide : 1 < 3)
      (by decide : 1 < 4)]
  have hU2 : U 2 = 0 := by
    simp [U, threeTermRecSeq_of_pos_of_lt (by decide : 0 < 2) (by decide : 2 < 3)
      (by decide : 2 < 4)]
  have hU3 : U 3 = -4 * c * (1 - 2 * c ^ 2) := by
    have hP3 : threeTermRecSeq (1 : ℝ) w 4 3 3 = -w := by
      rw [threeTermRecSeq_of_le_of_lt (by decide : 1 ≤ 3) le_rfl (by decide : 3 < 4),
        Nat.sub_self, threeTermRecSeq_zero, mul_one]
    dsimp [U]; rw [hP3, mul_neg, mul_comm (R ^ 3) w, hwR3]; ring
  have hU_rec : ∀ k : ℕ, U (k + 4) + 4 * c * (1 - 2 * c ^ 2) * U (k + 1) + a * U k = 0 := by
    intro k
    have hrec := threeTermRecSeq_add_recurrence (1 : ℝ) w (k := 4) (l := 3)
      (by decide) (by decide) k
    simp only [show k + 4 - 3 = k + 1 by omega, one_mul] at hrec
    have h1 : U (k + 4) + 4 * c * (1 - 2 * c ^ 2) * U (k + 1) + a * U k = R ^ (k + 4) *
        (threeTermRecSeq (1 : ℝ) w 4 3 (k + 4) + w * threeTermRecSeq (1 : ℝ) w 4 3 (k + 1) +
          threeTermRecSeq (1 : ℝ) w 4 3 k) := by dsimp [U]; rw [← hwR3, ← hR4]; ring
    rw [h1, hrec, mul_zero]
  have hW0 : seqW φ 0 = 2 - 4 * c ^ 2 + 16 * c ^ 4 := seqW_zero φ hs_ne
  have hW1 : seqW φ 1 = 4 * c - 16 * c ^ 3 + 32 * c ^ 5 := seqW_one φ hs_ne
  have hW2 : seqW φ 2 = -2 + 12 * c ^ 2 - 48 * c ^ 4 + 64 * c ^ 6 := by
    rw [seqW_rec, hW1, hW0]; dsimp [c]; ring
  have hW3 : seqW φ 3 = -8 * c + 40 * c ^ 3 - 128 * c ^ 5 + 128 * c ^ 7 := by
    rw [seqW_rec, hW2, hW1]; dsimp [c]; ring
  have hV0 : seqV c 0 = 2 - 12 * c ^ 2 + 32 * c ^ 4 := rfl
  have hV1 : seqV c 1 = -4 * c + 16 * c ^ 3 - 32 * c ^ 5 := rfl
  have hV2 : seqV c 2 = 2 - 12 * c ^ 2 + 48 * c ^ 4 - 64 * c ^ 6 := by
    rw [seqV_add_two, hV1, hV0]; ring
  have hV3 : seqV c 3 = -8 * c + 56 * c ^ 3 - 192 * c ^ 5 + 256 * c ^ 7 := by
    rw [seqV_add_two, hV2, hV1]; ring
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rcases m with _ | _ | _ | _ | k
      · change 4 * (1 - 4 * c ^ 2 + 12 * c ^ 4) * U 0 = seqW φ 0 + seqV c 0
        rw [hU0, hW0, hV0]; ring
      · change 4 * (1 - 4 * c ^ 2 + 12 * c ^ 4) * U 1 = seqW φ 1 + seqV c 1
        rw [hU1, hW1, hV1]; ring
      · change 4 * (1 - 4 * c ^ 2 + 12 * c ^ 4) * U 2 = seqW φ 2 + seqV c 2
        rw [hU2, hW2, hV2]; ring
      · change 4 * (1 - 4 * c ^ 2 + 12 * c ^ 4) * U 3 = seqW φ 3 + seqV c 3
        rw [hU3, hW3, hV3]; ring
      · have ih3 := ih (k + 1) (by omega); have ih0 := ih k (by omega)
        have hW4 : seqW φ (k + 4) + 4 * c * (1 - 2 * c ^ 2) * seqW φ (k + 1) +
            a * seqW φ k = 0 := by
          have hw2 := seqW_rec φ (k + 2)
          have hw1 := seqW_rec φ (k + 1)
          have hw0 := seqW_rec φ k
          dsimp [a, c] at hw2 hw1 hw0 ⊢
          linear_combination hw2 + 2 * Real.cos φ * hw1 + (4 * Real.cos φ ^ 2 - 1) * hw0
        have hV4 : seqV c (k + 4) + 4 * c * (1 - 2 * c ^ 2) * seqV c (k + 1) +
            a * seqV c k = 0 := by
          have hv2 := seqV_add_two c (k + 2)
          have hv1 := seqV_add_two c (k + 1)
          have hv0 := seqV_add_two c k
          dsimp [a]; linear_combination hv2 - 2 * c * hv1 + hv0
        change 4 * (1 - 4 * c ^ 2 + 12 * c ^ 4) * U (k + 4) = seqW φ (k + 4) + seqV c (k + 4)
        linear_combination 4 * (1 - 4 * c ^ 2 + 12 * c ^ 4) * hU_rec k -
          4 * c * (1 - 2 * c ^ 2) * ih3 - a * ih0 - hW4 - hV4

private lemma sin_nat_mul_pi_sub (k : ℕ) (x : ℝ) :
    Real.sin ((k : ℝ) * Real.pi - x) = (-1 : ℝ) ^ (k + 1) * Real.sin x := by
  rw [Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_mul, zero_sub, pow_succ',
    neg_one_mul, neg_mul]

private lemma seqW_at_sample {n k : ℕ} (hlow : n + 3 < 4 * k) (hhigh : 3 * k < n + 3) :
    seqW ((k : ℝ) * Real.pi / (n + 3)) n =
      (-1 : ℝ) ^ (k + 1) * (4 * Real.cos ((k : ℝ) * Real.pi / (n + 3))) := by
  set φ : ℝ := (k : ℝ) * Real.pi / (n + 3); set c : ℝ := Real.cos φ
  have hpi : 0 < Real.pi := Real.pi_pos; have hn3_pos : (0 : ℝ) < n + 3 := by positivity
  have hφ : φ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3) := by
    refine ⟨?_, ?_⟩
    · rw [div_lt_div_iff₀ (by norm_num) hn3_pos]
      have : (n + 3 : ℝ) < 4 * k := by exact_mod_cast hlow
      nlinarith
    · rw [div_lt_div_iff₀ hn3_pos (by norm_num)]
      have : (3 * k : ℝ) < n + 3 := by exact_mod_cast hhigh
      nlinarith
  have hs_ne : Real.sin φ ≠ 0 := (sin_pos_of_mem_Ioo hφ).ne'
  have hkpi1 : (((n + 1 : ℕ) : ℝ) * φ) = (k : ℝ) * Real.pi - 2 * φ := by
    dsimp [φ]; push_cast; field_simp [hn3_pos.ne']; ring
  have hkpi0 : (n : ℝ) * φ = (k : ℝ) * Real.pi - 3 * φ := by
    dsimp [φ]; field_simp [hn3_pos.ne']; ring
  have hsin3 : Real.sin (3 * φ) = Real.sin φ * (4 * c ^ 2 - 1) := by
    rw [show (3 : ℝ) * φ = 2 * φ + φ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    dsimp [c]; ring
  dsimp only [seqW]
  rw [hkpi1, hkpi0, sin_nat_mul_pi_sub, sin_nat_mul_pi_sub, Real.sin_two_mul, hsin3]
  field_simp [hs_ne]; dsimp [c]; ring

end GeneratingSplit

/-! ### Section 2: Uniform Bound `|seqV c n| < 4 * c` for `n ≥ 12` -/

section SeqVBound

private lemma seqV_zero_pos (c : ℝ) : 0 < seqV c 0 := by
  change 0 < 2 - 12 * c ^ 2 + 32 * c ^ 4
  nlinarith [sq_nonneg (8 * c ^ 2 - 3 / 2)]

private lemma seqV_one_add_mul (c : ℝ) :
    seqV c 1 + c * seqV c 0 = -2 * c * (1 - 2 * c ^ 2) := by
  change (-4 * c + 16 * c ^ 3 - 32 * c ^ 5) + c * (2 - 12 * c ^ 2 + 32 * c ^ 4) =
    -2 * c * (1 - 2 * c ^ 2)
  ring

private lemma seqV_disc_identity (c : ℝ) :
    (1 - 3 * c ^ 2) * seqV c 0 ^ 2 - (2 * c * (1 - 2 * c ^ 2)) ^ 2 =
      -4 * (4 * c ^ 2 - 1) ^ 3 * (12 * c ^ 4 - 4 * c ^ 2 + 1) := by
  change (1 - 3 * c ^ 2) * (2 - 12 * c ^ 2 + 32 * c ^ 4) ^ 2 -
      (2 * c * (1 - 2 * c ^ 2)) ^ 2 =
    -4 * (4 * c ^ 2 - 1) ^ 3 * (12 * c ^ 4 - 4 * c ^ 2 + 1)
  ring

private lemma twoStepRec_rep {E : Type*} [CommRing E] (u : ℕ → E) (r₁ r₂ : E)
    (hrec : ∀ m, u (m + 2) = (r₁ + r₂) * u (m + 1) - (r₁ * r₂) * u m) (n : ℕ) :
    u n = r₁ ^ n * u 0 +
      (∑ j ∈ Finset.range n, r₁ ^ (n - 1 - j) * r₂ ^ j) * (u 1 - r₁ * u 0) := by
  have hdiff : ∀ m, u (m + 1) - r₁ * u m = r₂ ^ m * (u 1 - r₁ * u 0) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ']; linear_combination hrec m + r₂ * ih
  induction n with
  | zero => simp
  | succ n ih =>
      have hsum : r₁ * (∑ j ∈ Finset.range n, r₁ ^ (n - 1 - j) * r₂ ^ j) + r₂ ^ n =
          ∑ j ∈ Finset.range (n + 1), r₁ ^ (n - j) * r₂ ^ j := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j < n := Finset.mem_range.mp hj
        rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ', mul_assoc]
      simp only [Nat.add_sub_cancel]
      rw [← hsum]
      linear_combination r₁ * ih + hdiff n

private lemma seqV_real_rep (c : ℝ) (hc : 3 * c ^ 2 ≤ 1) (n : ℕ) :
    let d := Real.sqrt (1 - 3 * c ^ 2); let r₁ := -c - d; let r₂ := -c + d
    seqV c n = r₁ ^ n * seqV c 0 +
      (∑ j ∈ Finset.range n, r₁ ^ (n - 1 - j) * r₂ ^ j) * (seqV c 1 - r₁ * seqV c 0) := by
  intro d r₁ r₂
  have hd2 : d ^ 2 = 1 - 3 * c ^ 2 := Real.sq_sqrt (by linarith)
  refine twoStepRec_rep (seqV c) r₁ r₂ (fun m ↦ ?_) n
  have hr := seqV_add_two c m
  have hs : r₁ + r₂ = -2 * c := by dsimp [r₁, r₂]; ring
  have hp : r₁ * r₂ = 4 * c ^ 2 - 1 := by dsimp [r₁, r₂]; linear_combination -hd2
  linear_combination hr - seqV c (m + 1) * hs + seqV c m * hp

private lemma seqV_complex_rep (c : ℝ) (hc : 1 < 3 * c ^ 2) (n : ℕ) :
    let ζ : ℂ := (-c : ℂ) + Complex.I * (Real.sqrt (3 * c ^ 2 - 1) : ℂ)
    (seqV c n : ℂ) = (star ζ) ^ n * (seqV c 0 : ℂ) +
      (∑ j ∈ Finset.range n, (star ζ) ^ (n - 1 - j) * ζ ^ j) *
        ((seqV c 1 : ℂ) - star ζ * (seqV c 0 : ℂ)) := by
  intro ζ
  have hb2 : Real.sqrt (3 * c ^ 2 - 1) ^ 2 = 3 * c ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have hstar : star ζ = (-c : ℂ) - Complex.I * (Real.sqrt (3 * c ^ 2 - 1) : ℂ) := by
    simp [ζ, Complex.conj_ofReal]; ring
  have hsum : star ζ + ζ = (-2 * c : ℂ) := by rw [hstar]; dsimp [ζ]; ring
  have hprod : star ζ * ζ = 4 * (c : ℂ) ^ 2 - 1 := by
    have hb2C : (Real.sqrt (3 * c ^ 2 - 1) : ℂ) ^ 2 = 3 * (c : ℂ) ^ 2 - 1 := by exact_mod_cast hb2
    rw [hstar]; dsimp [ζ]
    linear_combination -(Real.sqrt (3 * c ^ 2 - 1) : ℂ) ^ 2 * Complex.I_sq + hb2C
  refine twoStepRec_rep (fun m ↦ (seqV c m : ℂ)) (star ζ) ζ (fun m ↦ ?_) n
  have hrec : (seqV c (m + 2) : ℂ) =
      (-2 * c : ℂ) * (seqV c (m + 1) : ℂ) - (4 * (c : ℂ) ^ 2 - 1) * (seqV c m : ℂ) := by
    rw [seqV_add_two]; push_cast; ring
  linear_combination hrec - (seqV c (m + 1) : ℂ) * hsum + (seqV c m : ℂ) * hprod

private lemma real_root_bounds {c : ℝ} (hc0 : 1 / 2 < c) (hc1 : 3 * c ^ 2 ≤ 1) :
    let d := Real.sqrt (1 - 3 * c ^ 2)
    0 ≤ d ∧ d < c ∧ c + d < 1 ∧ |(-c - d)| = c + d ∧ |(-c + d)| ≤ c + d ∧
      0 ≤ d * seqV c 0 ∧ d * seqV c 0 < 2 * c * (1 - 2 * c ^ 2) ∧
      |seqV c 1 - (-c - d) * seqV c 0| = 2 * c * (1 - 2 * c ^ 2) - d * seqV c 0 := by
  intro d
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = 1 - 3 * c ^ 2 := Real.sq_sqrt (by linarith)
  have hdc : d < c := by nlinarith only [hd2, hc0]
  have hcd1 : c + d < 1 := by
    have h1c : 0 < 1 - c := by nlinarith only [hc0, hc1]
    have hsq : d ^ 2 < (1 - c) ^ 2 := by nlinarith only [hd2, hc0, hc1]
    nlinarith only [hd0, h1c, hsq]
  have hV0 : 0 < seqV c 0 := seqV_zero_pos c
  have h2c_pos : 0 < 2 * c * (1 - 2 * c ^ 2) := by nlinarith only [hc0, hc1]
  have hdisc : (d * seqV c 0) ^ 2 < (2 * c * (1 - 2 * c ^ 2)) ^ 2 := by
    have hid := seqV_disc_identity c
    have h4c : 0 < 4 * c ^ 2 - 1 := by nlinarith only [hc0]
    have hq : 0 < 12 * c ^ 4 - 4 * c ^ 2 + 1 := by nlinarith only [sq_nonneg (2 * c ^ 2 - 1 / 3)]
    have hmul : 0 < 4 * (4 * c ^ 2 - 1) ^ 3 * (12 * c ^ 4 - 4 * c ^ 2 + 1) := by positivity
    rw [mul_pow, hd2]; linarith
  have hdV0_lt : d * seqV c 0 < 2 * c * (1 - 2 * c ^ 2) := by
    nlinarith only [mul_nonneg hd0 hV0.le, h2c_pos, hdisc]
  have hdiff_eq : seqV c 1 - (-c - d) * seqV c 0 = d * seqV c 0 - 2 * c * (1 - 2 * c ^ 2) := by
    linear_combination seqV_one_add_mul c
  exact ⟨hd0, hdc, hcd1, by rw [abs_of_neg (by linarith)]; ring,
    by rw [abs_of_nonpos (by linarith)]; linarith, mul_nonneg hd0 hV0.le, hdV0_lt,
    by rw [hdiff_eq, abs_of_neg (by linarith)]; ring⟩

private lemma nat_mul_pow_le_twelve {B : ℝ} (hB0 : 0 ≤ B) (hB1 : 13 / 12 * B ≤ 1)
    {n : ℕ} (hn : 12 ≤ n) : (n : ℝ) * B ^ (n - 1) ≤ 12 * B ^ 11 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      have hstep : ((k + 1 : ℕ) : ℝ) * B ^ k ≤ (k : ℝ) * B ^ (k - 1) := by
        have hk_pow : B ^ k = B ^ (k - 1) * B := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast hk
        have hlin : ((k + 1 : ℕ) : ℝ) * B ≤ (k : ℝ) := by push_cast; nlinarith only [hk12, hB0, hB1]
        calc ((k + 1 : ℕ) : ℝ) * B ^ k
            = ((k + 1 : ℕ) : ℝ) * B * B ^ (k - 1) := by rw [hk_pow]; ring
          _ ≤ (k : ℝ) * B ^ (k - 1) := mul_le_mul_of_nonneg_right hlin (pow_nonneg hB0 _)
      exact hstep.trans ih

private lemma norm_sum_pow_mul_le {E : Type*} [NormedField E] {a b : E} {B : ℝ}
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hB1 : B ≤ 1) (hB13 : 13 / 12 * B ≤ 1)
    {v0 v1 : E} {V0 V1 : ℝ} (hv0 : ‖v0‖ ≤ V0) (hv1 : ‖v1‖ ≤ V1)
    {n : ℕ} (hn : 12 ≤ n) :
    ‖a ^ n * v0 + (∑ j ∈ Finset.range n, a ^ (n - 1 - j) * b ^ j) * v1‖ ≤
      B ^ 12 * V0 + 12 * B ^ 11 * V1 := by
  have hB0 : 0 ≤ B := (norm_nonneg a).trans ha
  have htri : ‖a ^ n * v0 + (∑ j ∈ Finset.range n, a ^ (n - 1 - j) * b ^ j) * v1‖ ≤
      ‖a ^ n‖ * ‖v0‖ + ‖∑ j ∈ Finset.range n, a ^ (n - 1 - j) * b ^ j‖ * ‖v1‖ := by
    simpa [norm_mul] using norm_add_le (a ^ n * v0)
      ((∑ j ∈ Finset.range n, a ^ (n - 1 - j) * b ^ j) * v1)
  have hpow : ‖a ^ n‖ ≤ B ^ 12 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ha n).trans (pow_le_pow_of_le_one hB0 hB1 hn)
  have hsum : ‖∑ j ∈ Finset.range n, a ^ (n - 1 - j) * b ^ j‖ ≤ (n : ℝ) * B ^ (n - 1) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range n, ‖a ^ (n - 1 - j) * b ^ j‖
        ≤ ∑ _j ∈ Finset.range n, B ^ (n - 1) := Finset.sum_le_sum fun j hj ↦ by
          have hjn : j < n := Finset.mem_range.mp hj
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖a‖ ^ (n - 1 - j) * ‖b‖ ^ j ≤ B ^ (n - 1 - j) * B ^ j :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _)
                  (pow_le_pow_left₀ (norm_nonneg _) hb _) (pow_nonneg (norm_nonneg _) _)
                  (pow_nonneg hB0 _)
            _ = B ^ (n - 1) := by rw [← pow_add, show n - 1 - j + j = n - 1 by omega]
      _ = (n : ℝ) * B ^ (n - 1) := by simp
  have h1 : ‖a ^ n‖ * ‖v0‖ ≤ B ^ 12 * V0 := mul_le_mul hpow hv0 (norm_nonneg _) (pow_nonneg hB0 _)
  have h2 : ‖∑ j ∈ Finset.range n, a ^ (n - 1 - j) * b ^ j‖ * ‖v1‖ ≤ 12 * B ^ 11 * V1 :=
    mul_le_mul (hsum.trans (nat_mul_pow_le_twelve hB0 hB13 hn)) hv1 (norm_nonneg _) (by positivity)
  linarith

private lemma abs_seqV_lt_regime1 {c : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ 14 / 25) (n : ℕ) :
    |seqV c n| < 4 * c := by
  have hc3 : 3 * c ^ 2 ≤ 1 := by nlinarith only [hc0, hc1]
  set d := Real.sqrt (1 - 3 * c ^ 2); set r₁ := -c - d; set r₂ := -c + d
  obtain ⟨hd0, hdc, hcd1, hr1, hr2, hdV0_nn, hdV0_lt, habs_diff⟩ := real_root_bounds hc0 hc3
  have hd2 : d ^ 2 = 1 - 3 * c ^ 2 := Real.sq_sqrt (by linarith)
  have hV0_pos : 0 < seqV c 0 := seqV_zero_pos c
  have h1r : 0 < 1 - (c + d) := by linarith
  have hsum_le : |∑ j ∈ Finset.range n, r₁ ^ (n - 1 - j) * r₂ ^ j| ≤ 1 / (1 - (c + d)) := by
    have htri := Finset.abs_sum_le_sum_abs (fun j ↦ r₁ ^ (n - 1 - j) * r₂ ^ j) (Finset.range n)
    have hterm : ∑ j ∈ Finset.range n, |r₁ ^ (n - 1 - j) * r₂ ^ j| ≤
        ∑ j ∈ Finset.range n, (c + d) ^ (n - 1 - j) := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul, abs_pow, abs_pow, hr1]
      exact mul_le_of_le_one_right (pow_nonneg (by linarith) _)
        (pow_le_one₀ (abs_nonneg _) (by linarith))
    have hgeom : ∑ k ∈ Finset.range n, (c + d) ^ k ≤ 1 / (1 - (c + d)) := by
      rw [le_div_iff₀ h1r, geom_sum_mul_neg]; linarith [pow_nonneg (show 0 ≤ c + d by linarith) n]
    rw [← Finset.sum_range_reflect (fun k ↦ (c + d) ^ k) n] at hgeom
    exact htri.trans (hterm.trans hgeom)
  have hbound :
      |seqV c n| ≤ seqV c 0 + (2 * c * (1 - 2 * c ^ 2) - d * seqV c 0) / (1 - (c + d)) := by
    rw [seqV_real_rep c hc3 n]
    have htri := abs_add_le (r₁ ^ n * seqV c 0)
      ((∑ j ∈ Finset.range n, r₁ ^ (n - 1 - j) * r₂ ^ j) * (seqV c 1 - r₁ * seqV c 0))
    rw [abs_mul, abs_mul, abs_of_pos hV0_pos, abs_pow, hr1, habs_diff] at htri
    have h1 : (c + d) ^ n * seqV c 0 ≤ seqV c 0 := by
      nlinarith only [pow_le_one₀ (show 0 ≤ c + d by linarith) hcd1.le (n := n), hV0_pos]
    have h2 : |∑ j ∈ Finset.range n, r₁ ^ (n - 1 - j) * r₂ ^ j| *
          (2 * c * (1 - 2 * c ^ 2) - d * seqV c 0) ≤
        (2 * c * (1 - 2 * c ^ 2) - d * seqV c 0) / (1 - (c + d)) := by
      rw [← one_div_mul_eq_div]
      exact mul_le_mul_of_nonneg_right hsum_le (by linarith)
    linarith
  have h1c_d_pos : 0 < 1 - c + d := by linarith
  have hdenom_id : (1 - (c + d)) * (1 - c + d) = 2 * c * (2 * c - 1) := by linear_combination -hd2
  have hnum_id :
      (2 * c * (1 - 2 * c ^ 2) - d * seqV c 0) * (2 * c * (1 - 2 * c ^ 2) + d * seqV c 0) =
      4 * (2 * c - 1) ^ 3 * (2 * c + 1) ^ 3 * (12 * c ^ 4 - 4 * c ^ 2 + 1) := by
    linear_combination -seqV_disc_identity c - (seqV c 0) ^ 2 * hd2
  have hV0_id : seqV c 0 = 1 + (4 * c ^ 2 - 1) * (8 * c ^ 2 - 1) := by
    change 2 - 12 * c ^ 2 + 32 * c ^ 4 = _; ring
  have h4c_pos : 0 < 4 * c ^ 2 - 1 := by nlinarith only [hc0]
  have h8c_pos : 0 < 8 * c ^ 2 - 1 := by nlinarith only [hc0]
  have hV0_gt1 : 1 < seqV c 0 := by rw [hV0_id]; nlinarith only [h4c_pos, h8c_pos]
  have h2c_1 : 0 < 2 * c - 1 := by linarith
  have hsum_denom_pos : 0 < 2 * c * (1 - 2 * c ^ 2) + d * seqV c 0 := by
    nlinarith only [hc0, hc3, hd0, hV0_pos]
  have hfrac_eq : (2 * c * (1 - 2 * c ^ 2) - d * seqV c 0) / (1 - (c + d)) =
      (1 - c + d) * 4 * (2 * c - 1) ^ 2 * (2 * c + 1) ^ 3 * (12 * c ^ 4 - 4 * c ^ 2 + 1) /
        (2 * c * (2 * c * (1 - 2 * c ^ 2) + d * seqV c 0)) := by
    rw [div_eq_div_iff h1r.ne' (by positivity)]
    have h1 : (2 * c * (1 - 2 * c ^ 2) - d * seqV c 0) *
        (2 * c * (2 * c * (1 - 2 * c ^ 2) + d * seqV c 0)) =
        2 * c * ((2 * c * (1 - 2 * c ^ 2) - d * seqV c 0) *
          (2 * c * (1 - 2 * c ^ 2) + d * seqV c 0)) := by ring
    rw [h1, hnum_id]
    linear_combination
      -4 * (2 * c - 1) ^ 2 * (2 * c + 1) ^ 3 * (12 * c ^ 4 - 4 * c ^ 2 + 1) * hdenom_id
  have hq_le1 : 12 * c ^ 4 - 4 * c ^ 2 + 1 ≤ 1 := by nlinarith only [hc0, hc3]
  have hq_nn : 0 ≤ 12 * c ^ 4 - 4 * c ^ 2 + 1 := by nlinarith only [sq_nonneg (2 * c ^ 2 - 1 / 3)]
  have h2c_pos : 0 ≤ 2 * c + 1 := by linarith
  rcases le_or_gt c (27 / 50) with hc_lo | hc_hi
  · have hd_lo : 7 / 20 ≤ d := by
      have hsq : (7 / 20 : ℝ) ^ 2 ≤ d ^ 2 := by rw [hd2]; nlinarith only [hc0, hc_lo]
      nlinarith only [hd0, hsq]
    have h1cd_lt1 : 1 - c + d < 1 := by
      have hsq : d ^ 2 < c ^ 2 := by rw [hd2]; nlinarith only [hc0]
      nlinarith only [hd0, hc0, hsq]
    have hV0_le : seqV c 0 ≤ 123 / 100 := by
      rw [hV0_id]
      have h1 : 4 * c ^ 2 - 1 ≤ 21 / 125 := by nlinarith only [hc0, hc_lo]
      have h2 : 8 * c ^ 2 - 1 ≤ 167 / 125 := by nlinarith only [hc0, hc_lo]
      nlinarith only [h1, h2, h4c_pos, h8c_pos]
    have hden_lo : 3 / 4 < 2 * c * (2 * c * (1 - 2 * c ^ 2) + d * seqV c 0) := by
      have h12c : 41 / 100 < 1 - 2 * c ^ 2 := by nlinarith only [hc0, hc_lo]
      have hds : 7 / 20 < d * seqV c 0 := by nlinarith only [hd_lo, hV0_gt1]
      nlinarith only [hc0, h12c, hds]
    have hpoly : 4 * (2 * c - 1) ^ 2 * (2 * c + 1) ^ 3 ≤ 24 / 100 := by
      have hmul := mul_le_mul (pow_le_pow_left₀ h2c_1.le (by linarith : 2 * c - 1 ≤ 2 / 25) 2)
        (pow_le_pow_left₀ h2c_pos (by linarith : 2 * c + 1 ≤ 52 / 25) 3) (pow_nonneg h2c_pos 3)
        (by positivity)
      linarith
    have hnum_le : (1 - c + d) * 4 * (2 * c - 1) ^ 2 * (2 * c + 1) ^ 3 *
        (12 * c ^ 4 - 4 * c ^ 2 + 1) ≤ 24 / 100 := by
      have hpoly_nn : 0 ≤ 4 * (2 * c - 1) ^ 2 * (2 * c + 1) ^ 3 := by positivity
      calc (1 - c + d) * 4 * (2 * c - 1) ^ 2 * (2 * c + 1) ^ 3 * (12 * c ^ 4 - 4 * c ^ 2 + 1)
          = (1 - c + d) * (4 * (2 * c - 1) ^ 2 * (2 * c + 1) ^ 3) *
              (12 * c ^ 4 - 4 * c ^ 2 + 1) := by ring
        _ ≤ 1 * (24 / 100) * 1 := by gcongr
        _ = 24 / 100 := by ring
    have hfrac_lt : (2 * c * (1 - 2 * c ^ 2) - d * seqV c 0) / (1 - (c + d)) < 1 / 3 := by
      rw [hfrac_eq, div_lt_iff₀ (by positivity)]; nlinarith only [hden_lo, hnum_le]
    linarith
  · have hd_lo : 6 / 25 ≤ d := by
      have hsq : (6 / 25 : ℝ) ^ 2 ≤ d ^ 2 := by rw [hd2]; nlinarith only [hc0, hc1]
      nlinarith only [hd0, hsq]
    have hd_hi : d < 9 / 25 := by
      have hsq : d ^ 2 < (9 / 25 : ℝ) ^ 2 := by rw [hd2]; nlinarith only [hc_hi]
      nlinarith only [hd0, hsq]
    have h1cd_lt : 1 - c + d < 41 / 50 := by linarith
    have hV0_le : seqV c 0 ≤ 139 / 100 := by
      rw [hV0_id]
      have h1 : 4 * c ^ 2 - 1 ≤ 159 / 625 := by nlinarith only [hc0, hc1]
      have h2 : 8 * c ^ 2 - 1 ≤ 943 / 625 := by nlinarith only [hc0, hc1]
      nlinarith only [h1, h2, h4c_pos, h8c_pos]
    have hden_lo : 17 / 25 < 2 * c * (2 * c * (1 - 2 * c ^ 2) + d * seqV c 0) := by
      have h12c : 37 / 100 < 1 - 2 * c ^ 2 := by nlinarith only [hc0, hc1]
      have hds : 6 / 25 < d * seqV c 0 := by nlinarith only [hd_lo, hV0_gt1]
      nlinarith only [hc_hi, h12c, hds]
    have hpoly : 4 * (2 * c - 1) ^ 2 * (2 * c + 1) ^ 3 ≤ 11 / 20 := by
      have hmul := mul_le_mul (pow_le_pow_left₀ h2c_1.le (by linarith : 2 * c - 1 ≤ 3 / 25) 2)
        (pow_le_pow_left₀ h2c_pos (by linarith : 2 * c + 1 ≤ 53 / 25) 3) (pow_nonneg h2c_pos 3)
        (by positivity)
      linarith
    have hnum_lt : (1 - c + d) * 4 * (2 * c - 1) ^ 2 * (2 * c + 1) ^ 3 *
        (12 * c ^ 4 - 4 * c ^ 2 + 1) < 91 / 200 := by
      have hpoly_nn : 0 ≤ 4 * (2 * c - 1) ^ 2 * (2 * c + 1) ^ 3 := by positivity
      calc (1 - c + d) * 4 * (2 * c - 1) ^ 2 * (2 * c + 1) ^ 3 * (12 * c ^ 4 - 4 * c ^ 2 + 1)
          = (1 - c + d) * (4 * (2 * c - 1) ^ 2 * (2 * c + 1) ^ 3) *
              (12 * c ^ 4 - 4 * c ^ 2 + 1) := by ring
        _ ≤ (41 / 50) * (11 / 20) * 1 := by gcongr
        _ < 91 / 200 := by norm_num
    have hfrac_lt : (2 * c * (1 - 2 * c ^ 2) - d * seqV c 0) / (1 - (c + d)) < 7 / 10 := by
      rw [hfrac_eq, div_lt_iff₀ (by positivity)]; nlinarith only [hden_lo, hnum_lt]
    linarith

private lemma abs_seqV_lt_regime2 {c : ℝ} (hc0 : 14 / 25 < c) (hc1 : 3 * c ^ 2 ≤ 1)
    {n : ℕ} (hn : 12 ≤ n) : |seqV c n| < 4 * c := by
  have hc_half : 1 / 2 < c := by linarith
  have hc_hi : c < 29 / 50 := by nlinarith only [hc0, hc1]
  set d := Real.sqrt (1 - 3 * c ^ 2)
  set r₁ := -c - d
  set r₂ := -c + d
  obtain ⟨hd0, hdc, hcd1, hr1, hr2, hdV0_nn, hdV0_lt, habs_diff⟩ :=
    real_root_bounds hc_half hc1
  have hd2 : d ^ 2 = 1 - 3 * c ^ 2 := Real.sq_sqrt (by linarith)
  have hd_hi : d < 1 / 4 := by
    have hsq : d ^ 2 < (1 / 4 : ℝ) ^ 2 := by rw [hd2]; nlinarith only [hc0]
    nlinarith only [hd0, hsq]
  have hr_lt : c + d < 83 / 100 := by linarith
  have hV0_pos : 0 < seqV c 0 := seqV_zero_pos c
  have hV0_le : ‖seqV c 0‖ ≤ 8 / 5 := by
    rw [Real.norm_eq_abs, abs_of_pos hV0_pos]
    change 2 - 12 * c ^ 2 + 32 * c ^ 4 ≤ 8 / 5
    nlinarith only [hc0, hc1]
  have hdiff_le : ‖seqV c 1 - r₁ * seqV c 0‖ ≤ 4 / 5 := by
    rw [Real.norm_eq_abs, habs_diff]
    have h2c : 2 * c * (1 - 2 * c ^ 2) ≤ 4 / 5 := by nlinarith only [hc0, hc1]
    linarith
  have hbd := norm_sum_pow_mul_le (a := r₁) (b := r₂) (B := 83 / 100)
    (by rw [Real.norm_eq_abs, hr1]; exact hr_lt.le)
    (by rw [Real.norm_eq_abs]; exact hr2.trans hr_lt.le) (by norm_num) (by norm_num)
    hV0_le hdiff_le hn
  rw [← seqV_real_rep c hc1 n, Real.norm_eq_abs] at hbd
  have hnum : (83 / 100 : ℝ) ^ 12 * (8 / 5) + 12 * (83 / 100 : ℝ) ^ 11 * (4 / 5) < 2 := by
    norm_num
  linarith

private lemma seqV_complex_diff0_normSq (c : ℝ) (hc : 1 < 3 * c ^ 2) :
    let ζ : ℂ := (-c : ℂ) + Complex.I * (Real.sqrt (3 * c ^ 2 - 1) : ℂ)
    Complex.normSq ((seqV c 1 : ℂ) - star ζ * (seqV c 0 : ℂ)) =
      4 * (4 * c ^ 2 - 1) ^ 3 * (12 * c ^ 4 - 4 * c ^ 2 + 1) := by
  intro ζ
  set b := Real.sqrt (3 * c ^ 2 - 1)
  have hb2 : b ^ 2 = 3 * c ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have hstar : star ζ = (-c : ℂ) - Complex.I * (b : ℂ) := by
    simp [ζ, b, Complex.conj_ofReal]
    ring
  have hre : ((seqV c 1 : ℂ) - star ζ * (seqV c 0 : ℂ)).re = -2 * c * (1 - 2 * c ^ 2) := by
    rw [hstar]
    simp
    linear_combination seqV_one_add_mul c
  have him : ((seqV c 1 : ℂ) - star ζ * (seqV c 0 : ℂ)).im = b * seqV c 0 := by
    rw [hstar]
    simp
  rw [Complex.normSq_apply, hre, him]
  have hdisc := seqV_disc_identity c
  linear_combination (seqV c 0) ^ 2 * hb2 - hdisc

private lemma abs_seqV_lt_regime3 {c : ℝ} (hc0 : 1 < 3 * c ^ 2) (hc1 : c ^ 2 ≤ 7 / 20)
    (hcpos : 0 < c) {n : ℕ} (hn : 12 ≤ n) : |seqV c n| < 4 * c := by
  have hc_lo : 1 / 2 < c := by nlinarith
  set ζ : ℂ := (-c : ℂ) + Complex.I * (Real.sqrt (3 * c ^ 2 - 1) : ℂ)
  have hb2 : Real.sqrt (3 * c ^ 2 - 1) ^ 2 = 3 * c ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have hζ_normSq : Complex.normSq ζ = 4 * c ^ 2 - 1 := by
    rw [Complex.normSq_apply]
    simp only [ζ, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.neg_im, neg_zero, Complex.mul_im, one_mul, zero_add]
    nlinarith
  have hζ_norm : ‖ζ‖ ≤ 16 / 25 := by
    have hns : ‖ζ‖ ^ 2 ≤ (16 / 25 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hζ_normSq]
      linarith
    nlinarith [norm_nonneg ζ]
  have hstar_norm : ‖star ζ‖ ≤ 16 / 25 := by simpa [norm_star] using hζ_norm
  have hV0_pos : 0 < seqV c 0 := seqV_zero_pos c
  have hV0_norm : ‖(seqV c 0 : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV0_pos]
    change 2 - 12 * c ^ 2 + 32 * c ^ 4 ≤ 2
    nlinarith
  have hdiff_norm : ‖(seqV c 1 : ℂ) - star ζ * (seqV c 0 : ℂ)‖ ≤ 1 := by
    have ha_nn : 0 ≤ 4 * c ^ 2 - 1 := by linarith
    have ha_le : 4 * c ^ 2 - 1 ≤ 2 / 5 := by linarith
    have hq_nn : 0 ≤ 12 * c ^ 4 - 4 * c ^ 2 + 1 := by nlinarith [sq_nonneg (2 * c ^ 2 - 1 / 3)]
    have hq_le : 12 * c ^ 4 - 4 * c ^ 2 + 1 ≤ 11 / 10 := by nlinarith
    have hns : ‖(seqV c 1 : ℂ) - star ζ * (seqV c 0 : ℂ)‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, seqV_complex_diff0_normSq c hc0]
      calc 4 * (4 * c ^ 2 - 1) ^ 3 * (12 * c ^ 4 - 4 * c ^ 2 + 1)
          ≤ 4 * (2 / 5 : ℝ) ^ 3 * (11 / 10 : ℝ) := by gcongr
        _ ≤ 1 := by norm_num
    nlinarith [norm_nonneg ((seqV c 1 : ℂ) - star ζ * (seqV c 0 : ℂ))]
  have hbd := norm_sum_pow_mul_le (a := star ζ) (b := ζ) (B := 16 / 25)
    hstar_norm hζ_norm (by norm_num) (by norm_num) hV0_norm hdiff_norm hn
  rw [← seqV_complex_rep c hc0 n, Complex.norm_real, Real.norm_eq_abs] at hbd
  have hnum : (16 / 25 : ℝ) ^ 12 * 2 + 12 * (16 / 25 : ℝ) ^ 11 * 1 < 2 := by norm_num
  linarith

private lemma abs_seqV_lt_regime4 {c : ℝ} (hc0 : 7 / 20 < c ^ 2) (hc1 : c ^ 2 < 1 / 2)
    (hcpos : 0 < c) {n : ℕ} (hn : 12 ≤ n) (ha_le : 4 * c ^ 2 - 1 ≤ (n + 1 : ℝ) / (n + 3)) :
    |seqV c n| < 4 * c := by
  set a : ℝ := 4 * c ^ 2 - 1
  have ha_pos : 0 < a := by dsimp [a]; linarith
  set Q : ℕ → ℝ := fun m ↦ seqV c (m + 1) ^ 2 + 2 * c * seqV c (m + 1) * seqV c m + a * seqV c m ^ 2
  have hQ_step : ∀ m : ℕ, Q (m + 1) = a * Q m := by
    intro m
    dsimp [Q]
    rw [seqV_add_two c m]
    dsimp [a]
    ring
  have hQ_pow : ∀ m : ℕ, Q m = a ^ m * Q 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [hQ_step, ih, pow_succ']; ring
  have hQ0 : Q 0 = 4 * a ^ 3 * (12 * c ^ 4 - 4 * c ^ 2 + 1) := by
    dsimp [Q, a]
    have h1 := seqV_one_add_mul c
    have hdisc := seqV_disc_identity c
    linear_combination (seqV c 1 + c * seqV c 0 + (-2 * c * (1 - 2 * c ^ 2))) * h1 - hdisc
  have hQ0_le : Q 0 ≤ 32 * c ^ 2 * (3 * c ^ 2 - 1) := by
    rw [hQ0]
    set s : ℝ := c ^ 2
    set t : ℝ := 1 / 2 - s
    set u : ℝ := s - 7 / 20
    have ht : 0 < t := by dsimp [t, s]; linarith
    have hu : 0 ≤ u := by dsimp [u, s]; linarith
    have hid : 32 * s * (3 * s - 1) - 4 * (4 * s - 1) ^ 3 * (12 * s ^ 2 - 4 * s + 1) =
        t * ((8 - 45 * t) ^ 2 + t ^ 2 * (383 / 25 + 17152 / 5 * u + 3072 * u ^ 2)) := by
      dsimp [t, u]
      ring
    have hrhs : 0 ≤ t * ((8 - 45 * t) ^ 2 +
        t ^ 2 * (383 / 25 + 17152 / 5 * u + 3072 * u ^ 2)) := by
      positivity
    dsimp [a]
    dsimp [s] at hid
    linarith
  have hcomp : a * Q (n - 1) =
      (a * seqV c (n - 1) + c * seqV c n) ^ 2 + (3 * c ^ 2 - 1) * seqV c n ^ 2 := by
    dsimp [Q]
    rw [show n - 1 + 1 = n by omega]
    dsimp [a]
    ring
  have hV_sq : (3 * c ^ 2 - 1) * seqV c n ^ 2 ≤ a ^ n * (32 * c ^ 2 * (3 * c ^ 2 - 1)) := by
    have hsq_nn : 0 ≤ (a * seqV c (n - 1) + c * seqV c n) ^ 2 := sq_nonneg _
    have hQa : a * Q (n - 1) = a ^ n * Q 0 := by
      rw [hQ_pow (n - 1), ← mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]
    have hmul : a ^ n * Q 0 ≤ a ^ n * (32 * c ^ 2 * (3 * c ^ 2 - 1)) :=
      mul_le_mul_of_nonneg_left hQ0_le (pow_nonneg ha_pos.le n)
    linarith
  have h3c : 0 < 3 * c ^ 2 - 1 := by linarith
  have hV_sq' : seqV c n ^ 2 ≤ 32 * c ^ 2 * a ^ n := by nlinarith
  have ha_pow_lt : a ^ n < 1 / 2 := by
    have hdiv : (n + 3 : ℝ) / (n + 1) = 1 + 2 / ((n : ℝ) + 1) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]
      ring
    have hbern : 1 + (n : ℝ) * (2 / ((n : ℝ) + 1)) ≤ (1 + 2 / ((n : ℝ) + 1)) ^ n := by
      have hpos : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
      have hpos' : (-2 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by linarith
      simpa [one_add_mul_le_pow] using one_add_mul_le_pow hpos' n
    have hgt2 : 2 < 1 + (n : ℝ) * (2 / ((n : ℝ) + 1)) := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      rw [← sub_pos]
      have heq : 1 + (n : ℝ) * (2 / ((n : ℝ) + 1)) - 2 = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
        field_simp [hn1.ne']
        ring
      rw [heq]
      exact div_pos (by linarith) hn1
    have hbase : 2 < ((n + 3 : ℝ) / (n + 1)) ^ n := by rw [hdiv]; linarith
    have hinv : ((n + 1 : ℝ) / (n + 3)) ^ n < 1 / 2 := by
      rw [show ((n + 1 : ℝ) / (n + 3)) = ((n + 3 : ℝ) / (n + 1))⁻¹ by
        have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
        field_simp, inv_pow]
      have hlt : (((n + 3 : ℝ) / (n + 1)) ^ n)⁻¹ < (2 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) hbase
      norm_num at hlt
      exact hlt
    exact (pow_le_pow_left₀ ha_pos.le ha_le n).trans_lt hinv
  have hsq_lt : seqV c n ^ 2 < (4 * c) ^ 2 := by
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hcpos
    calc seqV c n ^ 2 ≤ 32 * c ^ 2 * a ^ n := hV_sq'
      _ < 32 * c ^ 2 * (1 / 2) := by gcongr
      _ = (4 * c) ^ 2 := by ring
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq_lt (by linarith))

private lemma four_cos_sq_sub_one_at_sample_le {n k : ℕ}
    (hlow : n + 3 < 4 * k) (hhigh : 3 * k < n + 3) :
    4 * Real.cos ((k : ℝ) * Real.pi / (n + 3)) ^ 2 - 1 ≤ (n + 1 : ℝ) / (n + 3) := by
  set φ : ℝ := (k : ℝ) * Real.pi / (n + 3)
  have hn3_pos : (0 : ℝ) < n + 3 := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  set t : ℝ := 2 * φ - Real.pi / 2
  have ht_lo : Real.pi / (2 * ((n : ℝ) + 3)) ≤ t := by
    dsimp [t, φ]
    have h4k : (n + 4 : ℝ) ≤ 4 * k := by exact_mod_cast (by omega : n + 4 ≤ 4 * k)
    rw [le_sub_iff_add_le]
    have hmul : (n + 4 : ℝ) * Real.pi ≤ 4 * k * Real.pi := by gcongr
    have h1 : Real.pi / (2 * ((n : ℝ) + 3)) + Real.pi / 2 =
        ((n + 4 : ℝ) * Real.pi) / (2 * ((n : ℝ) + 3)) := by
      field_simp [hn3_pos.ne']
      ring
    have h2 : (4 * (k : ℝ) * Real.pi) / (2 * ((n : ℝ) + 3)) =
        2 * ((k : ℝ) * Real.pi / ((n : ℝ) + 3)) := by
      field_simp [hn3_pos.ne']
      ring
    calc Real.pi / (2 * ((n : ℝ) + 3)) + Real.pi / 2
        = ((n + 4 : ℝ) * Real.pi) / (2 * ((n : ℝ) + 3)) := h1
      _ ≤ (4 * k * Real.pi) / (2 * ((n : ℝ) + 3)) := by gcongr
      _ = 2 * ((k : ℝ) * Real.pi / ((n : ℝ) + 3)) := h2
  have ht_hi : t ≤ Real.pi / 2 := by
    dsimp [t, φ]
    have h3k : (3 * k : ℝ) < n + 3 := by exact_mod_cast hhigh
    rw [sub_le_iff_le_add]
    have hdiv : 2 * (k : ℝ) / ((n : ℝ) + 3) ≤ 1 := by
      rw [div_le_one hn3_pos]
      linarith
    calc 2 * ((k : ℝ) * Real.pi / ((n : ℝ) + 3))
        = (2 * (k : ℝ) / ((n : ℝ) + 3)) * Real.pi := by ring
      _ ≤ 1 * Real.pi := mul_le_mul_of_nonneg_right hdiv hpi.le
      _ = Real.pi / 2 + Real.pi / 2 := by ring
  have hsin_ge : 1 / ((n : ℝ) + 3) ≤ Real.sin t := by
    have hjordan := Real.mul_le_sin (le_trans (by positivity) ht_lo) ht_hi
    have h1 : 1 / ((n : ℝ) + 3) ≤ 2 / Real.pi * t := by
      calc 1 / ((n : ℝ) + 3)
          = 2 / Real.pi * (Real.pi / (2 * ((n : ℝ) + 3))) := by
            field_simp [hpi.ne', hn3_pos.ne']
        _ ≤ 2 / Real.pi * t := mul_le_mul_of_nonneg_left ht_lo (by positivity)
    exact h1.trans hjordan
  have hsin_eq : Real.sin t = -Real.cos (2 * φ) := by
    dsimp [t]
    rw [show 2 * φ - Real.pi / 2 = -(Real.pi / 2 - 2 * φ) by ring, Real.sin_neg,
      Real.sin_pi_div_two_sub]
  have h4c : 4 * Real.cos φ ^ 2 - 1 = 1 + 2 * Real.cos (2 * φ) := by
    rw [Real.cos_two_mul]
    ring
  rw [h4c]
  have heq : 1 + 2 * -(1 / ((n : ℝ) + 3)) = ((n : ℝ) + 1) / ((n : ℝ) + 3) := by
    field_simp [hn3_pos.ne']
    ring
  linarith

private lemma abs_seqV_at_sample_lt {n k : ℕ} (hn : 12 ≤ n)
    (hlow : n + 3 < 4 * k) (hhigh : 3 * k < n + 3) :
    |seqV (Real.cos ((k : ℝ) * Real.pi / (n + 3))) n| <
      4 * Real.cos ((k : ℝ) * Real.pi / (n + 3)) := by
  set φ : ℝ := (k : ℝ) * Real.pi / (n + 3)
  set c : ℝ := Real.cos φ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn3_pos : (0 : ℝ) < n + 3 := by positivity
  have hφ : φ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3) := by
    refine ⟨?_, ?_⟩
    · rw [div_lt_div_iff₀ (by norm_num) hn3_pos]
      have hk_lt : (n + 3 : ℝ) < 4 * k := by exact_mod_cast hlow
      nlinarith
    · rw [div_lt_div_iff₀ hn3_pos (by norm_num)]
      have hk_lt : (3 * k : ℝ) < n + 3 := by exact_mod_cast hhigh
      nlinarith
  obtain ⟨hc0, hc2⟩ := cos_mem_Ioo_of_mem_Ioo hφ
  have hc_pos : 0 < c := by linarith
  have hc_sq : c ^ 2 < 1 / 2 := by
    have h2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  by_cases h1 : c ≤ 14 / 25
  · exact abs_seqV_lt_regime1 hc0 h1 n
  · push Not at h1
    by_cases h2 : 3 * c ^ 2 ≤ 1
    · exact abs_seqV_lt_regime2 h1 h2 hn
    · push Not at h2
      by_cases h3 : c ^ 2 ≤ 7 / 20
      · exact abs_seqV_lt_regime3 h2 h3 hc_pos hn
      · push Not at h3
        exact abs_seqV_lt_regime4 h3 hc_sq hc_pos hn
          (four_cos_sq_sub_one_at_sample_le hlow hhigh)

end SeqVBound

/-! ### Section 3: Monotonicity, Sign Alternation, and Root-Counting for `H43 n` -/

section H43Roots

private lemma cos_mem_Ioc_of_mem_Ico {φ : ℝ} (hφ : φ ∈ Set.Ico (Real.pi / 4) (Real.pi / 3)) :
    1 / 2 < Real.cos φ ∧ Real.cos φ ≤ Real.sqrt 2 / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : φ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  refine ⟨?_, ?_⟩
  · simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos h1 ⟨by linarith, by linarith⟩ hφ.2
  · simpa [Real.cos_pi_div_four] using
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ h1 hφ.1

private lemma trig43_two_mul_eq_of_mem_Ico {φ : ℝ}
    (hφ : φ ∈ Set.Ico (Real.pi / 4) (Real.pi / 3)) :
    trig43 (2 * φ) =
      (4 * Real.cos φ * (1 - 2 * Real.cos φ ^ 2)) ^ 4 / (4 * Real.cos φ ^ 2 - 1) ^ 3 := by
  obtain ⟨hc1, hc2⟩ := cos_mem_Ioc_of_mem_Ico hφ
  have h2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq : Real.cos φ ^ 2 ≤ 1 / 2 := by nlinarith
  rw [trig43_eq (2 * φ) (by rw [Real.cos_two_mul]; linarith), Real.cos_two_mul]; ring

/-- For `φ ∈ (π/4, π/3)`, `trig43 (2 * φ)` is strictly positive. -/
theorem trig43_two_mul_pos {φ : ℝ} (hφ : φ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3)) :
    0 < trig43 (2 * φ) := by
  rw [trig43_two_mul_eq hφ]
  obtain ⟨hc1, hc2⟩ := cos_mem_Ioo_of_mem_Ioo hφ
  have h2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h12 : 0 < 1 - 2 * Real.cos φ ^ 2 := by nlinarith
  have ha : 0 < 4 * Real.cos φ ^ 2 - 1 := by nlinarith
  exact div_pos (pow_pos (by positivity) 4) (pow_pos ha 3)

/-- Continuity of `φ ↦ trig43 (2 * φ)` on `[π/4, π/3)`. -/
theorem trig43_two_mul_continuousOn :
    ContinuousOn (fun φ ↦ trig43 (2 * φ)) (Set.Ico (Real.pi / 4) (Real.pi / 3)) :=
  (ContinuousOn.div (by fun_prop) (by fun_prop) fun φ hφ ↦ by
    obtain ⟨hc1, _⟩ := cos_mem_Ioc_of_mem_Ico hφ
    exact pow_ne_zero 3 (by nlinarith : 0 < 4 * Real.cos φ ^ 2 - 1).ne').congr
    fun _ hφ ↦ trig43_two_mul_eq_of_mem_Ico hφ

/-- Strict monotonicity of `φ ↦ trig43 (2 * φ)` on `[π/4, π/3)`. -/
theorem trig43_two_mul_strictMonoOn :
    StrictMonoOn (fun φ ↦ trig43 (2 * φ)) (Set.Ico (Real.pi / 4) (Real.pi / 3)) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_lt : Real.cos (2 * φ₂) < Real.cos (2 * φ₁) :=
    Real.strictAntiOn_cos ⟨by linarith [hφ₁.1], by linarith [hφ₁.2]⟩
      ⟨by linarith [hφ₂.1], by linarith [hφ₂.2]⟩ (by linarith)
  obtain ⟨hc1_1, hc2_1⟩ := cos_mem_Ioc_of_mem_Ico hφ₁
  obtain ⟨hc1_2, hc2_2⟩ := cos_mem_Ioc_of_mem_Ico hφ₂
  have h2_sq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set x : ℝ := -Real.cos (2 * φ₁); set y : ℝ := -Real.cos (2 * φ₂)
  have hx0 : 0 ≤ x := by dsimp [x]; rw [Real.cos_two_mul]; nlinarith
  have hy_lt : y < 1 / 2 := by dsimp [y]; rw [Real.cos_two_mul]; nlinarith
  have hxy : x < y := by dsimp [x, y]; linarith
  have hrewrite : ∀ θ : ℝ, Real.cos θ ≠ 1 → 0 < 1 + 2 * Real.cos θ →
      trig43 θ = 64 * (-Real.cos θ) ^ 4 * ((1 - (-Real.cos θ)) / (1 - 2 * (-Real.cos θ))) ^ 2 *
        (1 / (1 - 2 * (-Real.cos θ))) := fun θ hne hpos ↦ by
    rw [trig43_eq θ hne]; field_simp [hpos.ne']; ring
  have hx_den : 0 < 1 - 2 * x := by linarith
  have hy_den : 0 < 1 - 2 * y := by linarith
  change trig43 (2 * φ₁) < trig43 (2 * φ₂)
  rw [hrewrite (2 * φ₁) (by linarith) (by dsimp [x] at hx_den; linarith),
    hrewrite (2 * φ₂) (by linarith) (by dsimp [y] at hy_den; linarith)]
  change 64 * x ^ 4 * ((1 - x) / (1 - 2 * x)) ^ 2 * (1 / (1 - 2 * x)) <
    64 * y ^ 4 * ((1 - y) / (1 - 2 * y)) ^ 2 * (1 / (1 - 2 * y))
  rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
  · rw [← hx_eq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
    have hy_pos : 0 < y := by linarith
    have h1y : 0 < 1 - y := by linarith
    positivity
  · have hy_pos : 0 < y := hx_pos.trans hxy
    have hinv : 1 / (1 - 2 * x) < 1 / (1 - 2 * y) := one_div_lt_one_div_of_lt hy_den (by linarith)
    have hfrac : ∀ t : ℝ, 1 - 2 * t ≠ 0 →
        (1 - t) / (1 - 2 * t) = 1 / 2 + 1 / (2 * (1 - 2 * t)) := fun t ht ↦ by
      calc (1 - t) / (1 - 2 * t)
          = (1 / 2 * (1 - 2 * t) + 1 / 2) / (1 - 2 * t) := by ring_nf
        _ = 1 / 2 + 1 / (2 * (1 - 2 * t)) := by
            rw [add_div, mul_div_cancel_right₀ _ ht, div_div]
    have hfrac_lt : (1 - x) / (1 - 2 * x) < (1 - y) / (1 - 2 * y) := by
      rw [hfrac x hx_den.ne', hfrac y hy_den.ne']
      have hdiv : 1 / (2 * (1 - 2 * x)) < 1 / (2 * (1 - 2 * y)) :=
        one_div_lt_one_div_of_lt (show 0 < 2 * (1 - 2 * y) by linarith) (by linarith)
      linarith
    have hfrac_pos : 0 < (1 - x) / (1 - 2 * x) := div_pos (by linarith) hx_den
    have hpow4 : x ^ 4 < y ^ 4 := pow_lt_pow_left₀ hxy hx_pos.le (by decide : 4 ≠ 0)
    have hpow2 : ((1 - x) / (1 - 2 * x)) ^ 2 < ((1 - y) / (1 - 2 * y)) ^ 2 := by
      nlinarith only [hfrac_pos, hfrac_lt]
    have hprod1 : 64 * x ^ 4 * ((1 - x) / (1 - 2 * x)) ^ 2 <
        64 * y ^ 4 * ((1 - y) / (1 - 2 * y)) ^ 2 :=
      mul_lt_mul' (by nlinarith only [hpow4]) hpow2 (by positivity) (by positivity : 0 < 64 * y ^ 4)
    have h1y : 0 < 1 - y := by linarith
    exact mul_lt_mul' hprod1.le hinv (by positivity) (by positivity)

/-- Every positive real number `r > 0` is realized as `trig43 (2 * φ)` for some
`φ ∈ (π/4, π/3)`. -/
theorem exists_phi_trig43_two_mul_eq {r : ℝ} (hr : 0 < r) :
    ∃ φ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3), trig43 (2 * φ) = r := by
  set a₀ : ℝ := min (1 / 3) (1 / (6 * (r + 1)))
  have ha₀_pos : 0 < a₀ := lt_min (by norm_num) (by positivity)
  have ha₀_le1 : a₀ ≤ 1 / 3 := min_le_left _ _
  have ha₀_le2 : a₀ ≤ 1 / (6 * (r + 1)) := min_le_right _ _
  set c₀ : ℝ := Real.sqrt ((1 + a₀) / 4)
  have hc₀_sq : c₀ ^ 2 = (1 + a₀) / 4 := Real.sq_sqrt (by linarith)
  have hc₀_gt : 1 / 2 < c₀ := by
    nlinarith only [Real.sqrt_pos.mpr (by linarith : 0 < (1 + a₀) / 4), hc₀_sq, ha₀_pos]
  have h2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc₀_lt : c₀ < Real.sqrt 2 / 2 := by nlinarith only [Real.sqrt_nonneg 2, hc₀_sq, ha₀_le1, h2]
  have hc₀_mem : c₀ ∈ Set.Icc (-1) 1 := by
    have h2' : Real.sqrt 2 < 2 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    exact ⟨by linarith, by linarith⟩
  set φ_hi : ℝ := Real.arccos c₀
  have hcos_hi : Real.cos φ_hi = c₀ := Real.cos_arccos hc₀_mem.1 hc₀_mem.2
  have hφ_hi_mem : φ_hi ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmem : φ_hi ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    refine ⟨(Real.strictAntiOn_cos.lt_iff_gt hmem ⟨by linarith, by linarith⟩).mp ?_,
      (Real.strictAntiOn_cos.lt_iff_gt ⟨by linarith, by linarith⟩ hmem).mp ?_⟩
    · rw [Real.cos_pi_div_four, hcos_hi]; exact hc₀_lt
    · rw [Real.cos_pi_div_three, hcos_hi]; exact hc₀_gt
  have hval_lo : trig43 (2 * (Real.pi / 4)) = 0 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
      trig43_eq (Real.pi / 2) (by rw [Real.cos_pi_div_two]; norm_num), Real.cos_pi_div_two]
    norm_num
  have hval_hi : r < trig43 (2 * φ_hi) := by
    rw [trig43_two_mul_eq hφ_hi_mem, hcos_hi]
    have h1_2c : 1 - 2 * c₀ ^ 2 = (1 - a₀) / 2 := by linarith
    have hw_gt : 2 / 3 < 4 * c₀ * (1 - 2 * c₀ ^ 2) := by
      rw [h1_2c]; nlinarith only [hc₀_gt, ha₀_le1]
    have hnum_gt : (1 / 6 : ℝ) < (4 * c₀ * (1 - 2 * c₀ ^ 2)) ^ 4 :=
      lt_trans (by norm_num) (pow_lt_pow_left₀ hw_gt (by norm_num) (by decide : 4 ≠ 0))
    have ha3_le : a₀ ^ 3 ≤ a₀ := by
      have ha2 : a₀ ^ 2 ≤ 1 := by nlinarith only [ha₀_pos, ha₀_le1]
      nlinarith only [ha₀_pos, ha₀_le1, ha2]
    have hr_lt : r * a₀ < 1 / 6 := calc
      r * a₀ ≤ r * (1 / (6 * (r + 1))) := by gcongr
      _ < 1 / 6 := by rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [show 4 * c₀ ^ 2 - 1 = a₀ by linarith, lt_div_iff₀ (pow_pos ha₀_pos 3)]
    nlinarith only [hr, hnum_gt, ha3_le, hr_lt]
  obtain ⟨φ, hφ_mem, hφ_eq⟩ := intermediate_value_Ioo hφ_hi_mem.1.le
    (trig43_two_mul_continuousOn.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hφ_hi_mem.2⟩)
    ⟨hval_lo.symm ▸ hr, hval_hi⟩
  exact ⟨φ, ⟨hφ_mem.1, hφ_mem.2.trans hφ_hi_mem.2⟩, hφ_eq⟩

private lemma sample_phi_mem_Ioo {n k : ℕ} (hlow : n + 3 < 4 * k) (hhigh : 3 * k < n + 3) :
    ((k : ℝ) * Real.pi / (n + 3)) ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn3_pos : (0 : ℝ) < n + 3 := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) hn3_pos]
    have : (n + 3 : ℝ) < 4 * k := by exact_mod_cast hlow
    nlinarith
  · rw [div_lt_div_iff₀ hn3_pos (by norm_num)]
    have : (3 * k : ℝ) < n + 3 := by exact_mod_cast hhigh
    nlinarith

private lemma H43_eval_sample_sign {n k : ℕ} (hn : 12 ≤ n)
    (hlow : n + 3 < 4 * k) (hhigh : 3 * k < n + 3) :
    0 < (-1 : ℝ) ^ (k + 1) *
      (H43 n).eval (trig43 (2 * ((k : ℝ) * Real.pi / (n + 3)))) := by
  set φ : ℝ := (k : ℝ) * Real.pi / (n + 3); set c : ℝ := Real.cos φ
  set a : ℝ := 4 * c ^ 2 - 1; set R : ℝ := Real.sqrt (Real.sqrt a)
  set w : ℝ := 4 * c * (1 - 2 * c ^ 2) / R ^ 3
  have hφ : φ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3) := sample_phi_mem_Ioo hlow hhigh
  obtain ⟨hc1, hc2⟩ := cos_mem_Ioo_of_mem_Ioo hφ
  have h2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc2_lt : c ^ 2 < 1 / 2 := by dsimp [c]; nlinarith
  have ha_pos : 0 < a := by dsimp [a, c]; nlinarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha_pos)
  have hR4 : R ^ 4 = a := by
    dsimp [R]
    rw [show (Real.sqrt (Real.sqrt a)) ^ 4 = ((Real.sqrt (Real.sqrt a)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg a), Real.sq_sqrt ha_pos.le]
  have hw_pos : 0 < w := div_pos (by dsimp [c]; nlinarith only [hc1, hc2_lt]) (pow_pos hR_pos 3)
  have hw4 : w ^ 4 = trig43 (2 * φ) := by
    rw [trig43_two_mul_eq hφ]; dsimp [w]
    rw [div_pow, show (R ^ 3) ^ 4 = (R ^ 4) ^ 3 by ring, hR4]
  have hP_real : threeTermRecSeq (1 : ℝ) w 4 3 n = w ^ ((3 * n) % 4) * (H43 n).eval (w ^ 4) := by
    have hC := threeTermRecSeq_one_four_three_eq (w : ℂ) (n := n) ⟨by omega, by omega, by omega⟩
    have hmap : ((threeTermRecSeq (1 : ℝ) w 4 3 n : ℝ) : ℂ) =
        threeTermRecSeq (1 : ℂ) w 4 3 n := by
      simpa using map_threeTermRecSeq Complex.ofRealHom (1 : ℝ) w 4 3 n
    have hev : ((H43 n).map Complex.ofRealHom).eval ((w : ℂ) ^ 4) =
        (((H43 n).eval (w ^ 4) : ℝ) : ℂ) := by
      rw [show (w : ℂ) ^ 4 = Complex.ofRealHom (w ^ 4) by simp, eval_map_apply]; rfl
    rw [← hmap, hev] at hC
    have hre := congrArg Complex.re hC
    have hpow_re : ((w : ℂ) ^ ((3 * n) % 4) * (((H43 n).eval (w ^ 4) : ℝ) : ℂ)).re =
        w ^ ((3 * n) % 4) * (H43 n).eval (w ^ 4) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rwa [Complex.ofReal_re, hpow_re] at hre
  have hsplit := den_mul_seqU_eq_seqW_add_seqV hφ n; dsimp only at hsplit
  have hWV_pos : 0 < (-1 : ℝ) ^ (k + 1) * (seqW φ n + seqV c n) := by
    rw [show φ = (k : ℝ) * Real.pi / (n + 3) from rfl, seqW_at_sample hlow hhigh]
    have hneg1_sq : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have habs : |(-1 : ℝ) ^ (k + 1) * seqV c n| < 4 * c := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_seqV_at_sample_lt hn hlow hhigh
    have hgt : -(4 * c) < (-1 : ℝ) ^ (k + 1) * seqV c n := (abs_lt.mp habs).1
    calc 0 < 4 * c + (-1 : ℝ) ^ (k + 1) * seqV c n := by linarith
      _ = ((-1 : ℝ) ^ (k + 1)) ^ 2 * (4 * c) + (-1 : ℝ) ^ (k + 1) * seqV c n := by
          rw [hneg1_sq, one_mul]
      _ = (-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ (k + 1) * (4 * c) + seqV c n) := by ring
  have hden_pos : 0 < 4 * (1 - 4 * c ^ 2 + 12 * c ^ 4) := by
    nlinarith [sq_nonneg (2 * c ^ 2 - 1 / 3)]
  have hscale_pos : 0 < 4 * (1 - 4 * c ^ 2 + 12 * c ^ 4) * (R ^ n * w ^ ((3 * n) % 4)) :=
    mul_pos hden_pos (mul_pos (pow_pos hR_pos n) (pow_pos hw_pos _))
  have hprod_eq : (-1 : ℝ) ^ (k + 1) * (seqW φ n + seqV c n) =
      (4 * (1 - 4 * c ^ 2 + 12 * c ^ 4) * (R ^ n * w ^ ((3 * n) % 4))) *
        ((-1 : ℝ) ^ (k + 1) * (H43 n).eval (trig43 (2 * φ))) := by
    rw [← hsplit, hP_real, hw4]; ring
  rw [hprod_eq] at hWV_pos
  exact pos_of_mul_pos_right hWV_pos hscale_pos.le

private lemma eventual_sign_H43 {n : ℕ} (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5) (hD : 1 ≤ n / 3 - (n + 3) / 4)
    (x₀ : ℝ) :
    ∃ M : ℝ, x₀ < M ∧ 0 < (-1 : ℝ) ^ (n / 3) * (H43 n).eval M := by
  set Q : ℝ[X] := C ((-1 : ℝ) ^ (n / 3)) * H43 n
  have hQ_deg_pos : 0 < Q.degree := by
    rw [← natDegree_pos_iff_degree_pos,
      natDegree_C_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), H43_natDegree hn]
    exact hD
  have hQ_lc : 0 < Q.leadingCoeff := by
    rw [show Q = C ((-1 : ℝ) ^ (n / 3)) * H43 n from rfl, leadingCoeff_mul, leadingCoeff_C,
      H43_leadingCoeff hn, ← mul_assoc, ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq,
      one_pow, one_mul]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  obtain ⟨z, hz⟩ := Filter.Eventually.exists_forall_of_atTop <|
    (Q.tendsto_atTop_of_leadingCoeff_nonneg hQ_deg_pos hQ_lc.le).eventually_gt_atTop 0
  refine ⟨max (x₀ + 1) z, by linarith [le_max_left (x₀ + 1) z], ?_⟩
  simpa [Q] using hz (max (x₀ + 1) z) (le_max_right (x₀ + 1) z)

private lemma ivt_root_of_alt_sign {P : ℝ[X]} {s a b : ℝ} (hab : a < b)
    (ha : 0 < s * P.eval a) (hb : 0 < -s * P.eval b) :
    ∃ y ∈ Set.Ioo a b, P.IsRoot y := by
  have hcont : ContinuousOn (fun t ↦ s * P.eval t) (Set.Icc a b) :=
    (continuous_const.mul P.continuous).continuousOn
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Ioo' hab.le hcont ⟨by linarith, ha⟩
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at ha; linarith
  exact ⟨y, hy_mem, (mul_eq_zero.mp hy_eq).resolve_left hs0⟩

private lemma H43_exists_pos_roots {n : ℕ} (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5) :
    ∃ r : Fin (n / 3 - (n + 3) / 4) → ℝ,
      StrictMono r ∧ ∀ j, 0 < r j ∧ (H43 n).IsRoot (r j) := by
  set D : ℕ := n / 3 - (n + 3) / 4
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · exact ⟨fun j ↦ Fin.elim0 (hD0 ▸ j), fun j ↦ Fin.elim0 (hD0 ▸ j),
      fun j ↦ Fin.elim0 (hD0 ▸ j)⟩
  have hn12 : 12 ≤ n := by dsimp [D] at hDpos; omega
  set L : ℕ := (n + 3) / 4 + 1
  set x : ℕ → ℝ := fun k ↦ trig43 (2 * ((k : ℝ) * Real.pi / (n + 3)))
  have hx_pos : ∀ k : ℕ, n + 3 < 4 * k → 3 * k < n + 3 → 0 < x k := fun k h1 h2 ↦
    trig43_two_mul_pos (sample_phi_mem_Ioo h1 h2)
  have hx_lt : ∀ k : ℕ, n + 3 < 4 * k → 3 * (k + 1) < n + 3 → x k < x (k + 1) := by
    intro k h1 h2
    have hm1 := sample_phi_mem_Ioo h1 (by omega)
    have hm2 := sample_phi_mem_Ioo (by omega) h2
    have hpi : 0 < Real.pi := Real.pi_pos
    have hn3_pos : (0 : ℝ) < n + 3 := by positivity
    have hlt : (k : ℝ) * Real.pi / (n + 3) < ((k + 1 : ℕ) : ℝ) * Real.pi / (n + 3) := by
      push_cast; rw [div_lt_div_iff₀ hn3_pos hn3_pos]; nlinarith
    exact trig43_two_mul_strictMonoOn ⟨hm1.1.le, hm1.2⟩ ⟨hm2.1.le, hm2.2⟩ hlt
  have hx_mono : ∀ {U a b : ℕ}, 3 * U < n + 3 → L ≤ a → a ≤ b → b ≤ U → x a ≤ x b := by
    intro U a b hU ha hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
        exact (ih (by omega)).trans (hx_lt m (by dsimp [L] at ha; omega) (by omega)).le
  have hroot_step : ∀ k : ℕ, n + 3 < 4 * k → 3 * (k + 1) < n + 3 →
      ∃ y ∈ Set.Ioo (x k) (x (k + 1)), (H43 n).IsRoot y := fun k h1 h2 ↦
    ivt_root_of_alt_sign (hx_lt k h1 h2) (H43_eval_sample_sign hn12 h1 (by omega))
      (by have hs2 := H43_eval_sample_sign hn12 (by omega) h2
          rwa [pow_succ', neg_one_mul, neg_mul, ← neg_mul] at hs2)
  by_cases h3 : 3 ∣ n
  · have hD_eq : n / 3 - L + 1 = D := by dsimp [D, L]; omega
    have hhigh_R : 3 * (n / 3) < n + 3 := by omega
    obtain ⟨M, hMx, hMsgn⟩ := eventual_sign_H43 hn hDpos (x (n / 3))
    have hroot_last : ∃ y ∈ Set.Ioo (x (n / 3)) M, (H43 n).IsRoot y :=
      ivt_root_of_alt_sign hMx (H43_eval_sample_sign hn12 (by dsimp [D, L] at hDpos; omega) hhigh_R)
        (by rwa [pow_succ', neg_one_mul, neg_mul, ← neg_mul, neg_neg])
    have hstep_all : ∀ j : Fin D,
        ∃ y : ℝ, (if (j : ℕ) + 1 < D then y ∈ Set.Ioo (x (L + j)) (x (L + j + 1))
          else y ∈ Set.Ioo (x (n / 3)) M) ∧ (H43 n).IsRoot y := fun j ↦ by
      split_ifs with hj
      · exact hroot_step (L + j) (by dsimp [L]; omega) (by dsimp [L]; omega)
      · exact hroot_last
    choose r hr_prop using hstep_all
    refine ⟨r, ?_, fun j ↦ ?_⟩
    · intro i j hij
      have hi_mem := (hr_prop i).1; have hj_mem := (hr_prop j).1
      rw [ite_eq_left (by omega : (i : ℕ) + 1 < D)] at hi_mem
      split_ifs at hj_mem with hj_lt
      · exact hi_mem.2.trans_le
          ((hx_mono hhigh_R (by omega) (by omega : L + i + 1 ≤ L + j) (by omega)).trans hj_mem.1.le)
      · exact hi_mem.2.trans_le
          ((hx_mono hhigh_R (by omega) (by omega : L + i + 1 ≤ n / 3) le_rfl).trans hj_mem.1.le)
    · have hp := (hr_prop j).1
      split_ifs at hp with hj
      · exact ⟨(hx_pos (L + j) (by dsimp [L]; omega) (by dsimp [L]; omega)).trans hp.1,
          (hr_prop j).2⟩
      · exact ⟨(hx_pos (n / 3) (by dsimp [D, L] at hDpos; omega) hhigh_R).trans hp.1,
          (hr_prop j).2⟩
  · have hD_eq : (n + 2) / 3 = L + D := by dsimp [D, L]; omega
    have hhigh_U : 3 * ((n + 2) / 3) < n + 3 := by omega
    have hstep_all : ∀ j : Fin D,
        ∃ y ∈ Set.Ioo (x (L + j)) (x (L + j + 1)), (H43 n).IsRoot y := fun j ↦
      hroot_step (L + j) (by dsimp [L]; omega) (by dsimp [D, L]; omega)
    choose r hr_prop using hstep_all
    refine ⟨r, ?_, fun j ↦ ⟨(hx_pos (L + j) (by dsimp [L]; omega)
      (by dsimp [D, L]; omega)).trans (hr_prop j).1.1, (hr_prop j).2⟩⟩
    intro i j hij
    exact (hr_prop i).1.2.trans_le ((hx_mono hhigh_U (by omega) (by omega : L + i + 1 ≤ L + j)
      (by dsimp [D, L]; omega)).trans (hr_prop j).1.1.le)

/-- Every complex root of `(H43 n).map Complex.ofRealHom` (for `n ≠ 1, 2, 5`) is the coercion
of a strictly positive real root of `H43 n`. -/
theorem H43_complex_root_mem_Ioi {n : ℕ} (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5) {z : ℂ}
    (hz : ((H43 n).map Complex.ofRealHom).IsRoot z) :
    ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) ∧ (H43 n).IsRoot r := by
  classical
  obtain ⟨r, hr_mono, hr_prop⟩ := H43_exists_pos_roots hn
  set P : ℂ[X] := (H43 n).map Complex.ofRealHom
  have hP_ne : P ≠ 0 := Polynomial.map_ne_zero (H43_ne_zero hn)
  have hP_deg : P.natDegree = n / 3 - (n + 3) / 4 := by
    dsimp [P]; rw [natDegree_map_eq_of_injective Complex.ofReal_injective, H43_natDegree hn]
  have hcard_le : P.roots.toFinset.card ≤ n / 3 - (n + 3) / 4 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hP_deg.le)
  let f : Fin (n / 3 - (n + 3) / 4) ↪ ℂ :=
    ⟨fun j ↦ (r j : ℂ), fun a b hab ↦ hr_mono.injective (Complex.ofReal_injective hab)⟩
  let S : Finset ℂ := Finset.univ.map f
  have hS_sub : S ⊆ P.roots.toFinset := fun w hw ↦ by
    rcases Finset.mem_map.mp hw with ⟨j, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
    change P.eval (r j : ℂ) = 0
    dsimp [P]; rw [← Complex.ofRealHom_eq_coe, eval_map_apply, (hr_prop j).2, map_zero]
  have hS_card : S.card = n / 3 - (n + 3) / 4 := by simp [S]
  have hz_mem : z ∈ S := by
    rw [Finset.eq_of_subset_of_card_le hS_sub (by linarith), Multiset.mem_toFinset, mem_roots hP_ne]
    exact hz
  rcases Finset.mem_map.mp hz_mem with ⟨j, _, hj⟩
  exact ⟨r j, (hr_prop j).1, hj.symm, (hr_prop j).2⟩

/-- Every complex root of `(H43 n).map Complex.ofRealHom` (for `n ≠ 1, 2, 5`) equals
`trig43 (2 * φ)` for some `φ ∈ (π/4, π/3)`. -/
theorem H43_complex_root_eq_ofReal_trig43 {n : ℕ} (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5) {z : ℂ}
    (hz : ((H43 n).map Complex.ofRealHom).IsRoot z) :
    ∃ φ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3), z = (trig43 (2 * φ) : ℂ) := by
  obtain ⟨r, hr_pos, rfl, _⟩ := H43_complex_root_mem_Ioi hn hz
  obtain ⟨φ, hφ_mem, hφ_eq⟩ := exists_phi_trig43_two_mul_eq hr_pos
  exact ⟨φ, hφ_mem, by rw [hφ_eq]⟩

end H43Roots

end Papers.arxiv_1910_00278
