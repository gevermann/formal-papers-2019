module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gargate, Michael Gargate, "Involutions
   on Incidence Algebras of Finite Posets", arXiv:1907.06805v1, https://arxiv.org/abs/1907.06805.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.IncidenceInvolution
public import Papers.arxiv_1907_06805.Posets

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Involutions on Incidence Algebras of Rhombus Posets

Formalization of the closed-form involution enumeration formula for the rhombus poset
`RhombusPoset n m` over any finite field `K` of characteristic different from `2`.

## Main declarations

- **Generating polynomials and boundary terms**: `rhombusF`, `rhombusF_def`, `rhombusH`,
  `rhombusH_def`, `rhombusInvolutionCount`, `rhombusInvolutionCount_def`, `rhombusH_cases`,
  `rhombusH_cast_field`.
- **Main enumeration theorems**: `rhombusPoset_involutions_card`,
  `rhombusPoset_involutions_card_field`.
- **Concrete benchmarks and discrepancy witness**: `card_involution_rhombusPoset_one_one_zmod3`,
  `erratum_t4_counterexample_zmod3`.

## Source correspondence

- `involutionsfiniteposet.tex` (`arXiv:1907.06805v1`):
  - `rhombusF`, `rhombusH`, `rhombusInvolutionCount`, `rhombusH_cases`, `rhombusH_cast_field`:
    auxiliary polynomials `F(a, b)` and `h(n, m)` and four parity cases `(i)`–`(iv)` in
    Theorem 1.3.
  - `rhombusPoset_involutions_card`, `rhombusPoset_involutions_card_field`: Theorem 1.3
    (with repaired summation bounds `1 ≤ a ≤ n` and `1 ≤ b ≤ m`).

## Formalization notes

1. **Theorem 1.3 summation index bounds**: In `arXiv:1907.06805v1`, the first summation in
   Theorem 1.3 prints `1 ≤ a ≤ m` under `2 ∣ (n - a)` and `1 ≤ p ≤ m` under `2 ∣ (m - b)`,
   whereas the left internal chain has length `n` (as used in the proof of Theorem 1.3 and
   in Table 3). For `n = 2`, `m = 1`, and `q = 3` (`K = 𝔽_3`), the actual number of involutions in
   `I(RhombusPoset 2 1, 𝔽_3)` is `5312`, whereas restricting `1 ≤ a ≤ m = 1` in the first
   summation yields `3024` (`erratum_t4_counterexample_zmod3`).
-/

@[expose] public section

namespace Papers.arxiv_1907_06805

open scoped IncidenceInvolution

/-! ### 1. Rhombus Generating Polynomials and Parity Cases -/

/-- The inner polynomial `F(a, b)` appearing in the closed-form involution count for
`RhombusPoset n m` over a finite field of cardinality `q`. -/
def rhombusF (n m a b q : ℕ) : ℕ :=
  (q ^ (m + b) + q ^ (m - b)) * (q ^ (n + a) + q ^ (n - a)) + 4 * q ^ (n + m + 1)

/-- Definitional unfolding of `rhombusF`. -/
theorem rhombusF_def (n m a b q : ℕ) :
    rhombusF n m a b q =
      (q ^ (m + b) + q ^ (m - b)) * (q ^ (n + a) + q ^ (n - a)) + 4 * q ^ (n + m + 1) := rfl

/-- The parity boundary polynomial `h(n, m)` appearing in the closed-form involution count for
`RhombusPoset n m` over a finite field of cardinality `q`. -/
def rhombusH (n m q : ℕ) : ℕ :=
  (if 2 ∣ n then
    ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
      2 * Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) *
        q ^ ((n ^ 2 + m ^ 2 - b ^ 2) / 4) *
        (q ^ (n + m + b) + q ^ (n + m - b) + 2 * q ^ (n + m + 1))
  else 0) +
  (if 2 ∣ m then
    ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
      2 * Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) *
        q ^ ((n ^ 2 + m ^ 2 - a ^ 2) / 4) *
        (q ^ (n + m + a) + q ^ (n + m - a) + 2 * q ^ (n + m + 1))
  else 0) +
  (if 2 ∣ n ∧ 2 ∣ m then
    2 * Nat.choose n (n / 2) * Nat.choose m (m / 2) *
      q ^ ((n ^ 2 + m ^ 2) / 4) * q ^ (n + m) * (q + 1)
  else 0)

/-- Definitional unfolding of `rhombusH`. -/
theorem rhombusH_def (n m q : ℕ) :
    rhombusH n m q =
      (if 2 ∣ n then
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          2 * Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) *
            q ^ ((n ^ 2 + m ^ 2 - b ^ 2) / 4) *
            (q ^ (n + m + b) + q ^ (n + m - b) + 2 * q ^ (n + m + 1))
      else 0) +
      (if 2 ∣ m then
        ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
          2 * Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) *
            q ^ ((n ^ 2 + m ^ 2 - a ^ 2) / 4) *
            (q ^ (n + m + a) + q ^ (n + m - a) + 2 * q ^ (n + m + 1))
      else 0) +
      (if 2 ∣ n ∧ 2 ∣ m then
        2 * Nat.choose n (n / 2) * Nat.choose m (m / 2) *
          q ^ ((n ^ 2 + m ^ 2) / 4) * q ^ (n + m) * (q + 1)
      else 0) := rfl

/-- Closed-form count of involutions in `IncidenceAlgebra K (RhombusPoset n m)` over a finite
field `K` of odd characteristic with `Fintype.card K = q`. -/
def rhombusInvolutionCount (n m q : ℕ) : ℕ :=
  2 * (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
    ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
      Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
        q ^ ((n ^ 2 + m ^ 2 - a ^ 2 - b ^ 2) / 4) * rhombusF n m a b q) +
  rhombusH n m q

/-- Definitional unfolding of `rhombusInvolutionCount`. -/
theorem rhombusInvolutionCount_def (n m q : ℕ) :
    rhombusInvolutionCount n m q =
      2 * (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
            q ^ ((n ^ 2 + m ^ 2 - a ^ 2 - b ^ 2) / 4) * rhombusF n m a b q) +
      rhombusH n m q := rfl

/-- Four-case parity expansion of `rhombusH n m q` with explicit `{0, 1}` indicator multipliers
`α₁, α₂, α₃` according to whether `2 ∣ n` and `2 ∣ m`. -/
theorem rhombusH_cases (n m q : ℕ) :
    ((¬ 2 ∣ n ∧ ¬ 2 ∣ m) →
      let α₁ : ℕ := 0
      let α₂ : ℕ := 0
      let α₃ : ℕ := 0
      rhombusH n m q =
        α₁ * (∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          2 * Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) *
            q ^ ((n ^ 2 + m ^ 2 - b ^ 2) / 4) *
            (q ^ (n + m + b) + q ^ (n + m - b) + 2 * q ^ (n + m + 1))) +
        α₂ * (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
          2 * Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) *
            q ^ ((n ^ 2 + m ^ 2 - a ^ 2) / 4) *
            (q ^ (n + m + a) + q ^ (n + m - a) + 2 * q ^ (n + m + 1))) +
        α₃ * (2 * Nat.choose n (n / 2) * Nat.choose m (m / 2) *
          q ^ ((n ^ 2 + m ^ 2) / 4) * q ^ (n + m) * (q + 1))) ∧
    ((2 ∣ n ∧ ¬ 2 ∣ m) →
      let α₁ : ℕ := 1
      let α₂ : ℕ := 0
      let α₃ : ℕ := 0
      rhombusH n m q =
        α₁ * (∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          2 * Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) *
            q ^ ((n ^ 2 + m ^ 2 - b ^ 2) / 4) *
            (q ^ (n + m + b) + q ^ (n + m - b) + 2 * q ^ (n + m + 1))) +
        α₂ * (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
          2 * Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) *
            q ^ ((n ^ 2 + m ^ 2 - a ^ 2) / 4) *
            (q ^ (n + m + a) + q ^ (n + m - a) + 2 * q ^ (n + m + 1))) +
        α₃ * (2 * Nat.choose n (n / 2) * Nat.choose m (m / 2) *
          q ^ ((n ^ 2 + m ^ 2) / 4) * q ^ (n + m) * (q + 1))) ∧
    ((¬ 2 ∣ n ∧ 2 ∣ m) →
      let α₁ : ℕ := 0
      let α₂ : ℕ := 1
      let α₃ : ℕ := 0
      rhombusH n m q =
        α₁ * (∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          2 * Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) *
            q ^ ((n ^ 2 + m ^ 2 - b ^ 2) / 4) *
            (q ^ (n + m + b) + q ^ (n + m - b) + 2 * q ^ (n + m + 1))) +
        α₂ * (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
          2 * Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) *
            q ^ ((n ^ 2 + m ^ 2 - a ^ 2) / 4) *
            (q ^ (n + m + a) + q ^ (n + m - a) + 2 * q ^ (n + m + 1))) +
        α₃ * (2 * Nat.choose n (n / 2) * Nat.choose m (m / 2) *
          q ^ ((n ^ 2 + m ^ 2) / 4) * q ^ (n + m) * (q + 1))) ∧
    ((2 ∣ n ∧ 2 ∣ m) →
      let α₁ : ℕ := 1
      let α₂ : ℕ := 1
      let α₃ : ℕ := 1
      rhombusH n m q =
        α₁ * (∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          2 * Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) *
            q ^ ((n ^ 2 + m ^ 2 - b ^ 2) / 4) *
            (q ^ (n + m + b) + q ^ (n + m - b) + 2 * q ^ (n + m + 1))) +
        α₂ * (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
          2 * Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) *
            q ^ ((n ^ 2 + m ^ 2 - a ^ 2) / 4) *
            (q ^ (n + m + a) + q ^ (n + m - a) + 2 * q ^ (n + m + 1))) +
        α₃ * (2 * Nat.choose n (n / 2) * Nat.choose m (m / 2) *
          q ^ ((n ^ 2 + m ^ 2) / 4) * q ^ (n + m) * (q + 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨hn, hm⟩
  · rw [rhombusH_def, ite_eq_right hn, ite_eq_right hm,
      ite_eq_right (fun h ↦ hn h.1)]
    simp
  · rw [rhombusH_def, ite_eq_left hn, ite_eq_right hm,
      ite_eq_right (fun h ↦ hm h.2)]
    simp
  · rw [rhombusH_def, ite_eq_right hn, ite_eq_left hm,
      ite_eq_right (fun h ↦ hn h.1)]
    simp
  · rw [rhombusH_def, ite_eq_left hn, ite_eq_left hm, ite_eq_left ⟨hn, hm⟩]
    simp

private lemma field_pow_factor_eq {F : Type*} [Field F] {q : F} (hq : q ≠ 0)
    (n m c : ℕ) (hc : c ≤ n + m) :
    (q ^ (n + m + c) + q ^ (n + m - c) + 2 * q ^ (n + m + 1) : F) =
      q ^ (n + m : ℕ) * (q ^ (c : ℤ) + q ^ (-(c : ℤ)) + 2 * q) := by
  have h1 : (q ^ (n + m + c) : F) = q ^ (n + m : ℕ) * q ^ (c : ℤ) := by
    rw [pow_add, zpow_natCast]
  have h2 : (q ^ (n + m - c) : F) = q ^ (n + m : ℕ) * q ^ (-(c : ℤ)) := by
    have hsplit : n + m = (n + m - c) + c := by omega
    conv_rhs => rw [hsplit]
    rw [pow_add, mul_assoc, ← zpow_natCast q c, ← zpow_add₀ hq, add_neg_cancel, zpow_zero,
      mul_one]
  have h3 : (2 * q ^ (n + m + 1) : F) = q ^ (n + m : ℕ) * (2 * q) := by
    rw [pow_succ]
    ring
  rw [h1, h2, h3]
  ring

/-- Cast of `rhombusH n m q` into any field `F` where `(q : F) ≠ 0`, rewriting the
`q ^ (n + m + c) + q ^ (n + m - c) + 2 * q ^ (n + m + 1)` factors into
`(q : F) ^ (n + m : ℕ) * ((q : F) ^ (c : ℤ) + (q : F) ^ (-(c : ℤ)) + 2 * (q : F))`. -/
theorem rhombusH_cast_field {F : Type*} [Field F] (n m q : ℕ) (hq : (q : F) ≠ 0) :
    (rhombusH n m q : F) =
      (if 2 ∣ n then
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          2 * (Nat.choose n (n / 2) : F) * (Nat.choose m ((m - b) / 2) : F) *
            (q : F) ^ ((n ^ 2 + m ^ 2 - b ^ 2) / 4) *
            ((q : F) ^ (n + m : ℕ) * ((q : F) ^ (b : ℤ) + (q : F) ^ (-(b : ℤ)) + 2 * (q : F)))
      else 0) +
      (if 2 ∣ m then
        ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
          2 * (Nat.choose n ((n - a) / 2) : F) * (Nat.choose m (m / 2) : F) *
            (q : F) ^ ((n ^ 2 + m ^ 2 - a ^ 2) / 4) *
            ((q : F) ^ (n + m : ℕ) * ((q : F) ^ (a : ℤ) + (q : F) ^ (-(a : ℤ)) + 2 * (q : F)))
      else 0) +
      (if 2 ∣ n ∧ 2 ∣ m then
        2 * (Nat.choose n (n / 2) : F) * (Nat.choose m (m / 2) : F) *
          (q : F) ^ ((n ^ 2 + m ^ 2) / 4) * (q : F) ^ (n + m) * ((q : F) + 1)
      else 0) := by
  rw [rhombusH_def]
  push_cast
  congr 1
  congr 1
  · split_ifs with hn
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbm : b ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      rw [field_pow_factor_eq hq n m b (by omega)]
    · rfl
  · split_ifs with hm
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have han : a ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
      rw [field_pow_factor_eq hq n m a (by omega)]
    · rfl

/-! ### 2. Exponent and Weight Grouping Helpers for Rhombus Posets -/

private def rhombusInner (n m j k q : ℕ) : ℕ :=
  q ^ (2 * (n - j) + 2 * (m - k)) + q ^ (2 * j + 2 * k) + 2 * q ^ (n + m + 1)

private def rhombusWeight (n m q j k : ℕ) : ℕ :=
  q ^ (j * (n - j) + k * (m - k)) * rhombusInner n m j k q

private lemma sum_bool_prod_rhombusWeight (q : ℕ) {n m j k : ℕ} (hj : j ≤ n) (hk : k ≤ m) :
    (∑ bt : Bool × Bool,
      q ^ (j * (n - j) + k * (m - k) +
        (if bt.1 = false then (n - j) + (m - k) else j + k) +
        (if bt.2 = false then (n - j) + (m - k) else j + k) +
        (if bt.1 ≠ bt.2 then 1 else 0))) =
      rhombusWeight n m q j k := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, ne_eq, not_true_eq_false,
    not_false_eq_true, add_zero]
  have e00 : j * (n - j) + k * (m - k) + ((n - j) + (m - k)) + ((n - j) + (m - k)) =
      (j * (n - j) + k * (m - k)) + (2 * (n - j) + 2 * (m - k)) := by omega
  have e01 : j * (n - j) + k * (m - k) + ((n - j) + (m - k)) + (j + k) + 1 =
      (j * (n - j) + k * (m - k)) + (n + m + 1) := by omega
  have e10 : j * (n - j) + k * (m - k) + (j + k) + ((n - j) + (m - k)) + 1 =
      (j * (n - j) + k * (m - k)) + (n + m + 1) := by omega
  have e11 : j * (n - j) + k * (m - k) + (j + k) + (j + k) =
      (j * (n - j) + k * (m - k)) + (2 * j + 2 * k) := by omega
  rw [e00, e01, e10, e11, rhombusWeight, rhombusInner]
  simp only [pow_add]
  ring

private lemma rhombusWeight_four_sum {n m a b q : ℕ} (ha : a ≤ n) (hb : b ≤ m)
    (hda : 2 ∣ n - a) (hdb : 2 ∣ m - b) :
    rhombusWeight n m q ((n - a) / 2) ((m - b) / 2) +
      rhombusWeight n m q ((n - a) / 2) ((m + b) / 2) +
      rhombusWeight n m q ((n + a) / 2) ((m - b) / 2) +
      rhombusWeight n m q ((n + a) / 2) ((m + b) / 2) =
      2 * (q ^ ((n ^ 2 + m ^ 2 - a ^ 2 - b ^ 2) / 4) * rhombusF n m a b q) := by
  rcases hda with ⟨j, hj⟩
  rcases hdb with ⟨k, hk⟩
  have hn : n = 2 * j + a := by omega
  have hm : m = 2 * k + b := by omega
  have hj1 : (n - a) / 2 = j := by omega
  have hj2 : (n + a) / 2 = j + a := by omega
  have hk1 : (m - b) / 2 = k := by omega
  have hk2 : (m + b) / 2 = k + b := by omega
  have h1 : n ^ 2 = 4 * (j * (j + a)) + a ^ 2 := by rw [hn]; ring
  have h2 : m ^ 2 = 4 * (k * (k + b)) + b ^ 2 := by rw [hm]; ring
  have hexp : (n ^ 2 + m ^ 2 - a ^ 2 - b ^ 2) / 4 = j * (j + a) + k * (k + b) := by omega
  rw [hj1, hj2, hk1, hk2, hexp]
  simp only [rhombusWeight, rhombusInner, rhombusF_def]
  have hnj1 : n - j = j + a := by omega
  have hnj2 : n - (j + a) = j := by omega
  have hmk1 : m - k = k + b := by omega
  have hmk2 : m - (k + b) = k := by omega
  have ha1 : 2 * (j + a) + 2 * (k + b) = (n + a) + (m + b) := by omega
  have ha2 : 2 * j + 2 * k = (n - a) + (m - b) := by omega
  have hb1 : 2 * (j + a) + 2 * k = (n + a) + (m - b) := by omega
  have hb2 : 2 * j + 2 * (k + b) = (n - a) + (m + b) := by omega
  rw [hnj1, hnj2, hmk1, hmk2, ha1, ha2, hb1, hb2]
  have hm1 : (j + a) * j = j * (j + a) := Nat.mul_comm _ _
  have hm2 : (k + b) * k = k * (k + b) := Nat.mul_comm _ _
  rw [hm1, hm2]
  simp only [pow_add]
  ring

private lemma rhombusWeight_half_left_sum {n m b q : ℕ} (hb : b ≤ m)
    (hdn : 2 ∣ n) (hdb : 2 ∣ m - b) :
    rhombusWeight n m q (n / 2) ((m - b) / 2) +
      rhombusWeight n m q (n / 2) ((m + b) / 2) =
      2 * (q ^ ((n ^ 2 + m ^ 2 - b ^ 2) / 4) *
        (q ^ (n + m + b) + q ^ (n + m - b) + 2 * q ^ (n + m + 1))) := by
  rcases hdn with ⟨j, rfl⟩
  rcases hdb with ⟨k, hk⟩
  have hm : m = 2 * k + b := by omega
  have hj0 : (2 * j) / 2 = j := by omega
  have hk1 : (m - b) / 2 = k := by omega
  have hk2 : (m + b) / 2 = k + b := by omega
  have h1 : (2 * j) ^ 2 = 4 * (j * j) := by ring
  have h2 : m ^ 2 = 4 * (k * (k + b)) + b ^ 2 := by rw [hm]; ring
  have hexp : ((2 * j) ^ 2 + m ^ 2 - b ^ 2) / 4 = j * j + k * (k + b) := by omega
  rw [hj0, hk1, hk2, hexp]
  simp only [rhombusWeight, rhombusInner]
  have hnj : 2 * j - j = j := by omega
  have hmk1 : m - k = k + b := by omega
  have hmk2 : m - (k + b) = k := by omega
  have ha1 : 2 * j + 2 * (k + b) = 2 * j + m + b := by omega
  have ha2 : 2 * j + 2 * k = 2 * j + m - b := by omega
  rw [hnj, hmk1, hmk2, ha1, ha2]
  have hm2 : (k + b) * k = k * (k + b) := Nat.mul_comm _ _
  rw [hm2]
  ring

private lemma rhombusWeight_half_right_sum {n m a q : ℕ} (ha : a ≤ n)
    (hda : 2 ∣ n - a) (hdm : 2 ∣ m) :
    rhombusWeight n m q ((n - a) / 2) (m / 2) +
      rhombusWeight n m q ((n + a) / 2) (m / 2) =
      2 * (q ^ ((n ^ 2 + m ^ 2 - a ^ 2) / 4) *
        (q ^ (n + m + a) + q ^ (n + m - a) + 2 * q ^ (n + m + 1))) := by
  rcases hda with ⟨j, hj⟩
  rcases hdm with ⟨k, rfl⟩
  have hn : n = 2 * j + a := by omega
  have hj1 : (n - a) / 2 = j := by omega
  have hj2 : (n + a) / 2 = j + a := by omega
  have hk0 : (2 * k) / 2 = k := by omega
  have h1 : n ^ 2 = 4 * (j * (j + a)) + a ^ 2 := by rw [hn]; ring
  have h2 : (2 * k) ^ 2 = 4 * (k * k) := by ring
  have hexp : (n ^ 2 + (2 * k) ^ 2 - a ^ 2) / 4 = j * (j + a) + k * k := by omega
  rw [hj1, hj2, hk0, hexp]
  simp only [rhombusWeight, rhombusInner]
  have hnj1 : n - j = j + a := by omega
  have hnj2 : n - (j + a) = j := by omega
  have hmk : 2 * k - k = k := by omega
  have ha1 : 2 * (j + a) + 2 * k = n + 2 * k + a := by omega
  have ha2 : 2 * j + 2 * k = n + 2 * k - a := by omega
  rw [hnj1, hnj2, hmk, ha1, ha2]
  have hm1 : (j + a) * j = j * (j + a) := Nat.mul_comm _ _
  rw [hm1]
  ring

private lemma rhombusWeight_half_both {n m q : ℕ} (hdn : 2 ∣ n) (hdm : 2 ∣ m) :
    rhombusWeight n m q (n / 2) (m / 2) =
      2 * (q ^ ((n ^ 2 + m ^ 2) / 4) * q ^ (n + m) * (q + 1)) := by
  rcases hdn with ⟨j, rfl⟩
  rcases hdm with ⟨k, rfl⟩
  have hj0 : (2 * j) / 2 = j := by omega
  have hk0 : (2 * k) / 2 = k := by omega
  have hsq : (2 * j) ^ 2 + (2 * k) ^ 2 = 4 * (j * j + k * k) := by ring
  have hexp : ((2 * j) ^ 2 + (2 * k) ^ 2) / 4 = j * j + k * k := by omega
  rw [hj0, hk0, hexp]
  simp only [rhombusWeight, rhombusInner]
  have hnj : 2 * j - j = j := by omega
  have hmk : 2 * k - k = k := by omega
  rw [hnj, hmk, pow_succ]
  ring

/-! ### 3. Main Rhombus Poset Involution Enumeration Theorems -/

/-- Closed-form count of involutions (`g ^ 2 = 1`) in `IncidenceAlgebra K (RhombusPoset n m)`
over any finite field `K` with `(2 : K) ≠ 0`. -/
theorem rhombusPoset_involutions_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (n m : ℕ) :
    Fintype.card {g : IncidenceAlgebra K (RhombusPoset n m) // g ^ 2 = 1} =
      rhombusInvolutionCount n m (Fintype.card K) := by
  let q := Fintype.card K
  change Fintype.card {g : IncidenceAlgebra K (RhombusPoset n m) // g ^ 2 = 1} =
    rhombusInvolutionCount n m q
  rw [IncidenceAlgebra.card_involution_eq_sum_bool K (RhombusPoset n m) h2]
  have hopp : ∀ d : RhombusPoset n m → Bool,
      IncidenceAlgebra.oppositeSignPairs (RhombusPoset n m) d =
        posetOppPairs (RhombusPoset n m) d := fun d ↦ by
    rw [IncidenceAlgebra.oppositeSignPairs_def, posetOppPairs_def]
  simp_rw [hopp]
  let e : (RhombusPoset n m → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) × (Bool × Bool) :=
    { toFun := fun d ↦
        (fun i ↦ d (.left i), fun l ↦ d (.right l), (d .bot, d .top))
      invFun := fun p x ↦ match x with
        | .bot => p.2.2.1
        | .top => p.2.2.2
        | .left i => p.1 i
        | .right l => p.2.1 l
      left_inv := fun d ↦ by funext x; cases x <;> rfl
      right_inv := fun ⟨d1, d2, ⟨b1, b2⟩⟩ ↦ rfl }
  let cntL : (Fin n → Bool) → ℕ := fun d1 ↦
    (Finset.univ.filter fun i : Fin n ↦ d1 i = false).card
  let cntR : (Fin m → Bool) → ℕ := fun d2 ↦
    (Finset.univ.filter fun l : Fin m ↦ d2 l = false).card
  rw [Fintype.sum_equiv e _
    (fun p ↦ q ^ (cntL p.1 * (n - cntL p.1) + cntR p.2.1 * (m - cntR p.2.1) +
      (if p.2.2.1 = false then (n - cntL p.1) + (m - cntR p.2.1) else cntL p.1 + cntR p.2.1) +
      (if p.2.2.2 = false then (n - cntL p.1) + (m - cntR p.2.1) else cntL p.1 + cntR p.2.1) +
      (if p.2.2.1 ≠ p.2.2.2 then 1 else 0)))
    (fun d ↦ by rw [card_posetOppPairs_rhombusPoset]; rfl)]
  rw [Fintype.sum_prod_type]
  have hinnerBT : ∀ d1 : Fin n → Bool,
      (∑ p : (Fin m → Bool) × (Bool × Bool),
        q ^ (cntL d1 * (n - cntL d1) + cntR p.1 * (m - cntR p.1) +
          (if p.2.1 = false then (n - cntL d1) + (m - cntR p.1) else cntL d1 + cntR p.1) +
          (if p.2.2 = false then (n - cntL d1) + (m - cntR p.1) else cntL d1 + cntR p.1) +
          (if p.2.1 ≠ p.2.2 then 1 else 0))) =
      ∑ d2 : Fin m → Bool, rhombusWeight n m q (cntL d1) (cntR d2) := by
    intro d1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d2 _ ↦ ?_
    have hj : cntL d1 ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
    have hk : cntR d2 ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
    exact sum_bool_prod_rhombusWeight (j := cntL d1) (k := cntR d2) q hj hk
  simp_rw [hinnerBT]
  have hparityR : ∀ j : ℕ,
      (∑ d2 : Fin m → Bool, rhombusWeight n m q j (cntR d2)) =
      (∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
        Nat.choose m ((m - b) / 2) *
          (rhombusWeight n m q j ((m - b) / 2) + rhombusWeight n m q j ((m + b) / 2))) +
      (if 2 ∣ m then Nat.choose m (m / 2) * rhombusWeight n m q j (m / 2) else 0) := by
    intro j
    rw [sum_fin_bool_eq_parity m (rhombusWeight n m q j)]
    simp only [smul_eq_mul]
  simp_rw [hparityR, Finset.sum_add_distrib]
  rw [rhombusInvolutionCount_def, rhombusH_def]
  let A : ℕ → ℕ := fun j ↦
    ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
      Nat.choose m ((m - b) / 2) *
        (rhombusWeight n m q j ((m - b) / 2) + rhombusWeight n m q j ((m + b) / 2))
  have hA : (∑ d1 : Fin n → Bool, A (cntL d1)) =
      2 * (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
            q ^ ((n ^ 2 + m ^ 2 - a ^ 2 - b ^ 2) / 4) * rhombusF n m a b q) +
      (if 2 ∣ n then
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          2 * Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) *
            q ^ ((n ^ 2 + m ^ 2 - b ^ 2) / 4) *
            (q ^ (n + m + b) + q ^ (n + m - b) + 2 * q ^ (n + m + 1))
      else 0) := by
    rw [sum_fin_bool_eq_parity n A]
    simp only [smul_eq_mul]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      obtain ⟨haIcc, hda⟩ := Finset.mem_filter.mp ha
      have han : a ≤ n := (Finset.mem_Icc.mp haIcc).2
      dsimp [A]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      obtain ⟨hbIcc, hdb⟩ := Finset.mem_filter.mp hb
      have hbm : b ≤ m := (Finset.mem_Icc.mp hbIcc).2
      rw [← mul_add, ← add_assoc, rhombusWeight_four_sum han hbm hda hdb]
      ring
    · split_ifs with hdn
      · dsimp [A]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        obtain ⟨hbIcc, hdb⟩ := Finset.mem_filter.mp hb
        have hbm : b ≤ m := (Finset.mem_Icc.mp hbIcc).2
        rw [rhombusWeight_half_left_sum hbm hdn hdb]
        ring
      · rfl
  have hB :
      (∑ d1 : Fin n → Bool,
        if 2 ∣ m then Nat.choose m (m / 2) * rhombusWeight n m q (cntL d1) (m / 2) else 0) =
      (if 2 ∣ m then
        ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
          2 * Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) *
            q ^ ((n ^ 2 + m ^ 2 - a ^ 2) / 4) *
            (q ^ (n + m + a) + q ^ (n + m - a) + 2 * q ^ (n + m + 1))
      else 0) +
      (if 2 ∣ n ∧ 2 ∣ m then
        2 * Nat.choose n (n / 2) * Nat.choose m (m / 2) *
          q ^ ((n ^ 2 + m ^ 2) / 4) * q ^ (n + m) * (q + 1)
      else 0) := by
    by_cases hdm : 2 ∣ m
    · simp only [hdm, ↓reduceIte, and_true]
      let B : ℕ → ℕ := fun j ↦ Nat.choose m (m / 2) * rhombusWeight n m q j (m / 2)
      change (∑ d1 : Fin n → Bool, B (cntL d1)) = _
      rw [sum_fin_bool_eq_parity n B]
      simp only [smul_eq_mul]
      congr 1
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        obtain ⟨haIcc, hda⟩ := Finset.mem_filter.mp ha
        have han : a ≤ n := (Finset.mem_Icc.mp haIcc).2
        dsimp [B]
        rw [← mul_add, rhombusWeight_half_right_sum han hda hdm]
        ring
      · split_ifs with hdn
        · dsimp [B]
          rw [rhombusWeight_half_both hdn hdm]
          ring
        · rfl
    · simp only [hdm, ↓reduceIte, Finset.sum_const_zero, and_false, add_zero]
  change (∑ d1 : Fin n → Bool, A (cntL d1)) +
    (∑ d1 : Fin n → Bool,
      if 2 ∣ m then Nat.choose m (m / 2) * rhombusWeight n m q (cntL d1) (m / 2) else 0) = _
  rw [hA, hB]
  ring

/-- Field-valued version of `rhombusPoset_involutions_card` in any field `F` where
`(Fintype.card K : F) ≠ 0`, writing the boundary terms with explicit positive and negative
integer powers `(q : F) ^ (c : ℤ) + (q : F) ^ (-(c : ℤ)) + 2 * (q : F)`. -/
theorem rhombusPoset_involutions_card_field {K F : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field F] (h2 : (2 : K) ≠ 0) (hq : (Fintype.card K : F) ≠ 0) (n m : ℕ) :
    (Fintype.card {g : IncidenceAlgebra K (RhombusPoset n m) // g ^ 2 = 1} : F) =
      2 * (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          (Nat.choose n ((n - a) / 2) : F) * (Nat.choose m ((m - b) / 2) : F) *
            (Fintype.card K : F) ^ ((n ^ 2 + m ^ 2 - a ^ 2 - b ^ 2) / 4) *
            (((Fintype.card K : F) ^ (m + b) + (Fintype.card K : F) ^ (m - b)) *
              ((Fintype.card K : F) ^ (n + a) + (Fintype.card K : F) ^ (n - a)) +
              4 * (Fintype.card K : F) ^ (n + m + 1))) +
      ((if 2 ∣ n then
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          2 * (Nat.choose n (n / 2) : F) * (Nat.choose m ((m - b) / 2) : F) *
            (Fintype.card K : F) ^ ((n ^ 2 + m ^ 2 - b ^ 2) / 4) *
            ((Fintype.card K : F) ^ (n + m : ℕ) *
              ((Fintype.card K : F) ^ (b : ℤ) + (Fintype.card K : F) ^ (-(b : ℤ)) +
                2 * (Fintype.card K : F)))
      else 0) +
      (if 2 ∣ m then
        ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
          2 * (Nat.choose n ((n - a) / 2) : F) * (Nat.choose m (m / 2) : F) *
            (Fintype.card K : F) ^ ((n ^ 2 + m ^ 2 - a ^ 2) / 4) *
            ((Fintype.card K : F) ^ (n + m : ℕ) *
              ((Fintype.card K : F) ^ (a : ℤ) + (Fintype.card K : F) ^ (-(a : ℤ)) +
                2 * (Fintype.card K : F)))
      else 0) +
      (if 2 ∣ n ∧ 2 ∣ m then
        2 * (Nat.choose n (n / 2) : F) * (Nat.choose m (m / 2) : F) *
          (Fintype.card K : F) ^ ((n ^ 2 + m ^ 2) / 4) * (Fintype.card K : F) ^ (n + m) *
          ((Fintype.card K : F) + 1)
      else 0)) := by
  rw [rhombusPoset_involutions_card h2 n m, rhombusInvolutionCount_def, Nat.cast_add,
    rhombusH_cast_field n m (Fintype.card K) hq]
  push_cast [rhombusF_def]
  rfl

/-! ### 4. Concrete Benchmarks and Discrepancy Counterexample Witness -/

/-- Exact involution count `416` for `RhombusPoset 1 1` over `𝔽_3` (`q = 3`), matching the
four-element Boolean diamond poset `Finset (Fin 2)`. -/
theorem card_involution_rhombusPoset_one_one_zmod3 :
    Fintype.card {g : IncidenceAlgebra (ZMod 3) (RhombusPoset 1 1) // g ^ 2 = 1} = 416 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [rhombusPoset_involutions_card h2 1 1, ZMod.card 3]
  decide

/-- Exact involution count `5312` for `RhombusPoset 2 1` over `𝔽_3` (`q = 3`), contrasting with
`3024` obtained by replacing `1 ≤ a ≤ n` with `1 ≤ a ≤ m` (`Finset.Icc 1 1`) in the first
summation. -/
theorem erratum_t4_counterexample_zmod3 :
    Fintype.card {g : IncidenceAlgebra (ZMod 3) (RhombusPoset 2 1) // g ^ 2 = 1} = 5312 ∧
      2 * (∑ a ∈ (Finset.Icc 1 1).filter (fun a ↦ 2 ∣ 2 - a),
        ∑ b ∈ (Finset.Icc 1 1).filter (fun b ↦ 2 ∣ 1 - b),
          Nat.choose 2 ((2 - a) / 2) * Nat.choose 1 ((1 - b) / 2) *
            3 ^ ((2 ^ 2 + 1 ^ 2 - a ^ 2 - b ^ 2) / 4) * rhombusF 2 1 a b 3) +
      rhombusH 2 1 3 = 3024 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, by decide⟩
  rw [rhombusPoset_involutions_card h2 2 1, ZMod.card 3]
  decide

end Papers.arxiv_1907_06805
