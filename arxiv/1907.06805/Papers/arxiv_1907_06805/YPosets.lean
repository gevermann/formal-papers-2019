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
# Involutions on Incidence Algebras of Y Posets and General Finite Posets

Closed-form enumeration of involutions (`g ^ 2 = 1`) in the incidence algebra `IncidenceAlgebra K
(YPoset n m l)` over a finite field `K` with `(2 : K) ≠ 0`, parity-case decomposition of the
boundary correction term `yPosetH`, general finite-poset involution enumeration via opposite-sign
ordered pairs, and a concrete counterexample witnessing the summation-bound discrepancy in the
sixth parity-correction term.

## Main declarations

- **Y poset counting functions and parity cases**: `yPosetF`, `yPosetF_def`, `yPosetH`,
  `yPosetH_def`, `yPosetInvolutionCount`, `yPosetInvolutionCount_def`, `yPosetH_cases`.
- **Y poset involution enumeration**: `yPoset_involutions_card`.
- **General finite poset involution enumeration**: `general_poset_involutions_eq_sum_fiber`,
  `general_poset_involutions_card`.
- **Discrepancy witness**: `erratum_t3_counterexample_zmod3`.

## Source correspondence

- `involutionsfiniteposet.tex` (`arXiv:1907.06805v1`):
  - `yPosetF`, `yPosetH`, `yPosetInvolutionCount`, `yPosetH_cases`, `yPoset_involutions_card`:
    Theorem 1.4 (with repaired upper bound `1 ≤ a ≤ n` in the `α₆` summation).
  - `general_poset_involutions_eq_sum_fiber`, `general_poset_involutions_card`: Section 6
    Conclusions (general finite-poset involution count).

## Formalization notes

- In Theorem 1.4 of `arXiv:1907.06805v1`, the `α₆` summation index ranges over
  `1 ≤ a ≤ l` (`2 ∣ n - a`), whereas `a` measures the stem diagonal imbalance (`1 ≤ a ≤ n`), as
  used in the proof of Theorem 1.4 and in Table 4. For `(n, m, l) = (3, 2, 2)` over `𝔽_3`
  (`q = 3`), the true number of involutions in `I(YPoset 3 2 2, 𝔽_3)` is `5020544`, whereas
  restricting `a` to `1 ≤ a ≤ l` yields `4968056` (`erratum_t3_counterexample_zmod3`).
-/

@[expose] public section

namespace Papers.arxiv_1907_06805

open scoped IncidenceInvolution

/-! ### 1. Y Poset Counting Functions and Parity-Case Decomposition -/

/-- Main exponential factor `F(a, b, c)` in the `YPoset n m l` involution count formula,
evaluated at `q`. -/
def yPosetF (n m l a b c q : ℕ) : ℕ :=
  2 * (q ^ ((n * (m + l) + a * (b + c)) / 2) +
    q ^ ((n * (m + l) + a * b - a * c) / 2) +
    q ^ ((n * (m + l) - a * (b + c)) / 2) +
    q ^ ((n * (m + l) + a * c - a * b) / 2))

/-- Definitional unfolding of `yPosetF`. -/
theorem yPosetF_def (n m l a b c q : ℕ) :
    yPosetF n m l a b c q =
      2 * (q ^ ((n * (m + l) + a * (b + c)) / 2) +
        q ^ ((n * (m + l) + a * b - a * c) / 2) +
        q ^ ((n * (m + l) - a * (b + c)) / 2) +
        q ^ ((n * (m + l) + a * c - a * b) / 2)) := rfl

/-- Boundary parity-correction term `h(n, m, l)` in the `YPoset n m l` involution count formula,
evaluated at `q`. -/
def yPosetH (n m l q : ℕ) : ℕ :=
  (if 2 ∣ n then
    ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
      ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
        Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) * Nat.choose l ((l - c) / 2) *
          q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2 - c ^ 2) / 4) * (4 * q ^ (n * (m + l) / 2))
  else 0) +
  (if 2 ∣ m then
    ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
      ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
        Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) * Nat.choose l ((l - c) / 2) *
          q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - c ^ 2) / 4) *
          (2 * q ^ (n * m / 2) * (q ^ ((n * l - a * c) / 2) + q ^ ((n * l + a * c) / 2)))
  else 0) +
  (if 2 ∣ l then
    ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
      ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
        Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) * Nat.choose l (l / 2) *
          q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2) / 4) *
          (2 * q ^ (l * n / 2) * (q ^ ((n * m - a * b) / 2) + q ^ ((n * m + a * b) / 2)))
  else 0) +
  (if 2 ∣ n ∧ 2 ∣ m then
    ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
      Nat.choose n (n / 2) * Nat.choose m (m / 2) * Nat.choose l ((l - c) / 2) *
        q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - c ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))
  else 0) +
  (if 2 ∣ n ∧ 2 ∣ l then
    ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
      Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) * Nat.choose l (l / 2) *
        q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))
  else 0) +
  (if 2 ∣ m ∧ 2 ∣ l then
    ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
      Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) * Nat.choose l (l / 2) *
        q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))
  else 0) +
  (if 2 ∣ n ∧ 2 ∣ m ∧ 2 ∣ l then
    Nat.choose n (n / 2) * Nat.choose m (m / 2) * Nat.choose l (l / 2) *
      q ^ ((n ^ 2 + m ^ 2 + l ^ 2) / 4) * q ^ (n * (m + l) / 2)
  else 0)

/-- Definitional unfolding of `yPosetH`. -/
theorem yPosetH_def (n m l q : ℕ) :
    yPosetH n m l q =
      (if 2 ∣ n then
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
            Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) *
              Nat.choose l ((l - c) / 2) *
              q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2 - c ^ 2) / 4) *
              (4 * q ^ (n * (m + l) / 2))
      else 0) +
      (if 2 ∣ m then
        ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
          ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
            Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) *
              Nat.choose l ((l - c) / 2) *
              q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - c ^ 2) / 4) *
              (2 * q ^ (n * m / 2) *
                (q ^ ((n * l - a * c) / 2) + q ^ ((n * l + a * c) / 2)))
      else 0) +
      (if 2 ∣ l then
        ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
          ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
            Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
              Nat.choose l (l / 2) *
              q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2) / 4) *
              (2 * q ^ (l * n / 2) *
                (q ^ ((n * m - a * b) / 2) + q ^ ((n * m + a * b) / 2)))
      else 0) +
      (if 2 ∣ n ∧ 2 ∣ m then
        ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
          Nat.choose n (n / 2) * Nat.choose m (m / 2) * Nat.choose l ((l - c) / 2) *
            q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - c ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))
      else 0) +
      (if 2 ∣ n ∧ 2 ∣ l then
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) * Nat.choose l (l / 2) *
            q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))
      else 0) +
      (if 2 ∣ m ∧ 2 ∣ l then
        ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
          Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) * Nat.choose l (l / 2) *
            q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))
      else 0) +
      (if 2 ∣ n ∧ 2 ∣ m ∧ 2 ∣ l then
        Nat.choose n (n / 2) * Nat.choose m (m / 2) * Nat.choose l (l / 2) *
          q ^ ((n ^ 2 + m ^ 2 + l ^ 2) / 4) * q ^ (n * (m + l) / 2)
      else 0) := rfl

/-- Closed-form count of involutions in `IncidenceAlgebra K (YPoset n m l)` at `q = Fintype.card K`.
-/
def yPosetInvolutionCount (n m l q : ℕ) : ℕ :=
  (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
    ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
      ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
        Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
          Nat.choose l ((l - c) / 2) *
          q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2 - c ^ 2) / 4) *
          yPosetF n m l a b c q) +
  yPosetH n m l q

/-- Definitional unfolding of `yPosetInvolutionCount`. -/
theorem yPosetInvolutionCount_def (n m l q : ℕ) :
    yPosetInvolutionCount n m l q =
      (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
            Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
              Nat.choose l ((l - c) / 2) *
              q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2 - c ^ 2) / 4) *
              yPosetF n m l a b c q) +
      yPosetH n m l q := rfl

/-- Explicit eight-case parity decomposition `(i)`–`(viii)` of `yPosetH n m l q` with indicator
coefficients `α₁, ..., α₇ ∈ {0, 1}`. -/
theorem yPosetH_cases (n m l q : ℕ) :
    ∃ α₁ α₂ α₃ α₄ α₅ α₆ α₇ : ℕ,
      α₁ ∈ ({0, 1} : Finset ℕ) ∧ α₂ ∈ ({0, 1} : Finset ℕ) ∧
      α₃ ∈ ({0, 1} : Finset ℕ) ∧ α₄ ∈ ({0, 1} : Finset ℕ) ∧
      α₅ ∈ ({0, 1} : Finset ℕ) ∧ α₆ ∈ ({0, 1} : Finset ℕ) ∧
      α₇ ∈ ({0, 1} : Finset ℕ) ∧
      yPosetH n m l q =
        α₁ * (∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
            Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) *
              Nat.choose l ((l - c) / 2) *
              q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2 - c ^ 2) / 4) *
              (4 * q ^ (n * (m + l) / 2))) +
        α₂ * (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
          ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
            Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) *
              Nat.choose l ((l - c) / 2) *
              q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - c ^ 2) / 4) *
              (2 * q ^ (n * m / 2) *
                (q ^ ((n * l - a * c) / 2) + q ^ ((n * l + a * c) / 2)))) +
        α₃ * (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
          ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
            Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
              Nat.choose l (l / 2) *
              q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2) / 4) *
              (2 * q ^ (l * n / 2) *
                (q ^ ((n * m - a * b) / 2) + q ^ ((n * m + a * b) / 2)))) +
        α₄ * (∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
          Nat.choose n (n / 2) * Nat.choose m (m / 2) * Nat.choose l ((l - c) / 2) *
            q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - c ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))) +
        α₅ * (∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) * Nat.choose l (l / 2) *
            q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))) +
        α₆ * (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
          Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) * Nat.choose l (l / 2) *
            q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))) +
        α₇ * (Nat.choose n (n / 2) * Nat.choose m (m / 2) * Nat.choose l (l / 2) *
          q ^ ((n ^ 2 + m ^ 2 + l ^ 2) / 4) * q ^ (n * (m + l) / 2)) ∧
      (¬ 2 ∣ n ∧ ¬ 2 ∣ m ∧ ¬ 2 ∣ l →
        α₁ = 0 ∧ α₂ = 0 ∧ α₃ = 0 ∧ α₄ = 0 ∧ α₅ = 0 ∧ α₆ = 0 ∧ α₇ = 0) ∧
      (2 ∣ n ∧ ¬ 2 ∣ m ∧ ¬ 2 ∣ l →
        α₁ = 1 ∧ α₂ = 0 ∧ α₃ = 0 ∧ α₄ = 0 ∧ α₅ = 0 ∧ α₆ = 0 ∧ α₇ = 0) ∧
      (¬ 2 ∣ n ∧ 2 ∣ m ∧ ¬ 2 ∣ l →
        α₁ = 0 ∧ α₂ = 1 ∧ α₃ = 0 ∧ α₄ = 0 ∧ α₅ = 0 ∧ α₆ = 0 ∧ α₇ = 0) ∧
      (¬ 2 ∣ n ∧ ¬ 2 ∣ m ∧ 2 ∣ l →
        α₁ = 0 ∧ α₂ = 0 ∧ α₃ = 1 ∧ α₄ = 0 ∧ α₅ = 0 ∧ α₆ = 0 ∧ α₇ = 0) ∧
      (2 ∣ n ∧ 2 ∣ m ∧ ¬ 2 ∣ l →
        α₁ = 1 ∧ α₂ = 1 ∧ α₃ = 0 ∧ α₄ = 1 ∧ α₅ = 0 ∧ α₆ = 0 ∧ α₇ = 0) ∧
      (2 ∣ n ∧ ¬ 2 ∣ m ∧ 2 ∣ l →
        α₁ = 1 ∧ α₂ = 0 ∧ α₃ = 1 ∧ α₄ = 0 ∧ α₅ = 1 ∧ α₆ = 0 ∧ α₇ = 0) ∧
      (¬ 2 ∣ n ∧ 2 ∣ m ∧ 2 ∣ l →
        α₁ = 0 ∧ α₂ = 1 ∧ α₃ = 1 ∧ α₄ = 0 ∧ α₅ = 0 ∧ α₆ = 1 ∧ α₇ = 0) ∧
      (2 ∣ n ∧ 2 ∣ m ∧ 2 ∣ l →
        α₁ = 1 ∧ α₂ = 1 ∧ α₃ = 1 ∧ α₄ = 1 ∧ α₅ = 1 ∧ α₆ = 1 ∧ α₇ = 1) := by
  classical
  refine ⟨if 2 ∣ n then 1 else 0, if 2 ∣ m then 1 else 0, if 2 ∣ l then 1 else 0,
    if 2 ∣ n ∧ 2 ∣ m then 1 else 0, if 2 ∣ n ∧ 2 ∣ l then 1 else 0,
    if 2 ∣ m ∧ 2 ∣ l then 1 else 0, if 2 ∣ n ∧ 2 ∣ m ∧ 2 ∣ l then 1 else 0, ?_⟩
  have hmem : ∀ P : Prop, [Decidable P] → (if P then (1 : ℕ) else 0) ∈ ({0, 1} : Finset ℕ) := by
    intro P _
    split_ifs <;> simp
  refine ⟨hmem _, hmem _, hmem _, hmem _, hmem _, hmem _, hmem _, ?_, ?_⟩
  · rw [yPosetH_def]
    by_cases hn : 2 ∣ n <;> by_cases hm : 2 ∣ m <;> by_cases hl : 2 ∣ l <;>
      simp [hn, hm, hl]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨hn, hm, hl⟩ <;> simp [hn, hm, hl]

/-! ### 2. Exponent Arithmetic and Branch-Sum Helpers -/

private lemma four_dvd_sq_sub_sq {n a : ℕ} (ha : a ≤ n) (hdvd : 2 ∣ n - a) :
    4 ∣ n ^ 2 - a ^ 2 := by
  rcases hdvd with ⟨j, hj⟩
  have hn : n = 2 * j + a := by omega
  have hle : a ^ 2 ≤ (2 * j + a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  refine ⟨j * (j + a), ?_⟩
  rw [hn]
  zify [hle]
  ring

private lemma four_dvd_sq {n : ℕ} (hdvd : 2 ∣ n) : 4 ∣ n ^ 2 := by
  rcases hdvd with ⟨j, rfl⟩
  exact ⟨j * j, by ring⟩

private lemma div_four_add_three {X Y Z : ℕ} (hX : 4 ∣ X) (hY : 4 ∣ Y) (hZ : 4 ∣ Z) :
    X / 4 + Y / 4 + Z / 4 = (X + Y + Z) / 4 := by
  rcases hX with ⟨x, rfl⟩
  rcases hY with ⟨y, rfl⟩
  rcases hZ with ⟨z, rfl⟩
  omega

private lemma two_dvd_mul_sub_mul {n m a b : ℕ} (ha : a ≤ n) (hb : b ≤ m)
    (hda : 2 ∣ n - a) (hdb : 2 ∣ m - b) : 2 ∣ n * m - a * b := by
  rcases hda with ⟨j, hj⟩
  rcases hdb with ⟨k, hk⟩
  have hn : n = 2 * j + a := by omega
  have hm : m = 2 * k + b := by omega
  have hab : a * b ≤ (2 * j + a) * (2 * k + b) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨2 * j * k + j * b + a * k, ?_⟩
  rw [hn, hm]
  zify [hab]
  ring

private lemma two_dvd_mul_add_mul {n m a b : ℕ} (ha : a ≤ n) (hb : b ≤ m)
    (hda : 2 ∣ n - a) (hdb : 2 ∣ m - b) : 2 ∣ n * m + a * b := by
  rcases hda with ⟨j, hj⟩
  rcases hdb with ⟨k, hk⟩
  have hn : n = 2 * j + a := by omega
  have hm : m = 2 * k + b := by omega
  refine ⟨2 * j * k + j * b + a * k + a * b, ?_⟩
  rw [hn, hm]
  ring

private lemma div_two_add_div_two {U V : ℕ} (hU : 2 ∣ U) (hV : 2 ∣ V) :
    U / 2 + V / 2 = (U + V) / 2 := by
  rcases hU with ⟨u, rfl⟩
  rcases hV with ⟨v, rfl⟩
  omega

private def yBranchSum (n m q j : ℕ) : ℕ :=
  ∑ d : Fin m → Bool,
    q ^ ((Finset.univ.filter fun i : Fin m ↦ d i = false).card *
      (m - (Finset.univ.filter fun i : Fin m ↦ d i = false).card) +
      (j * (m - (Finset.univ.filter fun i : Fin m ↦ d i = false).card) +
        (n - j) * (Finset.univ.filter fun i : Fin m ↦ d i = false).card))

private def yBranchOddMain (n m a q : ℕ) : ℕ :=
  ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
    Nat.choose m ((m - b) / 2) * q ^ ((m ^ 2 - b ^ 2) / 4) *
      (q ^ ((n * m - a * b) / 2) + q ^ ((n * m + a * b) / 2))

private def yBranchEvenMain (n m q : ℕ) : ℕ :=
  ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
    Nat.choose m ((m - b) / 2) * q ^ ((m ^ 2 - b ^ 2) / 4) * (2 * q ^ (n * m / 2))

private def yBranchCenter (n m q : ℕ) : ℕ :=
  if 2 ∣ m then Nat.choose m (m / 2) * q ^ (m ^ 2 / 4) * q ^ (n * m / 2) else 0

private lemma yBranchSum_eq_of_cross (n m q j : ℕ) (f₁ f₂ : ℕ → ℕ) (g₀ : ℕ)
    (hf : ∀ b, b ≤ m → 2 ∣ m - b →
      j * ((m + b) / 2) + (n - j) * ((m - b) / 2) = f₁ b ∧
      j * ((m - b) / 2) + (n - j) * ((m + b) / 2) = f₂ b)
    (hg : 2 ∣ m → j * (m - m / 2) + (n - j) * (m / 2) = g₀) :
    yBranchSum n m q j =
      (∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
        Nat.choose m ((m - b) / 2) * q ^ ((m ^ 2 - b ^ 2) / 4) *
          (q ^ f₁ b + q ^ f₂ b)) +
      if 2 ∣ m then Nat.choose m (m / 2) * q ^ (m ^ 2 / 4) * q ^ g₀ else 0 := by
  rw [yBranchSum, sum_fin_bool_eq_parity m
    (fun k ↦ q ^ (k * (m - k) + (j * (m - k) + (n - j) * k)))]
  simp only [smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    rcases hb with ⟨⟨_, hbm⟩, hdb⟩
    have hsub1 : m - (m - b) / 2 = (m + b) / 2 := by omega
    have hsub2 : m - (m + b) / 2 = (m - b) / 2 := by omega
    have hq1 : ((m - b) / 2) * ((m + b) / 2) = (m ^ 2 - b ^ 2) / 4 :=
      mul_sub_eq_sq_sub_sq_div_four hbm hdb
    have hq2 : ((m + b) / 2) * ((m - b) / 2) = (m ^ 2 - b ^ 2) / 4 := by
      rw [mul_comm]
      exact hq1
    obtain ⟨hc1, hc2⟩ := hf b hbm hdb
    rw [hsub1, hsub2, hq1, hq2, hc1, hc2, pow_add, pow_add]
    ring
  · by_cases hdm : 2 ∣ m
    · simp only [hdm, ↓reduceIte]
      have hq : (m / 2) * (m - m / 2) = m ^ 2 / 4 := half_mul_sub_half hdm
      rw [hq, hg hdm, pow_add, mul_assoc]
    · simp [hdm]

private lemma yBranchSum_sub_eq {n m q a : ℕ} (ha : a ≤ n) (hda : 2 ∣ n - a) :
    yBranchSum n m q ((n - a) / 2) = yBranchOddMain n m a q + yBranchCenter n m q := by
  have hsub : n - (n - a) / 2 = (n + a) / 2 := by omega
  rw [yBranchSum_eq_of_cross n m q ((n - a) / 2)
    (fun b ↦ (n * m - a * b) / 2) (fun b ↦ (n * m + a * b) / 2) (n * m / 2)]
  · rfl
  · intro b hbm hdb
    rw [hsub]
    exact ⟨cross_opp_eq_mul_sub_div_two ha hbm hda hdb,
      cross_same_eq_mul_add_div_two ha hbm hda hdb⟩
  · intro hdm
    rw [hsub]
    exact cross_half_right_opp_eq_mul_div_two ha hda hdm

private lemma yBranchSum_add_eq {n m q a : ℕ} (ha : a ≤ n) (hda : 2 ∣ n - a) :
    yBranchSum n m q ((n + a) / 2) = yBranchOddMain n m a q + yBranchCenter n m q := by
  have hsub : n - (n + a) / 2 = (n - a) / 2 := by omega
  rw [yBranchSum_eq_of_cross n m q ((n + a) / 2)
    (fun b ↦ (n * m + a * b) / 2) (fun b ↦ (n * m - a * b) / 2) (n * m / 2)]
  · congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [add_comm (q ^ ((n * m + a * b) / 2))]
  · intro b hbm hdb
    rw [hsub]
    refine ⟨?_, ?_⟩
    · rw [add_comm]
      exact cross_same_eq_mul_add_div_two ha hbm hda hdb
    · rw [add_comm]
      exact cross_opp_eq_mul_sub_div_two ha hbm hda hdb
  · intro hdm
    have hm2 : m - m / 2 = m / 2 := by omega
    rw [hsub]
    simpa [hm2, add_comm] using cross_half_right_opp_eq_mul_div_two ha hda hdm

private lemma yBranchSum_half_eq {n m q : ℕ} (hdn : 2 ∣ n) :
    yBranchSum n m q (n / 2) = yBranchEvenMain n m q + yBranchCenter n m q := by
  rw [yBranchSum_eq_of_cross n m q (n / 2)
    (fun _ ↦ n * m / 2) (fun _ ↦ n * m / 2) (n * m / 2)]
  · congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← two_mul]
  · intro b hbm hdb
    have hn2 : n - n / 2 = n / 2 := by omega
    refine ⟨cross_half_left_opp_eq_mul_div_two hbm hdn hdb, ?_⟩
    simpa [hn2, add_comm] using cross_half_left_opp_eq_mul_div_two hbm hdn hdb
  · intro hdm
    exact cross_half_both_opp_eq_mul_div_two hdn hdm

/-! ### 3. Bilinear Sum Contraction Helpers -/

private lemma sum_filter_icc2_eq {m l : ℕ} {f g : ℕ → ℕ → ℕ}
    (hfg : ∀ b ≤ m, 2 ∣ m - b → ∀ c ≤ l, 2 ∣ l - c → f b c = g b c) :
    (∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
      ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c), f b c) =
    (∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
      ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c), g b c) := by
  refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun c hc ↦ ?_
  obtain ⟨hbIcc, hdb⟩ := Finset.mem_filter.mp hb
  obtain ⟨hcIcc, hdc⟩ := Finset.mem_filter.mp hc
  exact hfg b (Finset.mem_Icc.mp hbIcc).2 hdb c (Finset.mem_Icc.mp hcIcc).2 hdc

private lemma sum_filter_icc_eq {m : ℕ} {f g : ℕ → ℕ}
    (hfg : ∀ b ≤ m, 2 ∣ m - b → f b = g b) :
    (∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b), f b) =
    (∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b), g b) := by
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  obtain ⟨hbIcc, hdb⟩ := Finset.mem_filter.mp hb
  exact hfg b (Finset.mem_Icc.mp hbIcc).2 hdb

private lemma yPoset_main_sum_eq {n m l q a : ℕ} (ha : a ≤ n) (hda : 2 ∣ n - a) :
    2 * (yBranchOddMain n m a q * yBranchOddMain n l a q) =
      ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
        ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
          Nat.choose m ((m - b) / 2) * Nat.choose l ((l - c) / 2) *
            q ^ ((m ^ 2 - b ^ 2) / 4 + (l ^ 2 - c ^ 2) / 4) * yPosetF n m l a b c q := by
  rw [yBranchOddMain, yBranchOddMain, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine sum_filter_icc2_eq fun b hbm hdb c hcl hdc ↦ ?_
  have hab_le : a * b ≤ n * m := Nat.mul_le_mul ha hbm
  have hac_le : a * c ≤ n * l := Nat.mul_le_mul ha hcl
  have hsub_ab : 2 ∣ n * m - a * b := two_dvd_mul_sub_mul ha hbm hda hdb
  have hadd_ab : 2 ∣ n * m + a * b := two_dvd_mul_add_mul ha hbm hda hdb
  have hsub_ac : 2 ∣ n * l - a * c := two_dvd_mul_sub_mul ha hcl hda hdc
  have hadd_ac : 2 ∣ n * l + a * c := two_dvd_mul_add_mul ha hcl hda hdc
  have h24 : (n * m + a * b) / 2 + (n * l + a * c) / 2 =
      (n * (m + l) + a * (b + c)) / 2 := by
    rw [div_two_add_div_two hadd_ab hadd_ac, show n * m + a * b + (n * l + a * c) =
      n * (m + l) + a * (b + c) by ring]
  have h23 : (n * m + a * b) / 2 + (n * l - a * c) / 2 =
      (n * (m + l) + a * b - a * c) / 2 := by
    have hle : a * c ≤ n * (m + l) + a * b :=
      le_trans hac_le (by rw [Nat.mul_add]; omega)
    rw [div_two_add_div_two hadd_ab hsub_ac, show n * m + a * b + (n * l - a * c) =
      n * (m + l) + a * b - a * c by zify [hac_le, hle]; ring]
  have h13 : (n * m - a * b) / 2 + (n * l - a * c) / 2 =
      (n * (m + l) - a * (b + c)) / 2 := by
    have hle : a * (b + c) ≤ n * (m + l) := Nat.mul_le_mul ha (Nat.add_le_add hbm hcl)
    rw [div_two_add_div_two hsub_ab hsub_ac, show (n * m - a * b) + (n * l - a * c) =
      n * (m + l) - a * (b + c) by zify [hab_le, hac_le, hle]; ring]
  have h14 : (n * m - a * b) / 2 + (n * l + a * c) / 2 =
      (n * (m + l) + a * c - a * b) / 2 := by
    have hle : a * b ≤ n * (m + l) + a * c := le_trans hab_le (by omega)
    rw [div_two_add_div_two hsub_ab hadd_ac, show (n * m - a * b) + (n * l + a * c) =
      n * (m + l) + a * c - a * b by zify [hab_le, hle]; ring]
  calc
    2 * ((Nat.choose m ((m - b) / 2) * q ^ ((m ^ 2 - b ^ 2) / 4) *
          (q ^ ((n * m - a * b) / 2) + q ^ ((n * m + a * b) / 2))) *
        (Nat.choose l ((l - c) / 2) * q ^ ((l ^ 2 - c ^ 2) / 4) *
          (q ^ ((n * l - a * c) / 2) + q ^ ((n * l + a * c) / 2))))
      = Nat.choose m ((m - b) / 2) * Nat.choose l ((l - c) / 2) *
          (q ^ ((m ^ 2 - b ^ 2) / 4) * q ^ ((l ^ 2 - c ^ 2) / 4)) *
          (2 * (q ^ ((n * m + a * b) / 2) * q ^ ((n * l + a * c) / 2) +
            q ^ ((n * m + a * b) / 2) * q ^ ((n * l - a * c) / 2) +
            q ^ ((n * m - a * b) / 2) * q ^ ((n * l - a * c) / 2) +
            q ^ ((n * m - a * b) / 2) * q ^ ((n * l + a * c) / 2))) := by
            ring
    _ = Nat.choose m ((m - b) / 2) * Nat.choose l ((l - c) / 2) *
          q ^ ((m ^ 2 - b ^ 2) / 4 + (l ^ 2 - c ^ 2) / 4) * yPosetF n m l a b c q := by
          rw [yPosetF_def, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
            h24, h23, h13, h14]

private lemma yPoset_center_left_odd_eq (n m l q a : ℕ) :
    2 * (yBranchCenter n m q * yBranchOddMain n l a q) =
      if 2 ∣ m then
        ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
          Nat.choose m (m / 2) * Nat.choose l ((l - c) / 2) *
            q ^ (m ^ 2 / 4 + (l ^ 2 - c ^ 2) / 4) *
            (2 * q ^ (n * m / 2) * (q ^ ((n * l - a * c) / 2) + q ^ ((n * l + a * c) / 2)))
      else 0 := by
  by_cases hm : 2 ∣ m
  · simp only [yBranchCenter, yBranchOddMain, hm, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [pow_add]
    ring
  · simp [yBranchCenter, hm]

private lemma yPoset_center_right_odd_eq (n m l q a : ℕ) :
    2 * (yBranchOddMain n m a q * yBranchCenter n l q) =
      if 2 ∣ l then
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          Nat.choose m ((m - b) / 2) * Nat.choose l (l / 2) *
            q ^ ((m ^ 2 - b ^ 2) / 4 + l ^ 2 / 4) *
            (2 * q ^ (l * n / 2) * (q ^ ((n * m - a * b) / 2) + q ^ ((n * m + a * b) / 2)))
      else 0 := by
  by_cases hl : 2 ∣ l
  · simp only [yBranchCenter, yBranchOddMain, hl, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pow_add, Nat.mul_comm l n]
    ring
  · simp [yBranchCenter, hl]

private lemma yPoset_center_both_odd_eq (n m l q : ℕ) :
    2 * (yBranchCenter n m q * yBranchCenter n l q) =
      if 2 ∣ m ∧ 2 ∣ l then
        Nat.choose m (m / 2) * Nat.choose l (l / 2) *
          q ^ (m ^ 2 / 4 + l ^ 2 / 4) * (2 * q ^ (n * (m + l) / 2))
      else 0 := by
  by_cases hm : 2 ∣ m <;> by_cases hl : 2 ∣ l
  · simp only [yBranchCenter, hm, hl, and_self, ↓reduceIte]
    have hml : n * m / 2 + n * l / 2 = n * (m + l) / 2 := by
      rw [div_two_add_div_two (dvd_mul_of_dvd_right hm n) (dvd_mul_of_dvd_right hl n),
        ← Nat.mul_add]
    calc
      2 * (Nat.choose m (m / 2) * q ^ (m ^ 2 / 4) * q ^ (n * m / 2) *
          (Nat.choose l (l / 2) * q ^ (l ^ 2 / 4) * q ^ (n * l / 2)))
        = Nat.choose m (m / 2) * Nat.choose l (l / 2) *
            (q ^ (m ^ 2 / 4) * q ^ (l ^ 2 / 4)) *
            (2 * (q ^ (n * m / 2) * q ^ (n * l / 2))) := by ring
      _ = Nat.choose m (m / 2) * Nat.choose l (l / 2) *
            q ^ (m ^ 2 / 4 + l ^ 2 / 4) * (2 * q ^ (n * (m + l) / 2)) := by
            rw [← pow_add, ← pow_add, hml]
  · simp [yBranchCenter, hm, hl]
  · simp [yBranchCenter, hm, hl]
  · simp [yBranchCenter, hm, hl]

private lemma yPoset_even_stem_eq {n m l q : ℕ} (hdn : 2 ∣ n) :
    Nat.choose n (n / 2) * q ^ (n ^ 2 / 4) *
      ((yBranchEvenMain n m q + yBranchCenter n m q) *
        (yBranchEvenMain n l q + yBranchCenter n l q)) =
      (∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
        ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
          Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) *
            Nat.choose l ((l - c) / 2) *
            q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2 - c ^ 2) / 4) *
            (4 * q ^ (n * (m + l) / 2))) +
      (if 2 ∣ m then
        ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
          Nat.choose n (n / 2) * Nat.choose m (m / 2) * Nat.choose l ((l - c) / 2) *
            q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - c ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))
      else 0) +
      (if 2 ∣ l then
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) * Nat.choose l (l / 2) *
            q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))
      else 0) +
      (if 2 ∣ m ∧ 2 ∣ l then
        Nat.choose n (n / 2) * Nat.choose m (m / 2) * Nat.choose l (l / 2) *
          q ^ ((n ^ 2 + m ^ 2 + l ^ 2) / 4) * q ^ (n * (m + l) / 2)
      else 0) := by
  have hml : n * m / 2 + n * l / 2 = n * (m + l) / 2 := by
    rw [div_two_add_div_two (dvd_mul_of_dvd_left hdn m) (dvd_mul_of_dvd_left hdn l),
      ← Nat.mul_add]
  have h4n : 4 ∣ n ^ 2 := four_dvd_sq hdn
  have hexp :
      Nat.choose n (n / 2) * q ^ (n ^ 2 / 4) *
        ((yBranchEvenMain n m q + yBranchCenter n m q) *
          (yBranchEvenMain n l q + yBranchCenter n l q)) =
      Nat.choose n (n / 2) * q ^ (n ^ 2 / 4) * (yBranchEvenMain n m q * yBranchEvenMain n l q) +
      Nat.choose n (n / 2) * q ^ (n ^ 2 / 4) * (yBranchCenter n m q * yBranchEvenMain n l q) +
      Nat.choose n (n / 2) * q ^ (n ^ 2 / 4) * (yBranchEvenMain n m q * yBranchCenter n l q) +
      Nat.choose n (n / 2) * q ^ (n ^ 2 / 4) * (yBranchCenter n m q * yBranchCenter n l q) := by
    ring
  rw [hexp]
  congr 1
  · congr 1
    · congr 1
      · rw [yBranchEvenMain, yBranchEvenMain, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine sum_filter_icc2_eq fun b hbm hdb c hcl hdc ↦ ?_
        have hb2 : b ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hbm 2
        have hc2 : c ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left hcl 2
        have hle1 : b ^ 2 ≤ n ^ 2 + m ^ 2 + l ^ 2 := by omega
        have hle2 : c ^ 2 ≤ n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2 := by omega
        have hqexp : n ^ 2 / 4 + (m ^ 2 - b ^ 2) / 4 + (l ^ 2 - c ^ 2) / 4 =
            (n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2 - c ^ 2) / 4 := by
          rw [div_four_add_three h4n (four_dvd_sq_sub_sq hbm hdb)
            (four_dvd_sq_sub_sq hcl hdc),
            show n ^ 2 + (m ^ 2 - b ^ 2) + (l ^ 2 - c ^ 2) =
              n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2 - c ^ 2 by zify [hb2, hc2, hle1, hle2]; ring]
        calc
          Nat.choose n (n / 2) * q ^ (n ^ 2 / 4) *
            ((Nat.choose m ((m - b) / 2) * q ^ ((m ^ 2 - b ^ 2) / 4) * (2 * q ^ (n * m / 2))) *
              (Nat.choose l ((l - c) / 2) * q ^ ((l ^ 2 - c ^ 2) / 4) * (2 * q ^ (n * l / 2))))
            = Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) *
                Nat.choose l ((l - c) / 2) *
                (q ^ (n ^ 2 / 4) * q ^ ((m ^ 2 - b ^ 2) / 4) * q ^ ((l ^ 2 - c ^ 2) / 4)) *
                (4 * (q ^ (n * m / 2) * q ^ (n * l / 2))) := by ring
          _ = Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) *
                Nat.choose l ((l - c) / 2) *
                q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2 - c ^ 2) / 4) *
                (4 * q ^ (n * (m + l) / 2)) := by
                rw [← pow_add, ← pow_add, hqexp, ← pow_add, hml]
      · by_cases hm : 2 ∣ m
        · simp only [yBranchCenter, yBranchEvenMain, hm]
          simp_rw [Finset.mul_sum]
          refine sum_filter_icc_eq fun c hcl hdc ↦ ?_
          have hc2 : c ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left hcl 2
          have hle : c ^ 2 ≤ n ^ 2 + m ^ 2 + l ^ 2 := le_trans hc2 (by omega)
          have hqexp : n ^ 2 / 4 + m ^ 2 / 4 + (l ^ 2 - c ^ 2) / 4 =
              (n ^ 2 + m ^ 2 + l ^ 2 - c ^ 2) / 4 := by
            rw [div_four_add_three h4n (four_dvd_sq hm) (four_dvd_sq_sub_sq hcl hdc),
              show n ^ 2 + m ^ 2 + (l ^ 2 - c ^ 2) =
                n ^ 2 + m ^ 2 + l ^ 2 - c ^ 2 by zify [hc2, hle]; ring]
          calc
            Nat.choose n (n / 2) * q ^ (n ^ 2 / 4) *
              (Nat.choose m (m / 2) * q ^ (m ^ 2 / 4) * q ^ (n * m / 2) *
                (Nat.choose l ((l - c) / 2) * q ^ ((l ^ 2 - c ^ 2) / 4) *
                  (2 * q ^ (n * l / 2))))
              = Nat.choose n (n / 2) * Nat.choose m (m / 2) * Nat.choose l ((l - c) / 2) *
                  (q ^ (n ^ 2 / 4) * q ^ (m ^ 2 / 4) * q ^ ((l ^ 2 - c ^ 2) / 4)) *
                  (2 * (q ^ (n * m / 2) * q ^ (n * l / 2))) := by ring
            _ = Nat.choose n (n / 2) * Nat.choose m (m / 2) * Nat.choose l ((l - c) / 2) *
                  q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - c ^ 2) / 4) *
                  (2 * q ^ (n * (m + l) / 2)) := by
                  rw [← pow_add, ← pow_add, hqexp, ← pow_add, hml]
        · simp [yBranchCenter, hm]
    · by_cases hl : 2 ∣ l
      · simp only [yBranchCenter, yBranchEvenMain, hl]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine sum_filter_icc_eq fun b hbm hdb ↦ ?_
        have hb2 : b ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hbm 2
        have hle : b ^ 2 ≤ n ^ 2 + m ^ 2 + l ^ 2 := le_trans hb2 (by omega)
        have hqexp : n ^ 2 / 4 + (m ^ 2 - b ^ 2) / 4 + l ^ 2 / 4 =
            (n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2) / 4 := by
          rw [div_four_add_three h4n (four_dvd_sq_sub_sq hbm hdb) (four_dvd_sq hl),
            show n ^ 2 + (m ^ 2 - b ^ 2) + l ^ 2 =
              n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2 by zify [hb2, hle]; ring]
        calc
          Nat.choose n (n / 2) * q ^ (n ^ 2 / 4) *
            (Nat.choose m ((m - b) / 2) * q ^ ((m ^ 2 - b ^ 2) / 4) * (2 * q ^ (n * m / 2)) *
              (Nat.choose l (l / 2) * q ^ (l ^ 2 / 4) * q ^ (n * l / 2)))
            = Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) * Nat.choose l (l / 2) *
                (q ^ (n ^ 2 / 4) * q ^ ((m ^ 2 - b ^ 2) / 4) * q ^ (l ^ 2 / 4)) *
                (2 * (q ^ (n * m / 2) * q ^ (n * l / 2))) := by ring
          _ = Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) * Nat.choose l (l / 2) *
                q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2)) := by
                rw [← pow_add, ← pow_add, hqexp, ← pow_add, hml]
      · simp [yBranchCenter, hl]
  · by_cases hm : 2 ∣ m <;> by_cases hl : 2 ∣ l
    · simp only [yBranchCenter, hm, hl, and_self, ↓reduceIte]
      have hqexp : n ^ 2 / 4 + m ^ 2 / 4 + l ^ 2 / 4 = (n ^ 2 + m ^ 2 + l ^ 2) / 4 :=
        div_four_add_three h4n (four_dvd_sq hm) (four_dvd_sq hl)
      calc
        Nat.choose n (n / 2) * q ^ (n ^ 2 / 4) *
          (Nat.choose m (m / 2) * q ^ (m ^ 2 / 4) * q ^ (n * m / 2) *
            (Nat.choose l (l / 2) * q ^ (l ^ 2 / 4) * q ^ (n * l / 2)))
          = Nat.choose n (n / 2) * Nat.choose m (m / 2) * Nat.choose l (l / 2) *
              (q ^ (n ^ 2 / 4) * q ^ (m ^ 2 / 4) * q ^ (l ^ 2 / 4)) *
              (q ^ (n * m / 2) * q ^ (n * l / 2)) := by ring
        _ = Nat.choose n (n / 2) * Nat.choose m (m / 2) * Nat.choose l (l / 2) *
              q ^ ((n ^ 2 + m ^ 2 + l ^ 2) / 4) * q ^ (n * (m + l) / 2) := by
              rw [← pow_add, ← pow_add, hqexp, ← pow_add, hml]
    · simp [yBranchCenter, hm, hl]
    · simp [yBranchCenter, hm, hl]
    · simp [yBranchCenter, hm, hl]

private lemma yPoset_odd_stem_term_eq {n m l q a : ℕ} (han : a ≤ n) (hda : 2 ∣ n - a) :
    Nat.choose n ((n - a) / 2) *
      (q ^ (((n - a) / 2) * (n - (n - a) / 2)) *
        (yBranchSum n m q ((n - a) / 2) * yBranchSum n l q ((n - a) / 2)) +
      q ^ (((n + a) / 2) * (n - (n + a) / 2)) *
        (yBranchSum n m q ((n + a) / 2) * yBranchSum n l q ((n + a) / 2))) =
    (∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
      ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
        Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
          Nat.choose l ((l - c) / 2) *
          q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2 - c ^ 2) / 4) *
          yPosetF n m l a b c q) +
    (if 2 ∣ m then
      ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
        Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) *
          Nat.choose l ((l - c) / 2) *
          q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - c ^ 2) / 4) *
          (2 * q ^ (n * m / 2) *
            (q ^ ((n * l - a * c) / 2) + q ^ ((n * l + a * c) / 2)))
    else 0) +
    (if 2 ∣ l then
      ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
        Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
          Nat.choose l (l / 2) *
          q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2) / 4) *
          (2 * q ^ (l * n / 2) *
            (q ^ ((n * m - a * b) / 2) + q ^ ((n * m + a * b) / 2)))
    else 0) +
    (if 2 ∣ m ∧ 2 ∣ l then
      Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) * Nat.choose l (l / 2) *
        q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))
    else 0) := by
  have ha2 : a ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left han 2
  have h4a : 4 ∣ n ^ 2 - a ^ 2 := four_dvd_sq_sub_sq han hda
  have hsub1 : n - (n - a) / 2 = (n + a) / 2 := by omega
  have hsub2 : n - (n + a) / 2 = (n - a) / 2 := by omega
  have hq1 : ((n - a) / 2) * ((n + a) / 2) = (n ^ 2 - a ^ 2) / 4 :=
    mul_sub_eq_sq_sub_sq_div_four han hda
  have hq2 : ((n + a) / 2) * ((n - a) / 2) = (n ^ 2 - a ^ 2) / 4 := by
    rw [mul_comm]
    exact hq1
  rw [hsub1, hsub2, hq1, hq2, yBranchSum_sub_eq (m := m) han hda,
    yBranchSum_sub_eq (m := l) han hda, yBranchSum_add_eq (m := m) han hda,
    yBranchSum_add_eq (m := l) han hda]
  have hexp :
      Nat.choose n ((n - a) / 2) *
        (q ^ ((n ^ 2 - a ^ 2) / 4) *
          ((yBranchOddMain n m a q + yBranchCenter n m q) *
            (yBranchOddMain n l a q + yBranchCenter n l q)) +
        q ^ ((n ^ 2 - a ^ 2) / 4) *
          ((yBranchOddMain n m a q + yBranchCenter n m q) *
            (yBranchOddMain n l a q + yBranchCenter n l q))) =
      (Nat.choose n ((n - a) / 2) * q ^ ((n ^ 2 - a ^ 2) / 4)) *
        (2 * (yBranchOddMain n m a q * yBranchOddMain n l a q)) +
      (Nat.choose n ((n - a) / 2) * q ^ ((n ^ 2 - a ^ 2) / 4)) *
        (2 * (yBranchCenter n m q * yBranchOddMain n l a q)) +
      (Nat.choose n ((n - a) / 2) * q ^ ((n ^ 2 - a ^ 2) / 4)) *
        (2 * (yBranchOddMain n m a q * yBranchCenter n l q)) +
      (Nat.choose n ((n - a) / 2) * q ^ ((n ^ 2 - a ^ 2) / 4)) *
        (2 * (yBranchCenter n m q * yBranchCenter n l q)) := by
    ring
  rw [hexp, yPoset_main_sum_eq han hda, yPoset_center_left_odd_eq,
    yPoset_center_right_odd_eq, yPoset_center_both_odd_eq]
  congr 1
  · congr 1
    · congr 1
      · simp only [Finset.mul_sum]
        refine sum_filter_icc2_eq fun b hbm hdb c hcl hdc ↦ ?_
        have hb2 : b ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hbm 2
        have hc2 : c ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left hcl 2
        have hle1 : a ^ 2 ≤ n ^ 2 + m ^ 2 + l ^ 2 := by omega
        have hle2 : b ^ 2 ≤ n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 := by omega
        have hle3 : c ^ 2 ≤ n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2 := by omega
        have hqexp : (n ^ 2 - a ^ 2) / 4 + (m ^ 2 - b ^ 2) / 4 + (l ^ 2 - c ^ 2) / 4 =
            (n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2 - c ^ 2) / 4 := by
          rw [div_four_add_three h4a (four_dvd_sq_sub_sq hbm hdb)
            (four_dvd_sq_sub_sq hcl hdc),
            show (n ^ 2 - a ^ 2) + (m ^ 2 - b ^ 2) + (l ^ 2 - c ^ 2) =
              n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2 - c ^ 2 by
              zify [ha2, hb2, hc2, hle1, hle2, hle3]; ring]
        calc
          (Nat.choose n ((n - a) / 2) * q ^ ((n ^ 2 - a ^ 2) / 4)) *
            (Nat.choose m ((m - b) / 2) * Nat.choose l ((l - c) / 2) *
              q ^ ((m ^ 2 - b ^ 2) / 4 + (l ^ 2 - c ^ 2) / 4) * yPosetF n m l a b c q)
            = Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
                Nat.choose l ((l - c) / 2) *
                (q ^ ((n ^ 2 - a ^ 2) / 4) *
                  q ^ ((m ^ 2 - b ^ 2) / 4 + (l ^ 2 - c ^ 2) / 4)) *
                yPosetF n m l a b c q := by ring
          _ = Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
                Nat.choose l ((l - c) / 2) *
                q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2 - c ^ 2) / 4) *
                yPosetF n m l a b c q := by
                rw [← pow_add, ← add_assoc, hqexp]
      · by_cases hm : 2 ∣ m
        · simp only [hm, ↓reduceIte, Finset.mul_sum]
          refine sum_filter_icc_eq fun c hcl hdc ↦ ?_
          have hc2 : c ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left hcl 2
          have hle1 : a ^ 2 ≤ n ^ 2 + m ^ 2 + l ^ 2 := by omega
          have hle2 : c ^ 2 ≤ n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 := by omega
          have hqexp : (n ^ 2 - a ^ 2) / 4 + m ^ 2 / 4 + (l ^ 2 - c ^ 2) / 4 =
              (n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - c ^ 2) / 4 := by
            rw [div_four_add_three h4a (four_dvd_sq hm) (four_dvd_sq_sub_sq hcl hdc),
              show (n ^ 2 - a ^ 2) + m ^ 2 + (l ^ 2 - c ^ 2) =
                n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - c ^ 2 by
                zify [ha2, hc2, hle1, hle2]; ring]
          calc
            (Nat.choose n ((n - a) / 2) * q ^ ((n ^ 2 - a ^ 2) / 4)) *
              (Nat.choose m (m / 2) * Nat.choose l ((l - c) / 2) *
                q ^ (m ^ 2 / 4 + (l ^ 2 - c ^ 2) / 4) *
                (2 * q ^ (n * m / 2) *
                  (q ^ ((n * l - a * c) / 2) + q ^ ((n * l + a * c) / 2))))
              = Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) *
                  Nat.choose l ((l - c) / 2) *
                  (q ^ ((n ^ 2 - a ^ 2) / 4) * q ^ (m ^ 2 / 4 + (l ^ 2 - c ^ 2) / 4)) *
                  (2 * q ^ (n * m / 2) *
                    (q ^ ((n * l - a * c) / 2) + q ^ ((n * l + a * c) / 2))) := by ring
            _ = Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) *
                  Nat.choose l ((l - c) / 2) *
                  q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - c ^ 2) / 4) *
                  (2 * q ^ (n * m / 2) *
                    (q ^ ((n * l - a * c) / 2) + q ^ ((n * l + a * c) / 2))) := by
                    rw [← pow_add, ← add_assoc, hqexp]
        · simp [hm]
    · by_cases hl : 2 ∣ l
      · simp only [hl, ↓reduceIte, Finset.mul_sum]
        refine sum_filter_icc_eq fun b hbm hdb ↦ ?_
        have hb2 : b ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hbm 2
        have hle1 : a ^ 2 ≤ n ^ 2 + m ^ 2 + l ^ 2 := by omega
        have hle2 : b ^ 2 ≤ n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 := by omega
        have hqexp : (n ^ 2 - a ^ 2) / 4 + (m ^ 2 - b ^ 2) / 4 + l ^ 2 / 4 =
            (n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2) / 4 := by
          rw [div_four_add_three h4a (four_dvd_sq_sub_sq hbm hdb) (four_dvd_sq hl),
            show (n ^ 2 - a ^ 2) + (m ^ 2 - b ^ 2) + l ^ 2 =
              n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2 by zify [ha2, hb2, hle1, hle2]; ring]
        calc
          (Nat.choose n ((n - a) / 2) * q ^ ((n ^ 2 - a ^ 2) / 4)) *
            (Nat.choose m ((m - b) / 2) * Nat.choose l (l / 2) *
              q ^ ((m ^ 2 - b ^ 2) / 4 + l ^ 2 / 4) *
              (2 * q ^ (l * n / 2) *
                (q ^ ((n * m - a * b) / 2) + q ^ ((n * m + a * b) / 2))))
            = Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
                Nat.choose l (l / 2) *
                (q ^ ((n ^ 2 - a ^ 2) / 4) * q ^ ((m ^ 2 - b ^ 2) / 4 + l ^ 2 / 4)) *
                (2 * q ^ (l * n / 2) *
                  (q ^ ((n * m - a * b) / 2) + q ^ ((n * m + a * b) / 2))) := by ring
          _ = Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
                Nat.choose l (l / 2) *
                q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2) / 4) *
                (2 * q ^ (l * n / 2) *
                  (q ^ ((n * m - a * b) / 2) + q ^ ((n * m + a * b) / 2))) := by
                  rw [← pow_add, ← add_assoc, hqexp]
      · simp [hl]
  · by_cases hml : 2 ∣ m ∧ 2 ∣ l
    · simp only [hml]
      have hle1 : a ^ 2 ≤ n ^ 2 + m ^ 2 + l ^ 2 := by omega
      have hqexp : (n ^ 2 - a ^ 2) / 4 + m ^ 2 / 4 + l ^ 2 / 4 =
          (n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2) / 4 := by
        rw [div_four_add_three h4a (four_dvd_sq hml.1) (four_dvd_sq hml.2),
          show (n ^ 2 - a ^ 2) + m ^ 2 + l ^ 2 =
            n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 by zify [ha2, hle1]; ring]
      calc
        (Nat.choose n ((n - a) / 2) * q ^ ((n ^ 2 - a ^ 2) / 4)) *
          (Nat.choose m (m / 2) * Nat.choose l (l / 2) *
            q ^ (m ^ 2 / 4 + l ^ 2 / 4) * (2 * q ^ (n * (m + l) / 2)))
          = Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) * Nat.choose l (l / 2) *
              (q ^ ((n ^ 2 - a ^ 2) / 4) * q ^ (m ^ 2 / 4 + l ^ 2 / 4)) *
              (2 * q ^ (n * (m + l) / 2)) := by ring
        _ = Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) * Nat.choose l (l / 2) *
              q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2)) := by
              rw [← pow_add, ← add_assoc, hqexp]
    · simp [hml]

private lemma yPoset_odd_stem_sum_eq (n m l q : ℕ) :
    (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
      Nat.choose n ((n - a) / 2) *
        (q ^ (((n - a) / 2) * (n - (n - a) / 2)) *
          (yBranchSum n m q ((n - a) / 2) * yBranchSum n l q ((n - a) / 2)) +
        q ^ (((n + a) / 2) * (n - (n + a) / 2)) *
          (yBranchSum n m q ((n + a) / 2) * yBranchSum n l q ((n + a) / 2)))) =
    (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
      ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
        ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
          Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
            Nat.choose l ((l - c) / 2) *
            q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2 - c ^ 2) / 4) *
            yPosetF n m l a b c q) +
    (if 2 ∣ m then
      ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
        ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
          Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) *
            Nat.choose l ((l - c) / 2) *
            q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - c ^ 2) / 4) *
            (2 * q ^ (n * m / 2) *
              (q ^ ((n * l - a * c) / 2) + q ^ ((n * l + a * c) / 2)))
    else 0) +
    (if 2 ∣ l then
      ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
        ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
          Nat.choose n ((n - a) / 2) * Nat.choose m ((m - b) / 2) *
            Nat.choose l (l / 2) *
            q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2 - b ^ 2) / 4) *
            (2 * q ^ (l * n / 2) *
              (q ^ ((n * m - a * b) / 2) + q ^ ((n * m + a * b) / 2)))
    else 0) +
    (if 2 ∣ m ∧ 2 ∣ l then
      ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ 2 ∣ n - a),
        Nat.choose n ((n - a) / 2) * Nat.choose m (m / 2) * Nat.choose l (l / 2) *
          q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - a ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))
    else 0) := by
  rw [sum_filter_icc_eq (fun a han hda ↦ yPoset_odd_stem_term_eq han hda)]
  simp only [Finset.sum_add_distrib]
  congr 1
  · congr 1
    · congr 1
      · by_cases hm : 2 ∣ m <;> simp [hm]
    · by_cases hl : 2 ∣ l <;> simp [hl]
  · by_cases hml : 2 ∣ m ∧ 2 ∣ l <;> simp [hml]

private lemma yPoset_even_stem_sum_eq (n m l q : ℕ) :
    (if 2 ∣ n then
      Nat.choose n (n / 2) *
        (q ^ ((n / 2) * (n - n / 2)) *
          (yBranchSum n m q (n / 2) * yBranchSum n l q (n / 2)))
    else 0) =
    (if 2 ∣ n then
      ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
        ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
          Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) *
            Nat.choose l ((l - c) / 2) *
            q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2 - c ^ 2) / 4) *
            (4 * q ^ (n * (m + l) / 2))
    else 0) +
    (if 2 ∣ n ∧ 2 ∣ m then
      ∑ c ∈ (Finset.Icc 1 l).filter (fun c ↦ 2 ∣ l - c),
        Nat.choose n (n / 2) * Nat.choose m (m / 2) * Nat.choose l ((l - c) / 2) *
          q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - c ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))
    else 0) +
    (if 2 ∣ n ∧ 2 ∣ l then
      ∑ b ∈ (Finset.Icc 1 m).filter (fun b ↦ 2 ∣ m - b),
        Nat.choose n (n / 2) * Nat.choose m ((m - b) / 2) * Nat.choose l (l / 2) *
          q ^ ((n ^ 2 + m ^ 2 + l ^ 2 - b ^ 2) / 4) * (2 * q ^ (n * (m + l) / 2))
    else 0) +
    (if 2 ∣ n ∧ 2 ∣ m ∧ 2 ∣ l then
      Nat.choose n (n / 2) * Nat.choose m (m / 2) * Nat.choose l (l / 2) *
        q ^ ((n ^ 2 + m ^ 2 + l ^ 2) / 4) * q ^ (n * (m + l) / 2)
    else 0) := by
  by_cases hdn : 2 ∣ n
  · simp only [hdn, true_and, ↓reduceIte]
    rw [half_mul_sub_half hdn, yBranchSum_half_eq hdn, yBranchSum_half_eq hdn, ← mul_assoc,
      yPoset_even_stem_eq hdn]
  · simp [hdn]

/-! ### 4. Main Y Poset Involution Enumeration Theorem -/

/-- Closed-form count of involutions in `IncidenceAlgebra K (YPoset n m l)` over any finite field
`K` with `(2 : K) ≠ 0`. -/
theorem yPoset_involutions_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (n m l : ℕ) :
    Fintype.card {g : IncidenceAlgebra K (YPoset n m l) // g ^ 2 = 1} =
      yPosetInvolutionCount n m l (Fintype.card K) := by
  let q := Fintype.card K
  change Fintype.card {g : IncidenceAlgebra K (YPoset n m l) // g ^ 2 = 1} =
    yPosetInvolutionCount n m l q
  rw [IncidenceAlgebra.card_involution_eq_sum_bool K (YPoset n m l) h2]
  let e : (YPoset n m l → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) × (Fin l → Bool) :=
    { toFun := fun d ↦
        (fun i ↦ d (.stem i), fun j ↦ d (.leftBranch j), fun k ↦ d (.rightBranch k))
      invFun := fun p x ↦ match x with
        | .stem i => p.1 i
        | .leftBranch j => p.2.1 j
        | .rightBranch k => p.2.2 k
      left_inv := fun d ↦ by funext x; cases x <;> rfl
      right_inv := fun ⟨d₁, d₂, d₃⟩ ↦ rfl }
  have hopp : ∀ d : YPoset n m l → Bool,
      IncidenceAlgebra.oppositeSignPairs (YPoset n m l) d = posetOppPairs (YPoset n m l) d :=
    fun d ↦ by rw [IncidenceAlgebra.oppositeSignPairs_def, posetOppPairs_def]
  simp_rw [hopp]
  let c1 : (Fin n → Bool) → ℕ := fun d₁ ↦
    (Finset.univ.filter fun i : Fin n ↦ d₁ i = false).card
  let c2 : (Fin m → Bool) → ℕ := fun d₂ ↦
    (Finset.univ.filter fun j : Fin m ↦ d₂ j = false).card
  let c3 : (Fin l → Bool) → ℕ := fun d₃ ↦
    (Finset.univ.filter fun k : Fin l ↦ d₃ k = false).card
  rw [Fintype.sum_equiv e _
    (fun p ↦ q ^ (c1 p.1 * (n - c1 p.1)) *
      (q ^ (c2 p.2.1 * (m - c2 p.2.1) +
        (c1 p.1 * (m - c2 p.2.1) + (n - c1 p.1) * c2 p.2.1)) *
      q ^ (c3 p.2.2 * (l - c3 p.2.2) +
        (c1 p.1 * (l - c3 p.2.2) + (n - c1 p.1) * c3 p.2.2))))
    (fun d ↦ by
      rw [card_posetOppPairs_yPoset, ← pow_add, ← pow_add]
      congr 1
      dsimp [c1, c2, c3, e]
      ring)]
  have hprod : ∀ d₁ : Fin n → Bool,
      (∑ p : (Fin m → Bool) × (Fin l → Bool),
        q ^ (c1 d₁ * (n - c1 d₁)) *
          (q ^ (c2 p.1 * (m - c2 p.1) +
            (c1 d₁ * (m - c2 p.1) + (n - c1 d₁) * c2 p.1)) *
          q ^ (c3 p.2 * (l - c3 p.2) +
            (c1 d₁ * (l - c3 p.2) + (n - c1 d₁) * c3 p.2)))) =
      q ^ (c1 d₁ * (n - c1 d₁)) * (yBranchSum n m q (c1 d₁) * yBranchSum n l q (c1 d₁)) := by
    intro d₁
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type]
  simp_rw [hprod]
  rw [sum_fin_bool_eq_parity n
    (fun j ↦ q ^ (j * (n - j)) * (yBranchSum n m q j * yBranchSum n l q j))]
  simp only [smul_eq_mul]
  rw [yPoset_odd_stem_sum_eq n m l q, yPoset_even_stem_sum_eq n m l q,
    yPosetInvolutionCount_def, yPosetH_def]
  ring

/-! ### 5. Section 6 General Finite-Poset Involution Enumeration -/

/-- Fiber partition of involutions in `IncidenceAlgebra K α` over Boolean diagonal sign
assignments `d : α → Bool` when `(2 : K) ≠ 0`. -/
theorem general_poset_involutions_eq_sum_fiber {K α : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype α] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] (h2 : (2 : K) ≠ 0) :
    Fintype.card {g : IncidenceAlgebra K α // g ^ 2 = 1} =
      ∑ d : α → Bool,
        Fintype.card {g : IncidenceAlgebra K α //
          g ^ 2 = 1 ∧ ∀ x, g x x = IncidenceAlgebra.signDiag K d x} := by
  have h1neq : (-1 : K) ≠ 1 := by
    intro h
    have h0 : (-1 : K) + 1 = 0 := neg_add_cancel 1
    rw [h, one_add_one_eq_two] at h0
    exact h2 h0
  let e : {g : IncidenceAlgebra K α // g ^ 2 = 1} ≃
      Σ d : α → Bool,
        {g : IncidenceAlgebra K α // g ^ 2 = 1 ∧ ∀ x, g x x = IncidenceAlgebra.signDiag K d x} :=
    { toFun := fun g ↦
        ⟨fun x ↦ decide (g.1 x x = 1),
          ⟨g.1, g.2, fun x ↦ by
            rcases ((IncidenceAlgebra.sq_eq_one_iff h2 g.1).mp g.2).1 x with hx | hx
            · simp [IncidenceAlgebra.signDiag_apply, hx]
            · simp [IncidenceAlgebra.signDiag_apply, hx, h1neq]⟩⟩
      invFun := fun ⟨_, g⟩ ↦ ⟨g.1, g.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨d, g⟩ ↦ by
        have hd : (fun x ↦ decide (g.1 x x = 1)) = d := by
          funext x
          rw [g.2.2 x]
          cases h : d x <;> simp [IncidenceAlgebra.signDiag_apply, h, h1neq]
        refine Sigma.ext hd ?_
        refine (Subtype.heq_iff_coe_eq (fun f ↦ ?_)).mpr rfl
        change (f ^ 2 = 1 ∧
          ∀ x, f x x = IncidenceAlgebra.signDiag K (fun y ↦ decide (g.1 y y = 1)) x) ↔
          (f ^ 2 = 1 ∧ ∀ x, f x x = IncidenceAlgebra.signDiag K d x)
        rw [hd] }
  rw [Fintype.card_congr e, Fintype.card_sigma]

/-- Section 6 general finite-poset involution enumeration: for any finite poset `α` and finite
field `K` with `(2 : K) ≠ 0`, the number of involutions in `IncidenceAlgebra K α` equals
`∑ d : α → Bool, (Fintype.card K) ^ (posetOppPairs α d).card`. -/
theorem general_poset_involutions_card {K α : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype α] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (h2 : (2 : K) ≠ 0) :
    Fintype.card {g : IncidenceAlgebra K α // g ^ 2 = 1} =
      ∑ d : α → Bool, (Fintype.card K) ^ (posetOppPairs α d).card := by
  rw [general_poset_involutions_eq_sum_fiber h2]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [IncidenceAlgebra.card_involution_fiber K α h2 d,
    IncidenceAlgebra.oppositeSignPairs_def, posetOppPairs_def]

/-! ### 6. Discrepancy Witness for Y Poset Summation Bound -/

/-- Exact involution count `5020544` for `YPoset 3 2 2` over `𝔽_3` (`q = 3`), contrasting with
`4968056` when the `α₆` summation range `1 ≤ a ≤ n` (`Finset.Icc 1 3`) is replaced by
`1 ≤ a ≤ l` (`Finset.Icc 1 2`). -/
theorem erratum_t3_counterexample_zmod3 :
    Fintype.card {g : IncidenceAlgebra (ZMod 3) (YPoset 3 2 2) // g ^ 2 = 1} = 5020544 ∧
      ((∑ a ∈ (Finset.Icc 1 3).filter (fun a ↦ 2 ∣ 3 - a),
        ∑ b ∈ (Finset.Icc 1 2).filter (fun b ↦ 2 ∣ 2 - b),
          ∑ c ∈ (Finset.Icc 1 2).filter (fun c ↦ 2 ∣ 2 - c),
            Nat.choose 3 ((3 - a) / 2) * Nat.choose 2 ((2 - b) / 2) *
              Nat.choose 2 ((2 - c) / 2) *
              3 ^ ((3 ^ 2 + 2 ^ 2 + 2 ^ 2 - a ^ 2 - b ^ 2 - c ^ 2) / 4) *
              yPosetF 3 2 2 a b c 3) +
        (if 2 ∣ 3 then
          ∑ b ∈ (Finset.Icc 1 2).filter (fun b ↦ 2 ∣ 2 - b),
            ∑ c ∈ (Finset.Icc 1 2).filter (fun c ↦ 2 ∣ 2 - c),
              Nat.choose 3 (3 / 2) * Nat.choose 2 ((2 - b) / 2) *
                Nat.choose 2 ((2 - c) / 2) *
                3 ^ ((3 ^ 2 + 2 ^ 2 + 2 ^ 2 - b ^ 2 - c ^ 2) / 4) *
                (4 * 3 ^ (3 * (2 + 2) / 2))
        else 0) +
        (if 2 ∣ 2 then
          ∑ a ∈ (Finset.Icc 1 3).filter (fun a ↦ 2 ∣ 3 - a),
            ∑ c ∈ (Finset.Icc 1 2).filter (fun c ↦ 2 ∣ 2 - c),
              Nat.choose 3 ((3 - a) / 2) * Nat.choose 2 (2 / 2) *
                Nat.choose 2 ((2 - c) / 2) *
                3 ^ ((3 ^ 2 + 2 ^ 2 + 2 ^ 2 - a ^ 2 - c ^ 2) / 4) *
                (2 * 3 ^ (3 * 2 / 2) *
                  (3 ^ ((3 * 2 - a * c) / 2) + 3 ^ ((3 * 2 + a * c) / 2)))
        else 0) +
        (if 2 ∣ 2 then
          ∑ a ∈ (Finset.Icc 1 3).filter (fun a ↦ 2 ∣ 3 - a),
            ∑ b ∈ (Finset.Icc 1 2).filter (fun b ↦ 2 ∣ 2 - b),
              Nat.choose 3 ((3 - a) / 2) * Nat.choose 2 ((2 - b) / 2) *
                Nat.choose 2 (2 / 2) *
                3 ^ ((3 ^ 2 + 2 ^ 2 + 2 ^ 2 - a ^ 2 - b ^ 2) / 4) *
                (2 * 3 ^ (2 * 3 / 2) *
                  (3 ^ ((3 * 2 - a * b) / 2) + 3 ^ ((3 * 2 + a * b) / 2)))
        else 0) +
        (if 2 ∣ 3 ∧ 2 ∣ 2 then
          ∑ c ∈ (Finset.Icc 1 2).filter (fun c ↦ 2 ∣ 2 - c),
            Nat.choose 3 (3 / 2) * Nat.choose 2 (2 / 2) *
              Nat.choose 2 ((2 - c) / 2) *
              3 ^ ((3 ^ 2 + 2 ^ 2 + 2 ^ 2 - c ^ 2) / 4) * (2 * 3 ^ (3 * (2 + 2) / 2))
        else 0) +
        (if 2 ∣ 3 ∧ 2 ∣ 2 then
          ∑ b ∈ (Finset.Icc 1 2).filter (fun b ↦ 2 ∣ 2 - b),
            Nat.choose 3 (3 / 2) * Nat.choose 2 ((2 - b) / 2) *
              Nat.choose 2 (2 / 2) *
              3 ^ ((3 ^ 2 + 2 ^ 2 + 2 ^ 2 - b ^ 2) / 4) * (2 * 3 ^ (3 * (2 + 2) / 2))
        else 0) +
        (if 2 ∣ 2 ∧ 2 ∣ 2 then
          ∑ a ∈ (Finset.Icc 1 2).filter (fun a ↦ 2 ∣ 3 - a),
            Nat.choose 3 ((3 - a) / 2) * Nat.choose 2 (2 / 2) * Nat.choose 2 (2 / 2) *
              3 ^ ((3 ^ 2 + 2 ^ 2 + 2 ^ 2 - a ^ 2) / 4) * (2 * 3 ^ (3 * (2 + 2) / 2))
        else 0) +
        (if 2 ∣ 3 ∧ 2 ∣ 2 ∧ 2 ∣ 2 then
          Nat.choose 3 (3 / 2) * Nat.choose 2 (2 / 2) * Nat.choose 2 (2 / 2) *
            3 ^ ((3 ^ 2 + 2 ^ 2 + 2 ^ 2) / 4) * 3 ^ (3 * (2 + 2) / 2)
        else 0)) = 4968056 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, by decide⟩
  rw [yPoset_involutions_card h2 3 2 2, ZMod.card 3]
  decide

end Papers.arxiv_1907_06805
