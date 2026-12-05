module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingkai Ouyang, David R. White, Earl T.
   Campbell, "Compilation by stochastic Hamiltonian sparsification", arXiv:1910.06255,
   https://arxiv.org/abs/1910.06255, DOI: https://doi.org/10.22331/q-2020-02-27-235. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Distinct-index vector summations (Appendix A.1)

Formalizes Section A.1 (`\label{subsec:sums}`, `main.tex:460-559`) of Ouyang, White, and
Campbell, *Compilation by stochastic Hamiltonian sparsification* (`arXiv:1910.06255`).

## Main definitions

* `Papers.arxiv_1910_06255.distinctSum1`: single-index sum `S(a) = ∑ j, a j`.
* `Papers.arxiv_1910_06255.distinctSum2`: pair sum `S(a, b) = ∑_{j ≠ k} a j * b k`.
* `Papers.arxiv_1910_06255.distinctSum3`: triple sum
  `S(a, b, c) = ∑_{j, k, l distinct} a j * b k * c l`.
* `Papers.arxiv_1910_06255.vecL1Norm`: the `ℓ¹` norm `‖a‖₁ = ∑ j, |a j|`.

## Main results

* `Papers.arxiv_1910_06255.distinctSum1_le_vecL1Norm`,
  `Papers.arxiv_1910_06255.distinctSum2_le_vecL1Norm`,
  `Papers.arxiv_1910_06255.distinctSum3_le_vecL1Norm`: overcounting inequalities
  (`\label{eq:distinct-sums}`, `main.tex:467-484`).
* `Papers.arxiv_1910_06255.distinctSum2_eq_sub`,
  `Papers.arxiv_1910_06255.distinctSum3_abb_eq`,
  `Papers.arxiv_1910_06255.distinctSum3_aaa_eq`:
  vectorized identities of Lemma 4 (`\label{lem:combi-thirdmoment}`, `main.tex:489-518`).
-/

public section

namespace Papers.arxiv_1910_06255

section SingleIndex

variable {α : Type*} [Fintype α]

/-- The 1-index sum `S(a) = ∑ j, a j` (`main.tex:467`). -/
def distinctSum1 {R : Type*} [AddCommMonoid R] (a : α → R) : R :=
  ∑ j : α, a j

/-- The `ℓ¹` norm `‖a‖₁ = ∑ j, |a j|` of a finite real vector. -/
def vecL1Norm (a : α → ℝ) : ℝ :=
  ∑ j : α, |a j|

/-- Power sum `A_m(a) = ∑ u, (a u) ^ m` (`main.tex:514-515`). -/
def powerSum {R : Type*} [CommSemiring R] (a : α → R) (m : ℕ) : R :=
  ∑ u : α, a u ^ m

/-- Mixed power sum `C_m(a, b) = ∑ u, a u * (b u) ^ m` (`main.tex:516`). -/
def mixedPowerSum {R : Type*} [CommSemiring R] (a b : α → R) (m : ℕ) : R :=
  ∑ u : α, a u * b u ^ m

/-- Explicit finite-sum formula for `distinctSum1`. -/
theorem distinctSum1_eq_sum {R : Type*} [AddCommMonoid R] (a : α → R) :
    distinctSum1 a = ∑ j : α, a j := by
  rfl

/-- Explicit finite-sum formula for `vecL1Norm`. -/
theorem vecL1Norm_eq_sum (a : α → ℝ) :
    vecL1Norm a = ∑ j : α, |a j| := by
  rfl

/-- Explicit finite-sum formula for `powerSum`. -/
theorem powerSum_eq_sum {R : Type*} [CommSemiring R] (a : α → R) (m : ℕ) :
    powerSum a m = ∑ u : α, a u ^ m := by
  rfl

/-- Explicit finite-sum formula for `mixedPowerSum`. -/
theorem mixedPowerSum_eq_sum {R : Type*} [CommSemiring R] (a b : α → R) (m : ℕ) :
    mixedPowerSum a b m = ∑ u : α, a u * b u ^ m := by
  rfl

/-- `vecL1Norm` is always nonnegative. -/
theorem vecL1Norm_nonneg (a : α → ℝ) : 0 ≤ vecL1Norm a :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- For a nonnegative vector, `distinctSum1` equals `vecL1Norm`. -/
theorem distinctSum1_eq_vecL1Norm {a : α → ℝ} (ha : ∀ j, 0 ≤ a j) :
    distinctSum1 a = vecL1Norm a := by
  unfold distinctSum1 vecL1Norm
  exact Finset.sum_congr rfl fun j _ ↦ (abs_of_nonneg (ha j)).symm

/-- `distinctSum1` is nonnegative on nonnegative vectors. -/
theorem distinctSum1_nonneg {a : α → ℝ} (ha : ∀ j, 0 ≤ a j) : 0 ≤ distinctSum1 a :=
  Finset.sum_nonneg fun j _ ↦ ha j

/-- Overcounting bound `S(a) ≤ ‖a‖₁` (`main.tex:467-468`). -/
theorem distinctSum1_le_vecL1Norm (a : α → ℝ) : distinctSum1 a ≤ vecL1Norm a :=
  Finset.sum_le_sum fun j _ ↦ le_abs_self (a j)

end SingleIndex

section MultiIndex

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The 2-index distinct sum `S(a, b) = ∑_{j ≠ k} a j * b k` (`main.tex:470-473`). -/
def distinctSum2 {R : Type*} [CommSemiring R] (a b : α → R) : R :=
  ∑ j : α, ∑ k ∈ Finset.univ.erase j, a j * b k

/-- Explicit finite-sum formula for `distinctSum2`. -/
theorem distinctSum2_eq_sum {R : Type*} [CommSemiring R] (a b : α → R) :
    distinctSum2 a b = ∑ j : α, ∑ k ∈ Finset.univ.erase j, a j * b k := by
  rfl

/-- The 3-index distinct sum `S(a, b, c) = ∑_{j, k, l distinct} a j * b k * c l`
(`main.tex:475-479`). -/
def distinctSum3 {R : Type*} [CommSemiring R] (a b c : α → R) : R :=
  ∑ j : α, ∑ k ∈ Finset.univ.erase j,
    ∑ l ∈ (Finset.univ.erase j).erase k, a j * b k * c l

/-- `distinctSum2` is nonnegative on nonnegative vectors. -/
theorem distinctSum2_nonneg {a b : α → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    0 ≤ distinctSum2 a b :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha j) (hb k)

/-- `distinctSum3` is nonnegative on nonnegative vectors. -/
theorem distinctSum3_nonneg {a b c : α → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hc : ∀ j, 0 ≤ c j) : 0 ≤ distinctSum3 a b c :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (ha j) (hb k)) (hc l)

/-- Overcounting bound `S(a, b) ≤ ‖a‖₁ ‖b‖₁` (`main.tex:470-473`). -/
theorem distinctSum2_le_vecL1Norm (a b : α → ℝ) :
    distinctSum2 a b ≤ vecL1Norm a * vecL1Norm b := by
  unfold distinctSum2 vecL1Norm
  calc
    ∑ j : α, ∑ k ∈ Finset.univ.erase j, a j * b k
        ≤ ∑ j : α, ∑ k ∈ Finset.univ.erase j, |a j| * |b k| :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
            rw [← abs_mul]; exact le_abs_self _
    _ ≤ ∑ j : α, ∑ k : α, |a j| * |b k| :=
          Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_univ_sum_of_nonneg fun k ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    _ = (∑ j : α, |a j|) * ∑ k : α, |b k| := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Overcounting bound `S(a, b, c) ≤ ‖a‖₁ ‖b‖₁ ‖c‖₁` (`main.tex:475-479`). -/
theorem distinctSum3_le_vecL1Norm (a b c : α → ℝ) :
    distinctSum3 a b c ≤ vecL1Norm a * vecL1Norm b * vecL1Norm c := by
  unfold distinctSum3 vecL1Norm
  calc
    ∑ j : α, ∑ k ∈ Finset.univ.erase j,
        ∑ l ∈ (Finset.univ.erase j).erase k, a j * b k * c l
        ≤ ∑ j : α, ∑ k ∈ Finset.univ.erase j,
            ∑ l ∈ (Finset.univ.erase j).erase k, |a j| * |b k| * |c l| :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
            Finset.sum_le_sum fun l _ ↦ by
              rw [← abs_mul, ← abs_mul]; exact le_abs_self _
    _ ≤ ∑ j : α, ∑ k ∈ Finset.univ.erase j, ∑ l : α, |a j| * |b k| * |c l| :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
            Finset.sum_le_univ_sum_of_nonneg fun l ↦
              mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    _ ≤ ∑ j : α, ∑ k : α, ∑ l : α, |a j| * |b k| * |c l| :=
          Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_univ_sum_of_nonneg fun k ↦
              Finset.sum_nonneg fun l _ ↦
                mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    _ = (∑ j : α, |a j|) * (∑ k : α, |b k|) * ∑ l : α, |c l| := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          congr 1
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Rewriting `distinctSum2` as a filtered double sum over `j ≠ k`. -/
theorem distinctSum2_eq_sum_ite {R : Type*} [CommSemiring R] (a b : α → R) :
    distinctSum2 a b = ∑ j : α, ∑ k : α, if j ≠ k then a j * b k else 0 := by
  unfold distinctSum2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp [ne_comm]

/-- `distinctSum2` is symmetric in its two vector arguments. -/
theorem distinctSum2_comm {R : Type*} [CommSemiring R] (a b : α → R) :
    distinctSum2 a b = distinctSum2 b a := by
  rw [distinctSum2_eq_sum_ite, distinctSum2_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk, Ne.symm hjk, mul_comm]

end MultiIndex

section Lemma4

variable {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [CommRing R]

/-- **Lemma 4, eq. (A.2) (`\label{relabel-trick1}`, `main.tex:495-497`)**:
`S(a, b) = A₁ B₁ - C₁`. -/
theorem distinctSum2_eq_sub (a b : α → R) :
    distinctSum2 a b = powerSum a 1 * powerSum b 1 - mixedPowerSum a b 1 := by
  unfold distinctSum2 powerSum mixedPowerSum
  simp only [pow_one]
  have hstep : ∀ j : α,
      ∑ k ∈ Finset.univ.erase j, a j * b k = (∑ k : α, a j * b k) - a j * b j := fun j ↦
    Finset.sum_erase_eq_sub (Finset.mem_univ j)
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

/-- **Lemma 4, eq. (A.3) (`\label{relabel-trick2a}`, `main.tex:499-502`)**:
`S(a, b, b) = A₁ (B₁² - B₂) - 2 C₁ B₁ + 2 C₂`. -/
theorem distinctSum3_abb_eq (a b : α → R) :
    distinctSum3 a b b =
      powerSum a 1 * (powerSum b 1 ^ 2 - powerSum b 2) -
        2 * mixedPowerSum a b 1 * powerSum b 1 + 2 * mixedPowerSum a b 2 := by
  unfold distinctSum3
  have hinner : ∀ j : α, ∀ k ∈ Finset.univ.erase j,
      ∑ l ∈ (Finset.univ.erase j).erase k, a j * b k * b l =
        a j * b k * (powerSum b 1 - b j - b k) := fun j k hk ↦ by
    rw [Finset.sum_erase_eq_sub hk, Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    unfold powerSum
    simp only [pow_one, ← Finset.mul_sum]
    ring
  have hmid : ∀ j : α,
      ∑ k ∈ Finset.univ.erase j,
          ∑ l ∈ (Finset.univ.erase j).erase k, a j * b k * b l =
        a j * (powerSum b 1 * (powerSum b 1 - b j) - b j * (powerSum b 1 - b j) -
          (powerSum b 2 - b j ^ 2)) := fun j ↦ by
    rw [Finset.sum_congr rfl (hinner j)]
    have hsum1 : ∑ k ∈ Finset.univ.erase j, b k = powerSum b 1 - b j := by
      unfold powerSum; simp only [pow_one]
      exact Finset.sum_erase_eq_sub (Finset.mem_univ j)
    have hsum2 : ∑ k ∈ Finset.univ.erase j, b k ^ 2 = powerSum b 2 - b j ^ 2 := by
      unfold powerSum
      exact Finset.sum_erase_eq_sub (Finset.mem_univ j)
    calc
      ∑ k ∈ Finset.univ.erase j, a j * b k * (powerSum b 1 - b j - b k)
          = ∑ k ∈ Finset.univ.erase j,
              (a j * (powerSum b 1 - b j) * b k - a j * b k ^ 2) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
      _ = a j * (powerSum b 1 - b j) * (∑ k ∈ Finset.univ.erase j, b k) -
            a j * (∑ k ∈ Finset.univ.erase j, b k ^ 2) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = a j * (powerSum b 1 * (powerSum b 1 - b j) - b j * (powerSum b 1 - b j) -
            (powerSum b 2 - b j ^ 2)) := by
            rw [hsum1, hsum2]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hmid j]
  calc
    ∑ j : α, a j * (powerSum b 1 * (powerSum b 1 - b j) - b j * (powerSum b 1 - b j) -
        (powerSum b 2 - b j ^ 2))
        = ∑ j : α, (a j * (powerSum b 1 ^ 2 - powerSum b 2) -
            2 * (a j * b j) * powerSum b 1 + 2 * (a j * b j ^ 2)) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : α, a j) * (powerSum b 1 ^ 2 - powerSum b 2) -
          2 * (∑ j : α, a j * b j) * powerSum b 1 + 2 * (∑ j : α, a j * b j ^ 2) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum]
    _ = powerSum a 1 * (powerSum b 1 ^ 2 - powerSum b 2) -
          2 * mixedPowerSum a b 1 * powerSum b 1 + 2 * mixedPowerSum a b 2 := by
          unfold powerSum mixedPowerSum
          simp only [pow_one]

/-- **Lemma 4, eq. (A.4) (`\label{relabel-trick2b}`, `main.tex:504-506`)**:
`S(a, a, a) = A₁³ - 3 A₂ A₁ + 2 A₃`. -/
theorem distinctSum3_aaa_eq (a : α → R) :
    distinctSum3 a a a =
      powerSum a 1 ^ 3 - 3 * powerSum a 2 * powerSum a 1 + 2 * powerSum a 3 := by
  rw [distinctSum3_abb_eq]
  have hC1 : mixedPowerSum a a 1 = powerSum a 2 := by
    unfold mixedPowerSum powerSum
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hC2 : mixedPowerSum a a 2 = powerSum a 3 := by
    unfold mixedPowerSum powerSum
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hC1, hC2]
  ring

end Lemma4

section OrderedSums

variable {L : ℕ} {R : Type*} [CommRing R]

/-- Twice the ordered pair sum `∑_{j < k} a j * a k` equals `S(a, a)`. -/
theorem two_mul_sum_lt_eq_distinctSum2 (a : Fin L → R) :
    2 * ∑ j : Fin L, ∑ k : Fin L, (if j < k then a j * a k else 0) = distinctSum2 a a := by
  rw [distinctSum2_eq_sum_ite]
  have hsplit : ∀ j k : Fin L,
      (if j ≠ k then a j * a k else (0 : R)) =
        (if j < k then a j * a k else 0) + (if k < j then a j * a k else 0) := fun j k ↦ by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · simp [ne_of_lt hlt, hlt, not_lt.mpr (le_of_lt hlt)]
    · simp
    · simp [ne_of_gt hgt, hgt, not_lt.mpr (le_of_lt hgt)]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ j : Fin L, ∑ k : Fin L, if k < j then a j * a k else (0 : R)) =
      ∑ j : Fin L, ∑ k : Fin L, if j < k then a j * a k else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      split_ifs <;> ring
  rw [hswap, two_mul]

/-- Six times the strictly increasing triple sum `∑_{j < k < l} a j * a k * a l` equals
`S(a, a, a)`. -/
theorem six_mul_sum_lt_lt_eq_distinctSum3 (a : Fin L → R) :
    6 * ∑ j : Fin L, ∑ k : Fin L, ∑ l : Fin L,
        (if j < k ∧ k < l then a j * a k * a l else 0) = distinctSum3 a a a := by
  have hdist : distinctSum3 a a a =
      ∑ j : Fin L, ∑ k : Fin L, ∑ l : Fin L,
        if j ≠ k ∧ j ≠ l ∧ k ≠ l then a j * a k * a l else 0 := by
    unfold distinctSum3
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ∀ k : Fin L,
        (∑ l ∈ (Finset.univ.erase j).erase k, a j * a k * a l) =
        ∑ l : Fin L, if j ≠ l ∧ k ≠ l then a j * a k * a l else 0 := fun k ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext l
      simp [ne_comm, and_comm]
    have h2 : Finset.univ.erase j = Finset.univ.filter (fun k : Fin L ↦ j ≠ k) := by
      ext k; simp [ne_comm]
    calc
      ∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k, a j * a k * a l
          = ∑ k ∈ Finset.univ.erase j,
              ∑ l : Fin L, if j ≠ l ∧ k ≠ l then a j * a k * a l else 0 :=
            Finset.sum_congr rfl fun k _ ↦ h1 k
      _ = ∑ k : Fin L, if j ≠ k then
              ∑ l : Fin L, if j ≠ l ∧ k ≠ l then a j * a k * a l else 0 else 0 := by
            rw [h2, Finset.sum_filter]
      _ = ∑ k : Fin L, ∑ l : Fin L,
              if j ≠ k ∧ j ≠ l ∧ k ≠ l then a j * a k * a l else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hjk : j ≠ k
            · simp [hjk]
            · simp [hjk]
  rw [hdist]
  have hpart : ∀ j k l : Fin L,
      (if j ≠ k ∧ j ≠ l ∧ k ≠ l then a j * a k * a l else (0 : R)) =
        (if j < k ∧ k < l then a j * a k * a l else 0) +
        (if j < l ∧ l < k then a j * a k * a l else 0) +
        (if k < j ∧ j < l then a j * a k * a l else 0) +
        (if k < l ∧ l < j then a j * a k * a l else 0) +
        (if l < j ∧ j < k then a j * a k * a l else 0) +
        (if l < k ∧ k < j then a j * a k * a l else 0) := fun j k l ↦ by
    simp only [Fin.lt_def, ne_eq, Fin.ext_iff]
    rcases lt_trichotomy j.val k.val with h1 | h1 | h1 <;>
    rcases lt_trichotomy j.val l.val with h2 | h2 | h2 <;>
    rcases lt_trichotomy k.val l.val with h3 | h3 | h3 <;>
    (try omega) <;>
    (repeat first | rw [ite_eq_right (by omega)] | rw [ite_eq_left (by omega)]) <;>
    ring
  simp_rw [hpart, Finset.sum_add_distrib]
  set S : R := ∑ j : Fin L, ∑ k : Fin L, ∑ l : Fin L,
    if j < k ∧ k < l then a j * a k * a l else 0
  have h_jlk : (∑ j : Fin L, ∑ k : Fin L, ∑ l : Fin L,
      if j < l ∧ l < k then a j * a k * a l else (0 : R)) = S := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> ring
  have h_kjl : (∑ j : Fin L, ∑ k : Fin L, ∑ l : Fin L,
      if k < j ∧ j < l then a j * a k * a l else (0 : R)) = S := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> ring
  have h_klj : (∑ j : Fin L, ∑ k : Fin L, ∑ l : Fin L,
      if k < l ∧ l < j then a j * a k * a l else (0 : R)) = S := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> ring
  have h_ljk : (∑ j : Fin L, ∑ k : Fin L, ∑ l : Fin L,
      if l < j ∧ j < k then a j * a k * a l else (0 : R)) = S := by
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> ring
  have h_lkj : (∑ j : Fin L, ∑ k : Fin L, ∑ l : Fin L,
      if l < k ∧ k < j then a j * a k * a l else (0 : R)) = S := by
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> ring
  rw [h_jlk, h_kjl, h_klj, h_ljk, h_lkj]
  ring

end OrderedSums

end Papers.arxiv_1910_06255
