module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven S Poon, "Partition function of the cyclic group", arXiv:1906.00366,
https://arxiv.org/abs/1906.00366. Original paper copyright (c) 2019 The author. Released under
the CC BY license (International 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partition Functions of the Cyclic Group and Integer Partitions

This module formalizes the foundational partition-counting functions and basic convolution
identities for distinct-part partitions in $\mathbb{Z}/m\mathbb{Z}$ and $\{1, \dots, m\}$,
together with integer-indexed binomial coefficients and modular skip-count shorthands.

## Main declarations

- **Integer-indexed binomial coefficients**: `Papers.arxiv_1906_00366.intChoose`,
  `Papers.arxiv_1906_00366.intChoose_def`, `Papers.arxiv_1906_00366.intChoose_ofNat`,
  `Papers.arxiv_1906_00366.intChoose_neg`, `Papers.arxiv_1906_00366.intChoose_eq_zero_of_lt`,
  `Papers.arxiv_1906_00366.intChoose_zero_right`, `Papers.arxiv_1906_00366.intChoose_self`,
  `Papers.arxiv_1906_00366.intChoose_succ_eq_add`.
- **Distinct-part integer partition counts**: `Papers.arxiv_1906_00366.intPartixCount`,
  `Papers.arxiv_1906_00366.intPartixCount_def`, `Papers.arxiv_1906_00366.intPartixCount_of_neg`,
  `Papers.arxiv_1906_00366.intPartixCount_zero_zero_zero`,
  `Papers.arxiv_1906_00366.intPartixCount_rec`,
  `Papers.arxiv_1906_00366.intPartixCount_nat_eq_card_powersetCard`,
  `Papers.arxiv_1906_00366.intPartixCount_eq_zero_of_lt_t`,
  `Papers.arxiv_1906_00366.intPartixCount_eq_zero_of_n_gt`.
- **Cyclic group distinct-part partition counts**: `Papers.arxiv_1906_00366.cycPartixCount`,
  `Papers.arxiv_1906_00366.cycPartixCount_def`,
  `Papers.arxiv_1906_00366.cycPartixCount_zero_left`,
  `Papers.arxiv_1906_00366.cycPartixCount_of_neg`, `Papers.arxiv_1906_00366.cycPartixCount_nat`,
  `Papers.arxiv_1906_00366.cycPartixCount_eq_zero_of_lt`,
  `Papers.arxiv_1906_00366.cycPartixCount_zero`, `Papers.arxiv_1906_00366.sum_univ_zmod`,
  `Papers.arxiv_1906_00366.cycPartixCount_self`,
  `Papers.arxiv_1906_00366.sum_cycPartixCount_eq_intChoose`,
  `Papers.arxiv_1906_00366.sum_range_cycPartixCount_eq_intChoose`.
- **Zero-avoiding cyclic partition counts and convolution**:
  `Papers.arxiv_1906_00366.modPartixStarCount`,
  `Papers.arxiv_1906_00366.modPartixStarCount_def`,
  `Papers.arxiv_1906_00366.modPartixStarCount_zero_left`,
  `Papers.arxiv_1906_00366.modPartixStarCount_of_neg`,
  `Papers.arxiv_1906_00366.modPartixStarCount_eq_zero_of_le`,
  `Papers.arxiv_1906_00366.modPartixStarCount_eq_sum_Icc`,
  `Papers.arxiv_1906_00366.modPartixStarCount_eq_card_erase_zero`,
  `Papers.arxiv_1906_00366.modPartixStarCount_zero`,
  `Papers.arxiv_1906_00366.cycPartixCount_eq_add_modPartixStarCount`.
- **Modular skip-count shorthands**: `Papers.arxiv_1906_00366.skipPartixCount`,
  `Papers.arxiv_1906_00366.skipPartixStarCount`, `Papers.arxiv_1906_00366.skipPartixCount_def`,
  `Papers.arxiv_1906_00366.skipPartixStarCount_def`,
  `Papers.arxiv_1906_00366.skipPartixCount_of_modEq`,
  `Papers.arxiv_1906_00366.skipPartixStarCount_of_modEq`,
  `Papers.arxiv_1906_00366.skipPartixCount_eq_sum_Icc`,
  `Papers.arxiv_1906_00366.skipPartixStarCount_eq_sum_Icc`,
  `Papers.arxiv_1906_00366.skipPartixCount_eq_cycPartixCount_of_lt`,
  `Papers.arxiv_1906_00366.skipPartixStarCount_eq_modPartixStarCount_of_lt`,
  `Papers.arxiv_1906_00366.skipPartixCount_eq_add_skipPartixStarCount`.

## Source correspondence

Corresponds to `stevenspoon2019partition.tex`
(`arXiv:1906.00366`):

- Section 1.1 (`Q_{m,t}(n)`): `Papers.arxiv_1906_00366.cycPartixCount` and its basic properties.
- : Section 2.1 definitions and skip-count shorthands.
- : `Papers.arxiv_1906_00366.intPartixCount`.
- : `Papers.arxiv_1906_00366.modPartixStarCount`.
- :
  `Papers.arxiv_1906_00366.cycPartixCount_eq_add_modPartixStarCount`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1906_00366

/-! ### Integer-indexed binomial coefficients -/

/-- Integer-indexed binomial coefficient $\binom{n}{k}$ for $n \in \mathbb{N}$ and
$k \in \mathbb{Z}$, defined to be `0` when $k < 0$. -/
def intChoose (n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then n.choose k.toNat else 0

/-- Definitional unfolding of `intChoose`. -/
theorem intChoose_def (n : ℕ) (k : ℤ) :
    intChoose n k = if 0 ≤ k then n.choose k.toNat else 0 := rfl

@[simp, grind =]
theorem intChoose_ofNat (n k : ℕ) : intChoose n (k : ℤ) = n.choose k := by
  simp [intChoose]

@[simp, grind =]
theorem intChoose_neg (n : ℕ) {k : ℤ} (hk : k < 0) : intChoose n k = 0 := by
  simp [intChoose, not_le.mpr hk]

/-- For $n < k$, the integer-indexed binomial coefficient $\binom{n}{k}$ vanishes. -/
theorem intChoose_eq_zero_of_lt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) : intChoose n k = 0 := by
  by_cases hk0 : 0 ≤ k
  · simp [intChoose, hk0, Nat.choose_eq_zero_of_lt (by omega : n < k.toNat)]
  · simp [intChoose, hk0]

@[simp, grind =]
theorem intChoose_zero_right (n : ℕ) : intChoose n 0 = 1 := by
  simp [intChoose]

/-- Diagonal evaluation $\binom{n}{n} = 1$ for `intChoose`. -/
theorem intChoose_self (n : ℕ) : intChoose n n = 1 := by
  simp [intChoose]

/-- Pascal's recurrence $\binom{n + 1}{k} = \binom{n}{k} + \binom{n}{k - 1}$ for all
$n \in \mathbb{N}$ and $k \in \mathbb{Z}$. -/
theorem intChoose_succ_eq_add (n : ℕ) (k : ℤ) :
    intChoose (n + 1) k = intChoose n k + intChoose n (k - 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk1 : k - 1 < 0 := by omega
    simp [hk, hk1]
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    rw [hm1, intChoose_ofNat, intChoose_ofNat, intChoose_ofNat, Nat.choose_succ_succ, add_comm]

/-! ### Distinct-part integer partition counts -/

/-- Recursive count $q_{m,t}(n)$ of partitions of the integer $n$ into $t$ distinct positive parts
each at most $m$, returning `0` whenever $m < 0$, $t < 0$, or $n < 0$. -/
def intPartixCount (m t n : ℤ) : ℕ :=
  if m < 0 ∨ t < 0 ∨ n < 0 then 0
  else
    intPartixCount (m - 1) (t - 1) (n - t) +
      intPartixCount (m - 1) t (n - t) +
      if n = 0 ∧ m = 0 ∧ t = 0 then 1 else 0
termination_by (m + 1).toNat
decreasing_by
  all_goals omega

/-- Definitional recurrence equation for `intPartixCount`. -/
theorem intPartixCount_def (m t n : ℤ) :
    intPartixCount m t n =
      if m < 0 ∨ t < 0 ∨ n < 0 then 0
      else
        intPartixCount (m - 1) (t - 1) (n - t) +
          intPartixCount (m - 1) t (n - t) +
          if n = 0 ∧ m = 0 ∧ t = 0 then 1 else 0 := by
  rw [intPartixCount]

/-- Vanishing of `intPartixCount` when any parameter is negative. -/
theorem intPartixCount_of_neg {m t n : ℤ} (h : m < 0 ∨ t < 0 ∨ n < 0) :
    intPartixCount m t n = 0 := by
  rw [intPartixCount_def]
  simp only [h, ↓reduceIte]

@[simp, grind =]
theorem intPartixCount_of_left_neg {m : ℤ} (hm : m < 0) (t n : ℤ) :
    intPartixCount m t n = 0 :=
  intPartixCount_of_neg (Or.inl hm)

@[simp, grind =]
theorem intPartixCount_of_mid_neg (m : ℤ) {t : ℤ} (ht : t < 0) (n : ℤ) :
    intPartixCount m t n = 0 :=
  intPartixCount_of_neg (Or.inr (Or.inl ht))

@[simp, grind =]
theorem intPartixCount_of_right_neg (m t : ℤ) {n : ℤ} (hn : n < 0) :
    intPartixCount m t n = 0 :=
  intPartixCount_of_neg (Or.inr (Or.inr hn))

@[simp, grind =]
theorem intPartixCount_zero_zero_zero : intPartixCount 0 0 0 = 1 := by
  rw [intPartixCount_def]
  simp

/-- Unfolded recurrence of `intPartixCount` on non-negative integer parameters. -/
theorem intPartixCount_rec {m t n : ℤ} (hm : 0 ≤ m) (ht : 0 ≤ t) (hn : 0 ≤ n) :
    intPartixCount m t n =
      intPartixCount (m - 1) (t - 1) (n - t) +
        intPartixCount (m - 1) t (n - t) +
        if n = 0 ∧ m = 0 ∧ t = 0 then 1 else 0 := by
  have hneg : ¬ (m < 0 ∨ t < 0 ∨ n < 0) := by omega
  rw [intPartixCount_def]
  simp only [hneg, ↓reduceIte]

private lemma intPartixCount_nat_zero_left (t n : ℕ) :
    intPartixCount 0 t n = if t = 0 ∧ n = 0 then 1 else 0 := by
  rw [intPartixCount_rec le_rfl (Int.natCast_nonneg t) (Int.natCast_nonneg n)]
  simp [and_comm]

private lemma intPartixCount_nat_zero_mid (m n : ℕ) :
    intPartixCount m 0 n = if n = 0 then 1 else 0 := by
  induction m generalizing n with
  | zero =>
    have hz := intPartixCount_nat_zero_left 0 n
    simpa using hz
  | succ m ih =>
    rw [intPartixCount_rec (Int.natCast_nonneg (m + 1)) le_rfl (Int.natCast_nonneg n)]
    have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    have ht1 : (0 : ℤ) - 1 < 0 := by omega
    have hm0 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [hm1, intPartixCount_of_mid_neg _ ht1, sub_zero, zero_add]
    simp only [hm0, false_and, and_false, ↓reduceIte, add_zero, ih n]

private lemma sum_Icc_one_id (m : ℕ) :
    (Finset.Icc 1 m).sum id = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, id_eq, ih]
    have hdiv : 2 ∣ m * (m + 1) := Even.two_dvd (Nat.even_mul_succ_self m)
    obtain ⟨k, hk⟩ := hdiv
    rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
    have hmul2 : (m + 1) * (m + 2) = 2 * ((m + 1) + k) := by
      calc (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
        _ = 2 * ((m + 1) + k) := by rw [hk]; ring
    rw [hmul2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private lemma sum_sub_one_add_card {T : Finset ℕ} (hT : ∀ y ∈ T, 1 ≤ y) :
    (∑ y ∈ T, (y - 1)) + T.card = ∑ y ∈ T, y := by
  calc (∑ y ∈ T, (y - 1)) + T.card
      = (∑ y ∈ T, (y - 1)) + ∑ _y ∈ T, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ = ∑ y ∈ T, ((y - 1) + 1) := (Finset.sum_add_distrib).symm
    _ = ∑ y ∈ T, y := Finset.sum_congr rfl fun y hy ↦ Nat.sub_add_cancel (hT y hy)

private lemma card_filter_Icc_mem_one (m t k : ℕ) :
    (((Finset.Icc 1 m).powersetCard t).filter (fun S ↦ S.sum id = k)).card =
      ((((Finset.Icc 1 (m + 1)).powersetCard (t + 1)).filter
        (fun S ↦ S.sum id = k + (t + 1))).filter (fun S ↦ 1 ∈ S)).card := by
  refine Finset.card_bij (fun T _ ↦ insert 1 (T.image (· + 1))) ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    have hTsub : T.image (· + 1) ⊆ Finset.Icc 2 (m + 1) := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxI := Finset.mem_Icc.mp (hT.1.1 hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1not : 1 ∉ T.image (· + 1) := fun hm ↦ by have := Finset.mem_Icc.mp (hTsub hm); omega
    have hcard : (insert 1 (T.image (· + 1))).card = t + 1 := by
      rw [Finset.card_insert_of_notMem h1not,
        Finset.card_image_of_injective T (fun _ _ h ↦ by omega), hT.1.2]
    have hsum : (insert 1 (T.image (· + 1))).sum id = k + (t + 1) := by
      rw [Finset.sum_insert h1not, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      have hTid : ∑ x ∈ T, (x + 1) = ∑ x ∈ T, x + t := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hT.1.2]
      have hTid' : ∑ x ∈ T, x = k := hT.2
      simp only [id_eq]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
        fun y hy ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (hTsub hy)).1; omega,
          (Finset.mem_Icc.mp (hTsub hy)).2⟩⟩, hcard⟩, hsum⟩, Finset.mem_insert_self _ _⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT₁ hT₂
    have hnot1 : 1 ∉ T₁.image (· + 1) := fun hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨x, hx, _⟩
      have := Finset.mem_Icc.mp (hT₁.1.1 hx); omega
    have hnot2 : 1 ∉ T₂.image (· + 1) := fun hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨x, hx, _⟩
      have := Finset.mem_Icc.mp (hT₂.1.1 hx); omega
    have himg := congrArg (fun S ↦ S.erase 1) heq
    rw [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at himg
    exact Finset.image_injective (fun _ _ h ↦ by omega) himg
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hS
    let T := (S.erase 1).image (· - 1)
    have hSsub : ∀ y ∈ S.erase 1, 2 ≤ y ∧ y ≤ m + 1 := fun y hy ↦ by
      have hne : y ≠ 1 := (Finset.mem_erase.mp hy).1
      have hyI := Finset.mem_Icc.mp (hS.1.1.1 (Finset.mem_erase.mp hy).2); omega
    have hTsub : T ⊆ Finset.Icc 1 m := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hyb := hSsub y hy; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinjOn : Set.InjOn (· - 1) (S.erase 1 : Set ℕ) := fun y₁ hy₁ y₂ hy₂ h ↦ by
      dsimp only at h; have h1 := hSsub y₁ hy₁; have h2 := hSsub y₂ hy₂; omega
    have hTcard : T.card = t := by
      rw [Finset.card_image_of_injOn hinjOn, Finset.card_erase_of_mem hS.2, hS.1.1.2]; simp
    have hTsum : T.sum id = k := by
      have hser : ∑ x ∈ S.erase 1, x + 1 = k + (t + 1) := by
        simpa [id_eq, add_comm] using (Finset.add_sum_erase S id hS.2).trans hS.1.2
      rw [Finset.sum_image (fun y₁ hy₁ y₂ hy₂ h ↦ hinjOn hy₁ hy₂ h)]
      have hsum1 := sum_sub_one_add_card fun y hy ↦ by have := (hSsub y hy).1; omega
      rw [Finset.card_erase_of_mem hS.2, hS.1.1.2] at hsum1
      change ∑ y ∈ S.erase 1, (y - 1) = k; omega
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩, hTsum⟩, ?_⟩
    ext y
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    refine ⟨?_, fun hyS ↦ ?_⟩
    · rintro (rfl | ⟨x, ⟨z, ⟨hz1, hzS⟩, rfl⟩, rfl⟩)
      · exact hS.2
      · have hzb := hSsub z (Finset.mem_erase.mpr ⟨hz1, hzS⟩); rwa [Nat.sub_add_cancel (by omega)]
    · by_cases hy1 : y = 1
      · exact Or.inl hy1
      · have hyb := hSsub y (Finset.mem_erase.mpr ⟨hy1, hyS⟩)
        exact Or.inr ⟨y - 1, ⟨y, ⟨hy1, hyS⟩, rfl⟩, Nat.sub_add_cancel (by omega)⟩

private lemma card_filter_Icc_notMem_one (m t k : ℕ) :
    (((Finset.Icc 1 m).powersetCard (t + 1)).filter (fun S ↦ S.sum id = k)).card =
      ((((Finset.Icc 1 (m + 1)).powersetCard (t + 1)).filter
        (fun S ↦ S.sum id = k + (t + 1))).filter (fun S ↦ 1 ∉ S)).card := by
  refine Finset.card_bij (fun T _ ↦ T.image (· + 1)) ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    have hTsub : T.image (· + 1) ⊆ Finset.Icc 2 (m + 1) := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxI := Finset.mem_Icc.mp (hT.1.1 hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1not : 1 ∉ T.image (· + 1) := fun hm ↦ by have := Finset.mem_Icc.mp (hTsub hm); omega
    have hcard : (T.image (· + 1)).card = t + 1 := by
      rw [Finset.card_image_of_injective T (fun _ _ h ↦ by omega), hT.1.2]
    have hsum : (T.image (· + 1)).sum id = k + (t + 1) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      have hTid : ∑ x ∈ T, id (x + 1) = ∑ x ∈ T, x + (t + 1) := by
        simp only [id_eq]; rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          hT.1.2]
      have hTid' : ∑ x ∈ T, x = k := hT.2
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨fun y hy ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (hTsub hy)).1; omega,
        (Finset.mem_Icc.mp (hTsub hy)).2⟩, hcard⟩, hsum⟩, h1not⟩
  · intro T₁ _ T₂ _ heq
    exact Finset.image_injective (fun _ _ h ↦ by omega) heq
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hS
    let T := S.image (· - 1)
    have hSsub : ∀ y ∈ S, 2 ≤ y ∧ y ≤ m + 1 := fun y hy ↦ by
      have hyI := Finset.mem_Icc.mp (hS.1.1.1 hy)
      have hne : y ≠ 1 := fun h1 ↦ hS.2 (h1 ▸ hy); omega
    have hTsub : T ⊆ Finset.Icc 1 m := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hyb := hSsub y hy; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinjOn : Set.InjOn (· - 1) (S : Set ℕ) := fun y₁ hy₁ y₂ hy₂ h ↦ by
      dsimp only at h; have h1 := hSsub y₁ hy₁; have h2 := hSsub y₂ hy₂; omega
    have hTcard : T.card = t + 1 := by
      rw [Finset.card_image_of_injOn hinjOn, hS.1.1.2]
    have hTsum : T.sum id = k := by
      have hSsum : ∑ y ∈ S, y = k + (t + 1) := hS.1.2
      rw [Finset.sum_image (fun y₁ hy₁ y₂ hy₂ h ↦ hinjOn hy₁ hy₂ h)]
      have hsum1 := sum_sub_one_add_card fun y hy ↦ by have := (hSsub y hy).1; omega
      rw [hS.1.1.2] at hsum1; change ∑ y ∈ S, (y - 1) = k; omega
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩, hTsum⟩, ?_⟩
    ext y; simp only [T, Finset.mem_image]
    refine ⟨?_, fun hyS ↦ ?_⟩
    · rintro ⟨x, ⟨z, hzS, rfl⟩, rfl⟩
      have hzb := hSsub z hzS; rwa [Nat.sub_add_cancel (by omega)]
    · have hyb := hSsub y hyS; exact ⟨y - 1, ⟨y, hyS, rfl⟩, Nat.sub_add_cancel (by omega)⟩

/-- Combinatorial interpretation of $q_{m,t}(n)$ for natural numbers $m, t, n$: it counts
$t$-element subsets of $\{1, \dots, m\}$ whose elements sum to $n$. -/
theorem intPartixCount_nat_eq_card_powersetCard (m t n : ℕ) :
    intPartixCount m t n =
      (((Finset.Icc 1 m).powersetCard t).filter (fun S ↦ S.sum id = n)).card := by
  induction m generalizing t n with
  | zero =>
    have hz := intPartixCount_nat_zero_left t n
    have hpow : ∀ r : ℕ, Finset.powersetCard (r + 1) (∅ : Finset ℕ) = ∅ := fun r ↦
      Finset.powersetCard_eq_empty.mpr (by simp)
    simp only [Nat.cast_zero] at hz ⊢
    rw [hz]
    rcases t with _ | t <;> rcases n with _ | n <;>
      simp [Finset.filter_singleton, hpow]
  | succ m ih =>
    rcases t with _ | t
    · have hz := intPartixCount_nat_zero_mid (m + 1) n
      simp only [Nat.cast_zero] at hz ⊢
      rw [hz, Finset.powersetCard_zero]
      rcases n with _ | n <;> simp [Finset.filter_singleton]
    · by_cases hn : n < t + 1
      · have hneg : (n : ℤ) - ((t + 1 : ℕ) : ℤ) < 0 := by omega
        have hm0 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
        rw [intPartixCount_rec (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (Int.natCast_nonneg _), intPartixCount_of_right_neg _ _ hneg,
          intPartixCount_of_right_neg _ _ hneg]
        simp only [hm0, false_and, and_false, ↓reduceIte, add_zero]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS
        rw [Finset.mem_powersetCard] at hS
        have hsum : t + 1 ≤ S.sum id := by
          calc t + 1 = ∑ _x ∈ S, 1 := by simp [hS.2]
            _ ≤ S.sum id := Finset.sum_le_sum fun x hx ↦ (Finset.mem_Icc.mp (hS.1 hx)).1
        omega
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hn)
        have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
        have ht1 : ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) := by push_cast; ring
        have hnt : ((k + (t + 1) : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) = (k : ℤ) := by omega
        have hm0 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
        rw [intPartixCount_rec (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (Int.natCast_nonneg _), hm1, ht1, hnt]
        simp only [hm0, false_and, and_false, ↓reduceIte, add_zero]
        rw [ih t k, ih (t + 1) k, card_filter_Icc_mem_one, card_filter_Icc_notMem_one]
        let F := ((Finset.Icc 1 (m + 1)).powersetCard (t + 1)).filter
          (fun S ↦ S.sum id = k + (t + 1))
        have hF_split : F = F.filter (fun S ↦ 1 ∈ S) ∪ F.filter (fun S ↦ 1 ∉ S) := by
          ext S
          simp only [Finset.mem_union, Finset.mem_filter]
          tauto
        have hF_disj : Disjoint (F.filter (fun S ↦ 1 ∈ S)) (F.filter (fun S ↦ 1 ∉ S)) := by
          rw [Finset.disjoint_left]
          intro S h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        change (F.filter (fun S ↦ 1 ∈ S)).card + (F.filter (fun S ↦ 1 ∉ S)).card = F.card
        rw [← Finset.card_union_of_disjoint hF_disj, ← hF_split]

/-- Vanishing of $q_{m,t}(n)$ when $0 \le m < t$. -/
theorem intPartixCount_eq_zero_of_lt_t {m t : ℤ} (hm : 0 ≤ m) (ht : m < t) (n : ℤ) :
    intPartixCount m t n = 0 := by
  by_cases hn : n < 0
  · exact intPartixCount_of_right_neg m t hn
  · obtain ⟨m₀, rfl⟩ : ∃ m₀ : ℕ, m = m₀ := ⟨m.toNat, by omega⟩
    obtain ⟨t₀, rfl⟩ : ∃ t₀ : ℕ, t = t₀ := ⟨t.toNat, by omega⟩
    obtain ⟨n₀, rfl⟩ : ∃ n₀ : ℕ, n = n₀ := ⟨n.toNat, by omega⟩
    rw [intPartixCount_nat_eq_card_powersetCard]
    have hlt : (Finset.Icc 1 m₀).card < t₀ := by
      rw [Nat.card_Icc]
      omega
    rw [Finset.powersetCard_eq_empty.mpr hlt, Finset.filter_empty, Finset.card_empty]

/-- Vanishing of $q_{m,t}(n)$ when $m \ge 0$ and $n > m(m+1)/2$. -/
theorem intPartixCount_eq_zero_of_n_gt {m n : ℤ} (hm : 0 ≤ m)
    (hn : m * (m + 1) / 2 < n) (t : ℤ) :
    intPartixCount m t n = 0 := by
  by_cases ht : t < 0
  · exact intPartixCount_of_mid_neg m ht n
  · have hm_tri : 0 ≤ m * (m + 1) / 2 := Int.ediv_nonneg (mul_nonneg hm (by omega)) (by omega)
    have hn0 : 0 ≤ n := le_trans hm_tri hn.le
    obtain ⟨m₀, rfl⟩ : ∃ m₀ : ℕ, m = m₀ := ⟨m.toNat, by omega⟩
    obtain ⟨t₀, rfl⟩ : ∃ t₀ : ℕ, t = t₀ := ⟨t.toNat, by omega⟩
    obtain ⟨n₀, rfl⟩ : ∃ n₀ : ℕ, n = n₀ := ⟨n.toNat, by omega⟩
    have hnat : m₀ * (m₀ + 1) / 2 < n₀ := by
      have hcast : ((m₀ * (m₀ + 1) / 2 : ℕ) : ℤ) = (m₀ : ℤ) * ((m₀ : ℤ) + 1) / 2 := by
        push_cast
        rfl
      omega
    rw [intPartixCount_nat_eq_card_powersetCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    have hSsub := (Finset.mem_powersetCard.mp hS).1
    have hle : S.sum id ≤ m₀ * (m₀ + 1) / 2 :=
      (Finset.sum_le_sum_of_subset hSsub).trans_eq (sum_Icc_one_id m₀)
    omega

/-! ### Cyclic group distinct-part partition counts -/

/-- Number $Q_{m,t}(n)$ of $t$-element subsets of $\mathbb{Z}/m\mathbb{Z}$ whose elements sum
to $n$, returning `0` when $m = 0$ or $t < 0$. -/
def cycPartixCount : (m : ℕ) → ℤ → ZMod m → ℕ
  | 0, _, _ => 0
  | m + 1, t, n =>
    if 0 ≤ t then
      (((Finset.univ : Finset (ZMod (m + 1))).powersetCard t.toNat).filter
        (fun S ↦ S.sum id = n)).card
    else 0

/-- Definitional expression for `cycPartixCount` when `m` is nonzero. -/
theorem cycPartixCount_def (m : ℕ) [NeZero m] (t : ℤ) (n : ZMod m) :
    cycPartixCount m t n =
      if 0 ≤ t then
        (((Finset.univ : Finset (ZMod m)).powersetCard t.toNat).filter
          (fun S ↦ S.sum id = n)).card
      else 0 := by
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => rfl

@[simp, grind =]
theorem cycPartixCount_zero_left (t : ℤ) (n : ZMod 0) : cycPartixCount 0 t n = 0 := rfl

@[simp, grind =]
theorem cycPartixCount_of_neg (m : ℕ) {t : ℤ} (ht : t < 0) (n : ZMod m) :
    cycPartixCount m t n = 0 := by
  cases m with
  | zero => rfl
  | succ k => simp [cycPartixCount, not_le.mpr ht]

/-- Evaluation of `cycPartixCount` at a natural-number part count `t`. -/
theorem cycPartixCount_nat (m : ℕ) [NeZero m] (t : ℕ) (n : ZMod m) :
    cycPartixCount m (t : ℤ) n =
      (((Finset.univ : Finset (ZMod m)).powersetCard t).filter (fun S ↦ S.sum id = n)).card := by
  rw [cycPartixCount_def]
  simp

/-- Vanishing of $Q_{m,t}(n)$ when $t > m$. -/
theorem cycPartixCount_eq_zero_of_lt {m : ℕ} {t : ℤ} (ht : (m : ℤ) < t) (n : ZMod m) :
    cycPartixCount m t n = 0 := by
  cases m with
  | zero => simp
  | succ k =>
    have hpos : 0 ≤ t := by omega
    rw [cycPartixCount_def]
    simp only [hpos, ↓reduceIte]
    have hcard : (Finset.univ : Finset (ZMod (k + 1))).card < t.toNat := by
      rw [Finset.card_univ, ZMod.card]
      omega
    rw [Finset.powersetCard_eq_empty.mpr hcard, Finset.filter_empty, Finset.card_empty]

/-- Evaluation $Q_{m,0}(n) = [n = 0]$ for $m > 0$. -/
theorem cycPartixCount_zero {m : ℕ} (hm : 0 < m) (n : ZMod m) :
    cycPartixCount m 0 n = if n = 0 then 1 else 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [cycPartixCount_def]
  simp only [le_rfl, ↓reduceIte, Int.toNat_zero, Finset.powersetCard_zero, Finset.filter_singleton,
    Finset.sum_empty, id_eq]
  by_cases hn : n = 0 <;> simp [hn, eq_comm]

/-- Sum of all elements of $\mathbb{Z}/m\mathbb{Z}$ for nonzero $m$: `0` when $m$ is odd, and
$m / 2 \bmod m$ when $m$ is even. -/
theorem sum_univ_zmod {m : ℕ} [NeZero m] :
    ∑ x : ZMod m, x = if Odd m then 0 else ((m / 2 : ℕ) : ZMod m) := by
  have hsum : ∑ x : ZMod m, x = ∑ k ∈ Finset.range m, (k : ZMod m) :=
    Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
      (fun _ _ _ _ h ↦ ZMod.val_injective m h)
      (fun k hk ↦ ⟨(k : ZMod m), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
      (fun x _ ↦ (ZMod.natCast_zmod_val x).symm)
  have hcast : ∑ k ∈ Finset.range m, (k : ZMod m) = ((∑ k ∈ Finset.range m, k : ℕ) : ZMod m) :=
    (Nat.cast_sum (Finset.range m) (fun k ↦ k)).symm
  rw [hsum, hcast, Finset.sum_range_id]
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hmpos : 0 < m := NeZero.pos m
    have hr1 : 1 ≤ r := by omega
    have hm_eq : m = 2 * r := by omega
    have hnotOdd : ¬ Odd m := by
      rw [Nat.not_odd_iff_even]
      exact ⟨r, hr⟩
    simp only [hnotOdd, ↓reduceIte]
    have hmul : m * (m - 1) = 2 * (m * (r - 1) + r) := by
      rw [hm_eq]
      have : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
      rw [this]
      ring
    have hdiv : m * (m - 1) / 2 = m * (r - 1) + r := by
      rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hr_half : m / 2 = r := by omega
    rw [hdiv, hr_half, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  · have hOdd : Odd m := ⟨r, hr⟩
    simp only [hOdd, ↓reduceIte]
    have hmul : m * (m - 1) = 2 * (m * r) := by
      have hm1 : m - 1 = 2 * r := by omega
      rw [hm1]
      ring
    rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.cast_mul,
      ZMod.natCast_self, zero_mul]

/-- Evaluation $Q_{m,m}(n)$ for $m > 0$: `1` iff $n$ equals the sum of all elements of
$\mathbb{Z}/m\mathbb{Z}$. -/
theorem cycPartixCount_self {m : ℕ} (hm : 0 < m) (n : ZMod m) :
    cycPartixCount m m n =
      if n = (if Odd m then 0 else ((m / 2 : ℕ) : ZMod m)) then 1 else 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [cycPartixCount_def]
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  have hpow : (Finset.univ : Finset (ZMod m)).powersetCard m = {Finset.univ} := by
    simpa [ZMod.card] using Finset.powersetCard_self (Finset.univ : Finset (ZMod m))
  have hsum : (Finset.univ : Finset (ZMod m)).sum id =
      if Odd m then 0 else ((m / 2 : ℕ) : ZMod m) := sum_univ_zmod
  rw [hpow, Finset.filter_singleton, hsum]
  by_cases hn : n = (if Odd m then 0 else ((m / 2 : ℕ) : ZMod m)) <;> simp [hn, eq_comm]

/-- Total count of $t$-element subsets of $\mathbb{Z}/m\mathbb{Z}$ across all target sums $n$:
$\sum_{n \in \mathbb{Z}/m\mathbb{Z}} Q_{m,t}(n) = \binom{m}{t}$. -/
theorem sum_cycPartixCount_eq_intChoose (m : ℕ) [NeZero m] (t : ℤ) :
    ∑ n : ZMod m, cycPartixCount m t n = intChoose m t := by
  by_cases ht : t < 0
  · simp [ht]
  · have hle : 0 ≤ t := not_lt.mp ht
    have hite : ∀ n : ZMod m, cycPartixCount m t n =
        (((Finset.univ : Finset (ZMod m)).powersetCard t.toNat).filter
          (fun S ↦ S.sum id = n)).card := fun n ↦ by
      rw [cycPartixCount_def]
      simp only [hle, ↓reduceIte]
    simp_rw [hite]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp [intChoose, hle, ZMod.card]

/-- Sum of `cycPartixCount m t n` over `n` represented by `0, …, m - 1` when `0 < m`. -/
theorem sum_range_cycPartixCount_eq_intChoose {m : ℕ} (hm : 0 < m) (t : ℤ) :
    ∑ j ∈ Finset.range m, cycPartixCount m t j = intChoose m t := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [← sum_cycPartixCount_eq_intChoose m t]
  exact Finset.sum_bij (fun j _ ↦ (j : ZMod m)) (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₂)] at hval)
    (fun n _ ↦ ⟨n.val, Finset.mem_range.mpr n.val_lt, ZMod.natCast_zmod_val n⟩)
    (fun _ _ ↦ rfl)

/-! ### Zero-avoiding cyclic partition counts and convolution -/

/-- Zero-avoiding cyclic partition count $Q^*_{m,t}(n)$: for $m > 0$, defined as
$\sum_{j=0}^{m-1} q_{m-1,t}(mj + n')$ where $n' = n.\mathrm{val} \in \{0, \dots, m - 1\}$,
and `0` when $m = 0$. -/
def modPartixStarCount (m : ℕ) (t : ℤ) (n : ZMod m) : ℕ :=
  if m = 0 then 0
  else ∑ j ∈ Finset.range m, intPartixCount ((m : ℤ) - 1) t ((m : ℤ) * (j : ℤ) + n.val)

/-- Definitional unfolding of `modPartixStarCount`. -/
theorem modPartixStarCount_def (m : ℕ) (t : ℤ) (n : ZMod m) :
    modPartixStarCount m t n =
      if m = 0 then 0
      else ∑ j ∈ Finset.range m, intPartixCount ((m : ℤ) - 1) t ((m : ℤ) * (j : ℤ) + n.val) :=
  rfl

@[simp, grind =]
theorem modPartixStarCount_zero_left (t : ℤ) (n : ZMod 0) :
    modPartixStarCount 0 t n = 0 := rfl

@[simp]
theorem modPartixStarCount_of_neg (m : ℕ) {t : ℤ} (ht : t < 0) (n : ZMod m) :
    modPartixStarCount m t n = 0 := by
  by_cases hm : m = 0
  · subst hm; rfl
  · rw [modPartixStarCount_def]
    simp only [hm, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ intPartixCount_of_mid_neg _ ht _

/-- Vanishing of $Q^*_{m,t}(n)$ when $m \le t$. -/
theorem modPartixStarCount_eq_zero_of_le {m : ℕ} {t : ℤ} (ht : (m : ℤ) ≤ t) (n : ZMod m) :
    modPartixStarCount m t n = 0 := by
  by_cases hm : m = 0
  · subst hm; rfl
  · rw [modPartixStarCount_def]
    simp only [hm, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ intPartixCount_eq_zero_of_lt_t (by omega) (by omega) _

/-- Agreement of `modPartixStarCount m t n` with any extended $\mathbb{Z}$-indexed interval sum
$\sum_{j = a}^{b} q_{m-1,t}(mj + n.\mathrm{val})$ whenever $a \le 0$ and $m - 1 \le b$. -/
theorem modPartixStarCount_eq_sum_Icc (m : ℕ) (t : ℤ) (n : ZMod m) {a b : ℤ}
    (ha : a ≤ 0) (hb : (m : ℤ) - 1 ≤ b) :
    modPartixStarCount m t n =
      ∑ j ∈ Finset.Icc a b, intPartixCount ((m : ℤ) - 1) t ((m : ℤ) * j + n.val) := by
  by_cases hm : m = 0
  · subst hm
    simp only [modPartixStarCount_zero_left, Nat.cast_zero, zero_sub, zero_mul, zero_add]
    symm
    exact Finset.sum_eq_zero fun j _ ↦ intPartixCount_of_left_neg (by omega) _ _
  · have : NeZero m := ⟨hm⟩
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hsub : Finset.Icc (0 : ℤ) ((m : ℤ) - 1) ⊆ Finset.Icc a b :=
      Finset.Icc_subset_Icc ha hb
    have hIcc_eq :
        ∑ j ∈ Finset.Icc a b, intPartixCount ((m : ℤ) - 1) t ((m : ℤ) * j + n.val) =
          ∑ j ∈ Finset.Icc (0 : ℤ) ((m : ℤ) - 1),
            intPartixCount ((m : ℤ) - 1) t ((m : ℤ) * j + n.val) := by
      refine (Finset.sum_subset hsub fun j hj hnot ↦ ?_).symm
      rw [Finset.mem_Icc] at hj hnot
      rcases lt_or_ge j 0 with hj_neg | hj_nonneg
      · have hval_lt : (n.val : ℤ) < m := Int.ofNat_lt.mpr n.val_lt
        have hj1 : j + 1 ≤ 0 := by omega
        have hmul : (m : ℤ) * (j + 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) hj1
        have harg_neg : (m : ℤ) * j + n.val < 0 := by linarith
        exact intPartixCount_of_right_neg _ _ harg_neg
      · have hm_le_j : (m : ℤ) ≤ j := by omega
        have htri_lt : ((m : ℤ) - 1) * (((m : ℤ) - 1) + 1) / 2 < (m : ℤ) * j + n.val := by
          have hm1 : (1 : ℤ) ≤ m := by omega
          have h1 : ((m : ℤ) - 1) * (((m : ℤ) - 1) + 1) < 2 * ((m : ℤ) * m) := by nlinarith
          have hdiv : ((m : ℤ) - 1) * (((m : ℤ) - 1) + 1) / 2 < (m : ℤ) * m := by omega
          have hnval : (0 : ℤ) ≤ n.val := Int.natCast_nonneg _
          have hmj : (m : ℤ) * m ≤ (m : ℤ) * j :=
            mul_le_mul_of_nonneg_left hm_le_j (Int.natCast_nonneg m)
          omega
        exact intPartixCount_eq_zero_of_n_gt (by omega) htri_lt t
    rw [hIcc_eq, modPartixStarCount_def]
    simp only [hm, ↓reduceIte]
    refine Finset.sum_bij (fun j _ ↦ (j : ℤ))
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨Int.natCast_nonneg j, by
        have := Finset.mem_range.mp hj
        omega⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun j hj ↦ ?_)
      (fun _ _ ↦ rfl)
    have hjI := Finset.mem_Icc.mp hj
    exact ⟨j.toNat, Finset.mem_range.mpr (by omega), by omega⟩

private lemma card_filter_erase_zero_eq_mod {m : ℕ} [NeZero m] (k : ℕ) (n : ZMod m) :
    (((Finset.univ.erase (0 : ZMod m)).powersetCard k).filter (fun S ↦ S.sum id = n)).card =
      (((Finset.Icc 1 (m - 1)).powersetCard k).filter (fun T ↦ T.sum id % m = n.val)).card := by
  refine Finset.card_bij (fun S _ ↦ S.image ZMod.val) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    have hSub : S.image ZMod.val ⊆ Finset.Icc 1 (m - 1) := fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (hS.1.1 hx)).1
      have hxp : 0 < x.val := Nat.pos_of_ne_zero fun hz ↦ hx0 ((ZMod.val_eq_zero x).mp hz)
      have hxl : x.val < m := x.val_lt
      exact Finset.mem_Icc.mpr ⟨hxp, by omega⟩
    have hcard : (S.image ZMod.val).card = k := by
      rw [Finset.card_image_of_injective S (ZMod.val_injective m), hS.1.2]
    have hsum : (S.image ZMod.val).sum id % m = n.val := by
      have hcast : ((∑ x ∈ S, x.val : ℕ) : ZMod m) = n := by
        simpa [Nat.cast_sum, ZMod.natCast_zmod_val] using hS.2
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast] at hval
      rw [Finset.sum_image (fun x _ y _ h ↦ ZMod.val_injective m h)]
      simpa [id_eq] using hval
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSub, hcard⟩, hsum⟩
  · intro S₁ _ S₂ _ heq
    exact Finset.image_injective (ZMod.val_injective m) heq
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    let S := T.image (Nat.cast : ℕ → ZMod m)
    have hSub : S ⊆ Finset.univ.erase (0 : ZMod m) := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have haI := Finset.mem_Icc.mp (hT.1.1 ha)
      have hne0 : (a : ZMod m) ≠ 0 := fun hz ↦ by
        have hv := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      exact Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩
    have hinjOn : Set.InjOn (Nat.cast : ℕ → ZMod m) (T : Set ℕ) := fun a₁ ha₁ a₂ ha₂ h ↦ by
      have ha1I := Finset.mem_Icc.mp (hT.1.1 ha₁)
      have ha2I := Finset.mem_Icc.mp (hT.1.1 ha₂)
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    have hsum : S.sum id = n := by
      rw [Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h ↦ hinjOn ha₁ ha₂ h)]
      have hcast : (∑ a ∈ T, id (a : ZMod m)) = ((T.sum id : ℕ) : ZMod m) := by simp [id_eq]
      rw [hcast]
      apply ZMod.val_injective m
      rw [ZMod.val_natCast, hT.2]
    have himg : S.image ZMod.val = T := by
      ext a; simp only [S, Finset.mem_image]
      refine ⟨?_, fun haT ↦ ?_⟩
      · rintro ⟨x, ⟨b, hbT, rfl⟩, rfl⟩
        have hbI := Finset.mem_Icc.mp (hT.1.1 hbT); rwa [ZMod.val_natCast_of_lt (by omega)]
      · have haI := Finset.mem_Icc.mp (hT.1.1 haT)
        exact ⟨(a : ZMod m), ⟨a, haT, rfl⟩, ZMod.val_natCast_of_lt (by omega)⟩
    exact ⟨S, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hSub, (Finset.card_image_of_injOn hinjOn).trans hT.1.2⟩,
        hsum⟩, himg⟩

/-- Combinatorial characterization of $Q^*_{m,t}(n)$ for $m > 0$ and $t \ge 0$: it counts
$t$-element subsets of $(\mathbb{Z}/m\mathbb{Z}) \setminus \{0\}$ whose elements sum to $n$. -/
theorem modPartixStarCount_eq_card_erase_zero {m : ℕ} [NeZero m] {t : ℤ} (ht : 0 ≤ t)
    (n : ZMod m) :
    modPartixStarCount m t n =
      (((Finset.univ.erase (0 : ZMod m)).powersetCard t.toNat).filter
        (fun S ↦ S.sum id = n)).card := by
  have hm_ne : m ≠ 0 := NeZero.ne m
  have hm_pos : 0 < m := NeZero.pos m
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k := ⟨t.toNat, by omega⟩
  rw [Int.toNat_natCast]
  let I := Finset.Icc 1 (m - 1)
  have hpart : (I.powersetCard k).filter (fun T ↦ T.sum id % m = n.val) =
      (Finset.range m).biUnion
        (fun j ↦ (I.powersetCard k).filter (fun T ↦ T.sum id = m * j + n.val)) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hT, hmod⟩
      refine ⟨T.sum id / m, ?_, hT, by rw [← hmod, Nat.div_add_mod]⟩
      have hTsub := (Finset.mem_powersetCard.mp hT).1
      have hsum_le : T.sum id ≤ (m - 1) * m / 2 :=
        (Finset.sum_le_sum_of_subset hTsub).trans_eq (by
          rw [sum_Icc_one_id (m - 1), Nat.sub_add_cancel hm_pos])
      have hlt_sq : (m - 1) * m / 2 < m * m := by
        rcases m with _ | m'
        · exact absurd rfl hm_ne
        · have hmul : m' * (m' + 1) < 2 * ((m' + 1) * (m' + 1)) := by nlinarith
          change m' * (m' + 1) / 2 < (m' + 1) * (m' + 1); omega
      exact Nat.lt_of_mul_lt_mul_left
        ((Nat.mul_div_le (T.sum id) m).trans_lt (hsum_le.trans_lt hlt_sq))
    · rintro ⟨j, _, hT, hsum⟩
      exact ⟨hT, by rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt n.val_lt]⟩
  have hdisj : (Finset.range m : Set ℕ).PairwiseDisjoint
      (fun j ↦ (I.powersetCard k).filter (fun T ↦ T.sum id = m * j + n.val)) := by
    intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro T h1 h2
    have heq : m * j₁ + n.val = m * j₂ + n.val :=
      (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
    exact hne (Nat.mul_left_cancel hm_pos (Nat.add_right_cancel heq))
  change modPartixStarCount m k n =
    (((Finset.univ.erase (0 : ZMod m)).powersetCard k).filter (fun S ↦ S.sum id = n)).card
  rw [card_filter_erase_zero_eq_mod, hpart, Finset.card_biUnion hdisj, modPartixStarCount_def]
  simp only [hm_ne, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hm1 : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
  have harg : (m : ℤ) * (j : ℤ) + (n.val : ℤ) = ((m * j + n.val : ℕ) : ℤ) := by push_cast; ring
  rw [hm1, harg, intPartixCount_nat_eq_card_powersetCard]

/-- Evaluation $Q^*_{m,0}(n) = [n = 0]$ for $m > 0$. -/
theorem modPartixStarCount_zero {m : ℕ} (hm : 0 < m) (n : ZMod m) :
    modPartixStarCount m 0 n = if n = 0 then 1 else 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [modPartixStarCount_eq_card_erase_zero le_rfl, Int.toNat_zero, Finset.powersetCard_zero,
    Finset.filter_singleton, Finset.sum_empty]
  by_cases hn : n = 0 <;> simp [hn, eq_comm]

/-- Partition-splitting convolution identity $Q_{m,t}(n) = Q^*_{m,t-1}(n) + Q^*_{m,t}(n)$ for
$m > 0$. -/
theorem cycPartixCount_eq_add_modPartixStarCount {m : ℕ} (hm : 0 < m) (t : ℤ) (n : ZMod m) :
    cycPartixCount m t n = modPartixStarCount m (t - 1) n + modPartixStarCount m t n := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have ht1 : t - 1 < 0 := by omega
    simp [ht, ht1]
  · have hm1 : (0 : ℤ) - 1 < 0 := by omega
    rw [cycPartixCount_zero hm, modPartixStarCount_of_neg m hm1, modPartixStarCount_zero hm,
      zero_add]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = (k + 1 : ℕ) := ⟨(t - 1).toNat, by omega⟩
    have : NeZero m := ⟨hm.ne'⟩
    have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    rw [hk1, cycPartixCount_nat, modPartixStarCount_eq_card_erase_zero (Int.natCast_nonneg k),
      modPartixStarCount_eq_card_erase_zero (Int.natCast_nonneg (k + 1))]
    simp only [Int.toNat_natCast]
    have huniv : (Finset.univ : Finset (ZMod m)) = insert 0 (Finset.univ.erase (0 : ZMod m)) :=
      (Finset.insert_erase (Finset.mem_univ (0 : ZMod m))).symm
    conv_lhs =>
      rw [huniv, Finset.powersetCard_succ_insert (Finset.notMem_erase 0 Finset.univ) k,
        Finset.filter_union]
    let U := Finset.univ.erase (0 : ZMod m)
    have hmem0 : ∀ T ∈ U.powersetCard k, (0 : ZMod m) ∉ T := fun T hT h0 ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 h0)).1 rfl
    have hdisj : Disjoint
        ((U.powersetCard (k + 1)).filter (fun S ↦ S.sum id = n))
        (((U.powersetCard k).image (insert (0 : ZMod m))).filter (fun S ↦ S.sum id = n)) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have h0not : (0 : ZMod m) ∉ S := fun h0 ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1 h0)).1 rfl
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨T, _, rfl⟩
      exact h0not (Finset.mem_insert_self 0 T)
    rw [Finset.card_union_of_disjoint hdisj, add_comm]
    congr 1
    have himg_eq :
        ((U.powersetCard k).image (insert (0 : ZMod m))).filter (fun S ↦ S.sum id = n) =
          ((U.powersetCard k).filter (fun S ↦ S.sum id = n)).image (insert (0 : ZMod m)) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨T, hT, rfl⟩, hsum⟩
        rw [Finset.sum_insert (hmem0 T hT), id_eq, zero_add] at hsum
        exact ⟨T, ⟨hT, hsum⟩, rfl⟩
      · rintro ⟨T, ⟨hT, hsum⟩, rfl⟩
        exact ⟨⟨T, hT, rfl⟩, by rwa [Finset.sum_insert (hmem0 T hT), id_eq, zero_add]⟩
    rw [himg_eq]
    refine Finset.card_image_of_injOn
      (f := (insert (0 : ZMod m) : Finset (ZMod m) → Finset (ZMod m)))
      fun T₁ hT₁ T₂ hT₂ heq ↦ ?_
    have he := congrArg (fun S ↦ S.erase (0 : ZMod m)) heq
    rwa [Finset.erase_insert (hmem0 T₁ (Finset.mem_filter.mp hT₁).1),
      Finset.erase_insert (hmem0 T₂ (Finset.mem_filter.mp hT₂).1)] at he

/-! ### Modular skip-count shorthands -/

/-- Modular skip-count shorthand $\ddot{Q}_{m,t,s}(n) = \sum_{u \equiv t \bmod s} Q_{m,u}(n)$,
summed over $u \in \{0, \dots, m\}$ with $u \equiv t \pmod s$. -/
def skipPartixCount (m : ℕ) (t : ℤ) (s : ℕ) (n : ZMod m) : ℕ :=
  ∑ u ∈ (Finset.Icc (0 : ℤ) m).filter (fun u ↦ u ≡ t [ZMOD s]), cycPartixCount m u n

/-- Modular zero-avoiding skip-count shorthand
$\ddot{Q}^*_{m,t,s}(n) = \sum_{u \equiv t \bmod s} Q^*_{m,u}(n)$,
summed over $u \in \{0, \dots, m\}$ with $u \equiv t \pmod s$. -/
def skipPartixStarCount (m : ℕ) (t : ℤ) (s : ℕ) (n : ZMod m) : ℕ :=
  ∑ u ∈ (Finset.Icc (0 : ℤ) m).filter (fun u ↦ u ≡ t [ZMOD s]), modPartixStarCount m u n

/-- Definitional unfolding of `skipPartixCount`. -/
theorem skipPartixCount_def (m : ℕ) (t : ℤ) (s : ℕ) (n : ZMod m) :
    skipPartixCount m t s n =
      ∑ u ∈ (Finset.Icc (0 : ℤ) m).filter (fun u ↦ u ≡ t [ZMOD s]), cycPartixCount m u n := rfl

/-- Definitional unfolding of `skipPartixStarCount`. -/
theorem skipPartixStarCount_def (m : ℕ) (t : ℤ) (s : ℕ) (n : ZMod m) :
    skipPartixStarCount m t s n =
      ∑ u ∈ (Finset.Icc (0 : ℤ) m).filter (fun u ↦ u ≡ t [ZMOD s]),
        modPartixStarCount m u n := rfl

private lemma filter_Icc_modEq_congr (m : ℕ) {t₁ t₂ : ℤ} {s : ℕ} (h : t₁ ≡ t₂ [ZMOD s]) :
    (Finset.Icc (0 : ℤ) m).filter (fun u ↦ u ≡ t₁ [ZMOD s]) =
      (Finset.Icc (0 : ℤ) m).filter (fun u ↦ u ≡ t₂ [ZMOD s]) := by
  ext u
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ ⟨fun hu ↦ hu.trans h, fun hu ↦ hu.trans h.symm⟩

/-- Invariance of `skipPartixCount` under replacing `t` by a congruent integer modulo `s`. -/
theorem skipPartixCount_of_modEq (m : ℕ) {t₁ t₂ : ℤ} {s : ℕ} (h : t₁ ≡ t₂ [ZMOD s])
    (n : ZMod m) :
    skipPartixCount m t₁ s n = skipPartixCount m t₂ s n := by
  simp only [skipPartixCount_def, filter_Icc_modEq_congr m h]

/-- Invariance of `skipPartixStarCount` under replacing `t` by a congruent integer modulo `s`. -/
theorem skipPartixStarCount_of_modEq (m : ℕ) {t₁ t₂ : ℤ} {s : ℕ} (h : t₁ ≡ t₂ [ZMOD s])
    (n : ZMod m) :
    skipPartixStarCount m t₁ s n = skipPartixStarCount m t₂ s n := by
  simp only [skipPartixStarCount_def, filter_Icc_modEq_congr m h]

/-- Extension of `skipPartixCount` to any interval `Icc a b` with $a \le 0$ and $m \le b$. -/
theorem skipPartixCount_eq_sum_Icc (m : ℕ) (t : ℤ) (s : ℕ) (n : ZMod m) {a b : ℤ}
    (ha : a ≤ 0) (hb : (m : ℤ) ≤ b) :
    skipPartixCount m t s n =
      ∑ u ∈ (Finset.Icc a b).filter (fun u ↦ u ≡ t [ZMOD s]), cycPartixCount m u n := by
  rw [skipPartixCount_def]
  refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc ha hb)) ?_
  intro u hu hnot
  rw [Finset.mem_filter, Finset.mem_Icc] at hu hnot
  have hnotI : ¬ (0 ≤ u ∧ u ≤ m) := fun h ↦ hnot ⟨h, hu.2⟩
  rcases lt_or_ge u 0 with hu_neg | hu_nonneg
  · exact cycPartixCount_of_neg m hu_neg n
  · have hm_lt : (m : ℤ) < u := by omega
    exact cycPartixCount_eq_zero_of_lt hm_lt n

/-- Extension of `skipPartixStarCount` to any interval `Icc a b` with $a \le 0$ and $m \le b$. -/
theorem skipPartixStarCount_eq_sum_Icc (m : ℕ) (t : ℤ) (s : ℕ) (n : ZMod m) {a b : ℤ}
    (ha : a ≤ 0) (hb : (m : ℤ) ≤ b) :
    skipPartixStarCount m t s n =
      ∑ u ∈ (Finset.Icc a b).filter (fun u ↦ u ≡ t [ZMOD s]), modPartixStarCount m u n := by
  rw [skipPartixStarCount_def]
  refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc ha hb)) ?_
  intro u hu hnot
  rw [Finset.mem_filter, Finset.mem_Icc] at hu hnot
  have hnotI : ¬ (0 ≤ u ∧ u ≤ m) := fun h ↦ hnot ⟨h, hu.2⟩
  rcases lt_or_ge u 0 with hu_neg | hu_nonneg
  · exact modPartixStarCount_of_neg m hu_neg n
  · have hm_lt : (m : ℤ) ≤ u := by omega
    exact modPartixStarCount_eq_zero_of_le hm_lt n

private lemma filter_Icc_modEq_singleton {m : ℕ} {t : ℤ} {s : ℕ}
    (hms : m < s) (ht0 : 0 ≤ t) (htm : t ≤ m) :
    (Finset.Icc (0 : ℤ) m).filter (fun u ↦ u ≡ t [ZMOD s]) = {t} := by
  ext u; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hu0, hum⟩, hmod⟩
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    have hspos : (0 : ℤ) < s := by omega
    have hdiff : -(s : ℤ) < t - u ∧ t - u < s := by omega
    have hk0 : k = 0 := by nlinarith
    subst hk0; omega
  · rintro rfl; exact ⟨⟨ht0, htm⟩, Int.ModEq.refl u⟩

/-- When $m < s$ and $0 \le t \le m$, only $u = t$ survives in $\ddot{Q}_{m,t,s}(n)$, so it
equals $Q_{m,t}(n)$. -/
theorem skipPartixCount_eq_cycPartixCount_of_lt {m : ℕ} {t : ℤ} {s : ℕ}
    (hms : m < s) (ht0 : 0 ≤ t) (htm : t ≤ m) (n : ZMod m) :
    skipPartixCount m t s n = cycPartixCount m t n := by
  rw [skipPartixCount_def, filter_Icc_modEq_singleton hms ht0 htm, Finset.sum_singleton]

/-- When $m < s$ and $0 \le t \le m$, only $u = t$ survives in $\ddot{Q}^*_{m,t,s}(n)$, so it
equals $Q^*_{m,t}(n)$. -/
theorem skipPartixStarCount_eq_modPartixStarCount_of_lt {m : ℕ} {t : ℤ} {s : ℕ}
    (hms : m < s) (ht0 : 0 ≤ t) (htm : t ≤ m) (n : ZMod m) :
    skipPartixStarCount m t s n = modPartixStarCount m t n := by
  rw [skipPartixStarCount_def, filter_Icc_modEq_singleton hms ht0 htm, Finset.sum_singleton]

/-- Skip-count convolution identity
$\ddot{Q}_{m,t,s}(n) = \ddot{Q}^*_{m,t-1,s}(n) + \ddot{Q}^*_{m,t,s}(n)$ for $m > 0$. -/
theorem skipPartixCount_eq_add_skipPartixStarCount {m : ℕ} (hm : 0 < m) (t : ℤ) (s : ℕ)
    (n : ZMod m) :
    skipPartixCount m t s n =
      skipPartixStarCount m (t - 1) s n + skipPartixStarCount m t s n := by
  rw [skipPartixCount_def]
  have hconv :
      ∑ u ∈ (Finset.Icc (0 : ℤ) m).filter (fun u ↦ u ≡ t [ZMOD s]), cycPartixCount m u n =
        ∑ u ∈ (Finset.Icc (0 : ℤ) m).filter (fun u ↦ u ≡ t [ZMOD s]),
          (modPartixStarCount m (u - 1) n + modPartixStarCount m u n) :=
    Finset.sum_congr rfl fun u _ ↦ cycPartixCount_eq_add_modPartixStarCount hm u n
  rw [hconv, Finset.sum_add_distrib, ← skipPartixStarCount_def]
  congr 1
  have hshift :
      ∑ u ∈ (Finset.Icc (0 : ℤ) m).filter (fun u ↦ u ≡ t [ZMOD s]),
          modPartixStarCount m (u - 1) n =
        ∑ v ∈ (Finset.Icc (-1 : ℤ) ((m : ℤ) - 1)).filter (fun v ↦ v ≡ t - 1 [ZMOD s]),
          modPartixStarCount m v n := by
    refine Finset.sum_bij (fun u _ ↦ u - 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
    · intro u hu; rw [Finset.mem_filter, Finset.mem_Icc] at hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hu.2.sub_right 1⟩
    · intro v hv; rw [Finset.mem_filter, Finset.mem_Icc] at hv
      refine ⟨v + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      simpa using hv.2.add_right 1
  rw [hshift, skipPartixStarCount_eq_sum_Icc m (t - 1) s n (a := -1) (b := m) (by omega) le_rfl]
  refine Finset.sum_subset
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl (by omega))) ?_
  intro v hv hnot; rw [Finset.mem_filter, Finset.mem_Icc] at hv hnot
  have hnotI : ¬ (-1 ≤ v ∧ v ≤ (m : ℤ) - 1) := fun h ↦ hnot ⟨h, hv.2⟩
  have hvm : v = m := by omega
  subst hvm; exact modPartixStarCount_eq_zero_of_le le_rfl n

/-! ### Non-vacuity sanity checks -/

example : cycPartixCount 4 2 1 = 2 := by decide
example : cycPartixCount 4 2 0 = 1 := by decide
example : modPartixStarCount 4 2 1 = 1 := by
  rw [modPartixStarCount_eq_card_erase_zero (by norm_num)]
  decide
example : intPartixCount 3 2 4 = 1 := by
  have h := intPartixCount_nat_eq_card_powersetCard 3 2 4
  norm_num at h
  rw [h]
  decide
example : intChoose 4 (-1) = 0 := by decide
example : intChoose 4 2 = 6 := by decide
example : skipPartixCount 4 1 2 1 = 2 := by decide

end Papers.arxiv_1906_00366
