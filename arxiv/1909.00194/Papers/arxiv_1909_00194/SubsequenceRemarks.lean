module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagannath Bhanja, Ram Krishna Pandey,
   "Inverse problems for certain subsequence sums in integers", arXiv:1909.00194 (v1),
   https://arxiv.org/abs/1909.00194, DOI: https://doi.org/10.1016/j.disc.2020.112148. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_1909_00194.SubsequenceDirect

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small-Cardinality and Boundary Extremal Classifications for Subsequence Sums

This module formalizes Remark 3.3 and Remark 3.4 of Jagannath Bhanja and Ram Krishna Pandey,
*Inverse problems for certain subsequence sums in integers* (`arXiv:1909.00194v1`), classifying
extremal sequences for restricted subsequence sums when `α ∈ {∑ r_i - 1, ∑ r_i}` or
`k ∈ {2, 3, 4}`:

1. **Boundary thresholds `α = ∑ r_i` and `α = ∑ r_i - 1` (Remark 3.3(i), Remark 3.4(i))**:
   every strictly increasing positive sequence attains `|Σ_{∑ r_i}| = 1` and
   `|Σ_{∑ r_i - 1}| = k + 1`, and every `0`-initial sequence attains `|Σ_{∑ r_i}| = 1` and
   `|Σ_{∑ r_i - 1}| = k`, yielding non-progression extremal sequences for `k ≥ 2` (positive) and
   `k ≥ 3` (`0`-initial).
2. **Two-element and three-element positive families (Remark 3.3(ii)–(iii))**:
   `(a₁, a₂)_{(1, r₂)}` (`0 < a₁ < a₂`) and `(a₁, a₂, a₁ + a₂)_{(1, 1, r₃)}` (`0 < a₁ < a₂`)
   attain the direct lower bound of Theorem 3.1 without being homogeneous progressions when
   `a₂ ≠ 2 * a₁`.
3. **Zero-initial `k = 3` and `k = 4` families (Remark 3.4(ii)–(iii))**:
   `(0, a₁, a₂)_{(r₀, 1, r₂)}` and `(0, a₁, a₂, a₁ + a₂)_{(r₀, 1, 1, r₃)}` (`0 < a₁ < a₂`)
   attain the lower bound of Corollary 3.1 without being homogeneous progressions when
   `a₂ ≠ 2 * a₁`.

All declarations are isolated inside `namespace Papers.arxiv_1909_00194.Multiset`.

## Main declarations

* `Papers.arxiv_1909_00194.Multiset.card_subsumSetGe_ofRepSeq_pred_sum` and
  `Papers.arxiv_1909_00194.Multiset.exists_pos_non_progression_ofRepSeq_pred_sum`:
  boundary extremal classification (Remark 3.3(i)).
* `Papers.arxiv_1909_00194.Multiset.extremal_pair_repSeq_of_pos` and
  `Papers.arxiv_1909_00194.Multiset.extremal_sum_triple_repSeq_of_pos`:
  `k = 2` and `k = 3` positive non-progression extremal families (Remark 3.3(ii)–(iii)).
* `Papers.arxiv_1909_00194.Multiset.card_subsumSetGe_zero_first_pred_sum`,
  `Papers.arxiv_1909_00194.Multiset.exists_zero_first_non_progression_pred_sum`,
  `Papers.arxiv_1909_00194.Multiset.extremal_zero_pair_triple_repSeq`, and
  `Papers.arxiv_1909_00194.Multiset.extremal_zero_sum_quadruple_repSeq`:
  nonnegative `0 ∈ 𝒜` extremal families (Remark 3.4(i)–(iii)).

## Source correspondence

From `main.tex` (`arXiv:1909.00194v1`):

* Remark 3.3: `card_subsumSetGe_ofRepSeq_pred_sum`,
  `exists_pos_non_progression_ofRepSeq_pred_sum`, `extremal_pair_repSeq_of_pos`,
  `extremal_sum_triple_repSeq_of_pos`
* Remark 3.4: `card_subsumSetGe_zero_first_pred_sum`,
  `exists_zero_first_non_progression_pred_sum`, `extremal_zero_pair_triple_repSeq`,
  `extremal_zero_sum_quadruple_repSeq`
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_1909_00194

namespace Multiset

open _root_.Multiset

/-! ### Remark 3.3: Positive small-cardinality and boundary extremal sequences -/

section PositiveRemarks

/-- **Remark 3.3(i)**: For any strictly increasing positive tuple `a : Fin k → ℤ` and positive
multiplicities `r : Fin k → ℕ` (`1 ≤ k`), `#(subsumSetGe (∑ i, r i) (ofRepSeq r a)) = 1` and
`#(subsumSetGe ((∑ i, r i) - 1) (ofRepSeq r a)) = k + 1`, attaining the lower bound of
Theorem 3.1 at `α = ∑ r_i - 1, m = k`. -/
theorem card_subsumSetGe_ofRepSeq_pred_sum {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) {a : Fin k → ℤ} (hpos : ∀ i, 0 < a i)
    (hmono : StrictMono a) :
    #(subsumSetGe (∑ i, r i) (ofRepSeq r a)) = 1 ∧
      #(subsumSetGe ((∑ i, r i) - 1) (ofRepSeq r a)) = k + 1 ∧
      (#(subsumSetGe ((∑ i, r i) - 1) (ofRepSeq r a)) : ℤ) =
        (∑ i : Fin k, ((i : ℤ) + 1) * (r i : ℤ)) -
          (∑ i : Fin k with Fin.val i < k, ((i : ℤ) + 1) * (r i : ℤ)) +
          (k : ℤ) * ((∑ i : Fin k with Fin.val i < k, (r i : ℤ)) -
            (((∑ i, r i) - 1 : ℕ) : ℤ)) + 1 := by
  have hsum_pos : 1 ≤ ∑ i : Fin k, r i := by
    calc 1 ≤ k := hk
      _ = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, r i := Finset.sum_le_sum fun i _ ↦ hr i
  have htop : #(subsumSetGe (∑ i, r i) (ofRepSeq r a)) = 1 := card_subsumSetGe_ofRepSeq_sum r a
  have hpred : #(subsumSetGe ((∑ i, r i) - 1) (ofRepSeq r a)) = k + 1 :=
    card_subsumSetGe_ofRepSeq_sum_sub_one hpos hmono hr
  refine ⟨htop, hpred, ?_⟩
  have hflt : (Finset.univ.filter fun i : Fin k ↦ Fin.val i < k) = Finset.univ := by ext i; simp
  have hsub1 : (((∑ i, r i) - 1 : ℕ) : ℤ) = (∑ i, (r i : ℤ)) - 1 := by
    rw [Nat.cast_sub hsum_pos]; push_cast; rfl
  rw [hpred, hflt, hsub1]
  push_cast
  ring

/-- Non-progression witness (`2 ≤ k`) for Remark 3.3(i) at `α = ∑ r_i` and `α = ∑ r_i - 1`. -/
theorem exists_pos_non_progression_ofRepSeq_pred_sum {k : ℕ} (hk : 2 ≤ k) :
    ∃ (r : Fin k → ℕ) (a : Fin k → ℤ),
      (∀ i, 1 ≤ r i) ∧ (∀ i, 0 < a i) ∧ StrictMono a ∧
      #(subsumSetGe (∑ i, r i) (ofRepSeq r a)) = 1 ∧
      #(subsumSetGe ((∑ i, r i) - 1) (ofRepSeq r a)) = k + 1 ∧
      ∀ d : ℤ, ofRepSeq r a ≠ (posIntervalRepSeq r).map (d * ·) := by
  let r : Fin k → ℕ := fun _ ↦ 1
  let a : Fin k → ℤ := fun i ↦ if (i : ℕ) + 1 = k then (k : ℤ) + 1 else (i : ℤ) + 1
  have hr : ∀ i, 1 ≤ r i := fun _ ↦ le_rfl
  have hpos : ∀ i, 0 < a i := fun i ↦ by dsimp [a]; split_ifs <;> omega
  have hmono : StrictMono a := fun i j hij ↦ by
    have hi := i.isLt; have hj := j.isLt
    dsimp [a]; split_ifs <;> omega
  obtain ⟨htop, hpred, -⟩ := card_subsumSetGe_ofRepSeq_pred_sum (by omega) hr hpos hmono
  refine ⟨r, a, hr, hpos, hmono, htop, hpred, fun d hd ↦ ?_⟩
  have h1 : (1 : ℤ) ∈ ofRepSeq r a := by
    rw [mem_ofRepSeq_iff]
    refine ⟨⟨0, by omega⟩, by simp [r], ?_⟩
    dsimp [a]; split_ifs <;> omega
  rw [hd, posIntervalRepSeq_def, Multiset.mem_map] at h1
  obtain ⟨y, hy, hdy⟩ := h1
  rw [mem_ofRepSeq_iff] at hy
  obtain ⟨i, -, rfl⟩ := hy
  have hi_pos : (0 : ℤ) < (i : ℤ) + 1 := by omega
  have hd1 : d = 1 := by nlinarith
  subst hd1
  have hk1 : ((k : ℤ) + 1) ∈ ofRepSeq r a := by
    rw [mem_ofRepSeq_iff]
    exact ⟨⟨k - 1, by omega⟩, by simp [r], by dsimp [a]; split_ifs <;> omega⟩
  rw [hd, posIntervalRepSeq_def, Multiset.mem_map] at hk1
  obtain ⟨z, hz, h1z⟩ := hk1
  rw [mem_ofRepSeq_iff] at hz
  obtain ⟨j, -, rfl⟩ := hz
  have := j.isLt
  omega

/-- **Remark 3.3(ii)** (`r₁ = 1` family): for `0 < a₁ < a₂` and `1 ≤ r₂`, the sequence
`𝒜 = (a₁, a₂)_{(1, r₂)}` attains the Theorem 3.1 lower bound for every `0 ≤ α ≤ r₂`, and is
not `(posIntervalRepSeq ![1, r₂]).map (d * ·)` whenever `a₂ ≠ 2 * a₁`. -/
theorem extremal_pair_repSeq_of_pos {r₂ : ℕ} (hr₂ : 1 ≤ r₂) {a₁ a₂ : ℤ}
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) :
    let r : Fin 2 → ℕ := ![1, r₂]
    let a : Fin 2 → ℤ := ![a₁, a₂]
    #(subsumSetGe (1 + r₂) (ofRepSeq r a)) = 1 ∧
      (∀ α m : ℕ, α ≤ r₂ → 1 ≤ m → m ≤ 2 →
        (∑ i : Fin 2 with Fin.val i + 1 < m, r i) ≤ α →
        α < (∑ i : Fin 2 with Fin.val i < m, r i) →
        (#(subsumSetGe α (ofRepSeq r a)) : ℤ) =
          (∑ i : Fin 2, ((i : ℤ) + 1) * (r i : ℤ)) -
            (∑ i : Fin 2 with Fin.val i < m, ((i : ℤ) + 1) * (r i : ℤ)) +
            (m : ℤ) * ((∑ i : Fin 2 with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1) ∧
      (a₂ ≠ 2 * a₁ → ∀ d : ℤ, ofRepSeq r a ≠ (posIntervalRepSeq r).map (d * ·)) := by
  intro r a
  have hr : ∀ i, 1 ≤ r i := fun i ↦ by fin_cases i <;> simp [r, hr₂]
  have hpos : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> simp [a, ha₁, ha₁.trans ha₁₂]
  have hmono : StrictMono a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have hsum_r : ∑ i : Fin 2, r i = 1 + r₂ := by simp [Fin.sum_univ_two, r]
  refine ⟨hsum_r ▸ card_subsumSetGe_ofRepSeq_sum r a, fun α m hα hm1 hmk hlo hhi ↦ ?_,
    fun hne d hd ↦ ?_⟩
  · have hdir := le_card_subsumSetGe_of_pos_of_mem_interval hpos hmono hr hm1 hmk hlo hhi
    have hcompl_card : #(subsumSetCompl α (ofRepSeq r a)) = #(subsumSetGe α (ofRepSeq r a)) :=
      (card_subsumSetGe_eq_card_subsumSetCompl _ _).symm
    have hle_eq : subsumSetCompl α (ofRepSeq r a) = subsumSetLe (1 + r₂ - α) (ofRepSeq r a) := by
      rw [subsumSetCompl_eq_subsumSetLe (by rw [card_ofRepSeq, hsum_r]; omega), card_ofRepSeq,
        hsum_r]
    let β := 1 + r₂ - α
    have hsub : subsumSetLe β (ofRepSeq r a) ⊆
        Finset.image (fun p : Fin 2 × Fin (β + 1) ↦ (p.1 : ℤ) * a₁ + (p.2 : ℤ) * a₂)
          Finset.univ := by
      intro x hx
      obtain ⟨T, hT, hTc, rfl⟩ := mem_subsumSetLe_iff.mp hx
      have hTeq := eq_ofRepSeq_count_of_le hmono.injective hT
      have hc0 : T.count (a 0) ≤ 1 := by
        simpa [r] using (le_iff_count.mp hT (a 0)).trans
          (count_ofRepSeq_of_injective hmono.injective 0).le
      have hcard_eq : T.count (a 0) + T.count (a 1) = T.card := by
        have hc := congr_arg Multiset.card hTeq
        rw [card_ofRepSeq, Fin.sum_univ_two] at hc
        exact hc.symm
      have hsum_eq : T.sum = (T.count (a 0) : ℤ) * a₁ + (T.count (a 1) : ℤ) * a₂ := by
        have hs := congr_arg Multiset.sum hTeq
        rw [sum_ofRepSeq, Fin.sum_univ_two] at hs
        simpa [a] using hs
      refine Finset.mem_image.mpr ⟨(⟨T.count (a 0), by omega⟩, ⟨T.count (a 1), by omega⟩),
        Finset.mem_univ _, hsum_eq.symm⟩
    let β := 1 + r₂ - α
    have hupp_card : #(subsumSetGe α (ofRepSeq r a)) ≤
        if α = 0 then 2 * (r₂ + 1) else 2 * β + 1 := by
      rw [← hcompl_card, hle_eq]
      split_ifs with hα0
      · have hsub0 : subsumSetLe β (ofRepSeq r a) ⊆
            Finset.image (fun p : Fin 2 × Fin (r₂ + 1) ↦ (p.1 : ℤ) * a₁ + (p.2 : ℤ) * a₂)
              Finset.univ := by
          intro x hx
          obtain ⟨T, hT, -, rfl⟩ := mem_subsumSetLe_iff.mp hx
          have hTeq := eq_ofRepSeq_count_of_le hmono.injective hT
          have hc0 : T.count (a 0) ≤ 1 := by
            simpa [r] using (le_iff_count.mp hT (a 0)).trans
              (count_ofRepSeq_of_injective hmono.injective 0).le
          have hc1 : T.count (a 1) ≤ r₂ := by
            simpa [r] using (le_iff_count.mp hT (a 1)).trans
              (count_ofRepSeq_of_injective hmono.injective 1).le
          have hsum_eq : T.sum = (T.count (a 0) : ℤ) * a₁ + (T.count (a 1) : ℤ) * a₂ := by
            have hs := congr_arg Multiset.sum hTeq
            rw [sum_ofRepSeq, Fin.sum_univ_two] at hs
            simpa [a] using hs
          refine Finset.mem_image.mpr ⟨(⟨T.count (a 0), by omega⟩, ⟨T.count (a 1), by omega⟩),
            Finset.mem_univ _, hsum_eq.symm⟩
        exact (Finset.card_le_card hsub0).trans ((Finset.card_image_le).trans_eq (by simp))
      · have hβ_pos : 1 ≤ β := by dsimp only [β]; omega
        let S0 := Finset.image (fun c : Fin (β + 1) ↦ (c : ℤ) * a₂) Finset.univ
        let S1 := Finset.image (fun c : Fin β ↦ a₁ + (c : ℤ) * a₂) Finset.univ
        have hsub1 : subsumSetLe β (ofRepSeq r a) ⊆ S0 ∪ S1 := by
          intro x hx
          obtain ⟨T, hT, hTc, rfl⟩ := mem_subsumSetLe_iff.mp hx
          have hTeq := eq_ofRepSeq_count_of_le hmono.injective hT
          have hc0 : T.count (a 0) ≤ 1 := by
            simpa [r] using (le_iff_count.mp hT (a 0)).trans
              (count_ofRepSeq_of_injective hmono.injective 0).le
          have hcard_eq : T.count (a 0) + T.count (a 1) = T.card := by
            have hc := congr_arg Multiset.card hTeq
            rw [card_ofRepSeq, Fin.sum_univ_two] at hc
            exact hc.symm
          have hsum_eq : T.sum = (T.count (a 0) : ℤ) * a₁ + (T.count (a 1) : ℤ) * a₂ := by
            have hs := congr_arg Multiset.sum hTeq
            rw [sum_ofRepSeq, Fin.sum_univ_two] at hs
            simpa [a] using hs
          rw [Finset.mem_union]
          rcases (by omega : T.count (a 0) = 0 ∨ T.count (a 0) = 1) with h0 | h0
          · left
            refine Finset.mem_image.mpr ⟨⟨T.count (a 1), by omega⟩, Finset.mem_univ _, ?_⟩
            simp [hsum_eq, h0]
          · right
            refine Finset.mem_image.mpr ⟨⟨T.count (a 1), by omega⟩, Finset.mem_univ _, ?_⟩
            simp [hsum_eq, h0]
        calc #(subsumSetLe β (ofRepSeq r a))
            ≤ #(S0 ∪ S1) := Finset.card_le_card hsub1
          _ ≤ #S0 + #S1 := Finset.card_union_le _ _
          _ ≤ (β + 1) + β :=
              Nat.add_le_add ((Finset.card_image_le).trans_eq (by simp))
                ((Finset.card_image_le).trans_eq (by simp))
          _ = 2 * β + 1 := by omega
    rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · have hf1 : (Finset.univ.filter fun i : Fin 2 ↦ Fin.val i < 1) = {0} := by
        ext i; fin_cases i <;> simp
      have hα0 : α = 0 := by
        rw [hf1, Finset.sum_singleton] at hhi
        change α < 1 at hhi
        omega
      subst hα0
      simp only [↓reduceIte] at hupp_card
      have hupp_int : (#(subsumSetGe 0 (ofRepSeq r a)) : ℤ) ≤ 2 * ((r₂ : ℤ) + 1) := by
        exact_mod_cast hupp_card
      rw [hf1, Finset.sum_singleton, Finset.sum_singleton, Fin.sum_univ_two] at hdir ⊢
      change (0 + 1) * (1 : ℤ) + (1 + 1) * (r₂ : ℤ) - (0 + 1) * (1 : ℤ) +
        (1 : ℤ) * ((1 : ℤ) - (0 : ℤ)) + 1 ≤ (#(subsumSetGe 0 (ofRepSeq r a)) : ℤ) at hdir
      change (#(subsumSetGe 0 (ofRepSeq r a)) : ℤ) =
        (0 + 1) * (1 : ℤ) + (1 + 1) * (r₂ : ℤ) - (0 + 1) * (1 : ℤ) +
          (1 : ℤ) * ((1 : ℤ) - (0 : ℤ)) + 1
      omega
    · have hf2 : (Finset.univ.filter fun i : Fin 2 ↦ Fin.val i < 2) = Finset.univ := by
        ext i; fin_cases i <;> simp
      have hα_ne : α ≠ 0 := by
        have hf1 : (Finset.univ.filter fun i : Fin 2 ↦ Fin.val i + 1 < 2) = {0} := by
          ext i; fin_cases i <;> simp
        rw [hf1, Finset.sum_singleton] at hlo
        change 1 ≤ α at hlo
        omega
      simp only [hα_ne, ↓reduceIte] at hupp_card
      have hupp_int : (#(subsumSetGe α (ofRepSeq r a)) : ℤ) ≤ 2 * (β : ℤ) + 1 := by
        exact_mod_cast hupp_card
      have hβ_cast : (β : ℤ) = 1 + (r₂ : ℤ) - (α : ℤ) := by dsimp only [β]; omega
      rw [hβ_cast] at hupp_int
      rw [hf2, Fin.sum_univ_two, Fin.sum_univ_two] at hdir ⊢
      change (0 + 1) * (1 : ℤ) + (1 + 1) * (r₂ : ℤ) -
        ((0 + 1) * (1 : ℤ) + (1 + 1) * (r₂ : ℤ)) +
        (2 : ℤ) * ((1 : ℤ) + (r₂ : ℤ) - (α : ℤ)) + 1 ≤
        (#(subsumSetGe α (ofRepSeq r a)) : ℤ) at hdir
      change (#(subsumSetGe α (ofRepSeq r a)) : ℤ) =
        (0 + 1) * (1 : ℤ) + (1 + 1) * (r₂ : ℤ) -
          ((0 + 1) * (1 : ℤ) + (1 + 1) * (r₂ : ℤ)) +
          (2 : ℤ) * ((1 : ℤ) + (r₂ : ℤ) - (α : ℤ)) + 1
      omega
  · have hd_pos : 0 < d := by
      have ha₁_mem : a₁ ∈ ofRepSeq r a := by
        rw [mem_ofRepSeq_iff]; exact ⟨0, by simp [r], rfl⟩
      rw [hd, posIntervalRepSeq_def, Multiset.mem_map] at ha₁_mem
      obtain ⟨y, hy, hdy⟩ := ha₁_mem
      rw [mem_ofRepSeq_iff] at hy
      obtain ⟨i, -, rfl⟩ := hy
      nlinarith
    have hcoeff := (ofRepSeq_eq_map_mul_posIntervalRepSeq_iff hmono hr hd_pos).mp hd
    have h0 : a 0 = d * ((0 : Fin 2) + 1) := hcoeff 0
    have h1 : a 1 = d * ((1 : Fin 2) + 1) := hcoeff 1
    change a₁ = d * (0 + 1) at h0
    change a₂ = d * (1 + 1) at h1
    omega

/-- **Remark 3.3(iii)** (`r₁ = r₂ = 1` family): for `0 < a₁ < a₂` and `1 ≤ r₃`, the sequence
`𝒜 = (a₁, a₂, a₁ + a₂)_{(1, 1, r₃)}` attains the Theorem 3.1 lower bound for every
`0 ≤ α ≤ r₃ + 1`, and is not `(posIntervalRepSeq ![1, 1, r₃]).map (d * ·)` whenever
`a₂ ≠ 2 * a₁`. -/
theorem extremal_sum_triple_repSeq_of_pos {r₃ : ℕ} (hr₃ : 1 ≤ r₃) {a₁ a₂ : ℤ}
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) :
    let r : Fin 3 → ℕ := ![1, 1, r₃]
    let a : Fin 3 → ℤ := ![a₁, a₂, a₁ + a₂]
    (∀ α m : ℕ, α ≤ r₃ + 1 → 1 ≤ m → m ≤ 3 →
      (∑ i : Fin 3 with Fin.val i + 1 < m, r i) ≤ α →
      α < (∑ i : Fin 3 with Fin.val i < m, r i) →
      (#(subsumSetGe α (ofRepSeq r a)) : ℤ) =
        (∑ i : Fin 3, ((i : ℤ) + 1) * (r i : ℤ)) -
          (∑ i : Fin 3 with Fin.val i < m, ((i : ℤ) + 1) * (r i : ℤ)) +
          (m : ℤ) * ((∑ i : Fin 3 with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1) ∧
      (a₂ ≠ 2 * a₁ → ∀ d : ℤ, ofRepSeq r a ≠ (posIntervalRepSeq r).map (d * ·)) := by
  intro r a
  have hr : ∀ i, 1 ≤ r i := fun i ↦ by fin_cases i <;> simp [r, hr₃]
  have hpos : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> simp [a, ha₁, ha₁.trans ha₁₂, add_pos]
  have hmono : StrictMono a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a]; linarith
  have hsum_r : ∑ i : Fin 3, r i = 2 + r₃ := by simp [Fin.sum_univ_three, r]
  have hc0_le : ∀ T ≤ ofRepSeq r a, T.count (a 0) ≤ 1 := fun T hT ↦ by
    simpa [r] using (le_iff_count.mp hT (a 0)).trans
      (count_ofRepSeq_of_injective hmono.injective 0).le
  have hc1_le : ∀ T ≤ ofRepSeq r a, T.count (a 1) ≤ 1 := fun T hT ↦ by
    simpa [r] using (le_iff_count.mp hT (a 1)).trans
      (count_ofRepSeq_of_injective hmono.injective 1).le
  have hc2_le : ∀ T ≤ ofRepSeq r a, T.count (a 2) ≤ r₃ := fun T hT ↦ by
    simpa [r] using (le_iff_count.mp hT (a 2)).trans
      (count_ofRepSeq_of_injective hmono.injective 2).le
  have hdecomp : ∀ T ≤ ofRepSeq r a,
      T.count (a 0) + T.count (a 1) + T.count (a 2) = T.card ∧
        T.sum = (T.count (a 0) : ℤ) * a₁ + (T.count (a 1) : ℤ) * a₂ +
          (T.count (a 2) : ℤ) * (a₁ + a₂) := by
    intro T hT
    have hTeq := eq_ofRepSeq_count_of_le hmono.injective hT
    have hc := congr_arg Multiset.card hTeq
    rw [card_ofRepSeq, Fin.sum_univ_three] at hc
    have hs := congr_arg Multiset.sum hTeq
    rw [sum_ofRepSeq, Fin.sum_univ_three] at hs
    exact ⟨by omega, by simpa [a] using hs⟩
  have h_one : (#(subsumSetGe 1 (ofRepSeq r a)) : ℤ) = 3 * (r₃ : ℤ) + 3 := by
    have hf2 : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i < 2) = {0, 1} := by
      ext i; fin_cases i <;> simp
    have hf1 : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i + 1 < 2) = {0} := by
      ext i; fin_cases i <;> simp
    have hlo1 : (∑ i : Fin 3 with Fin.val i + 1 < 2, r i) ≤ 1 := by
      rw [hf1, Finset.sum_singleton]; simp [r]
    have hhi1 : 1 < ∑ i : Fin 3 with Fin.val i < 2, r i := by
      rw [hf2, Finset.sum_pair (by decide)]; simp [r]
    have hdir1 := le_card_subsumSetGe_of_pos_of_mem_interval (α := 1) (m := 2)
      hpos hmono hr (by decide) (by decide) hlo1 hhi1
    rw [hf2, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Fin.sum_univ_three] at hdir1
    change (0 + 1) * (1 : ℤ) + (1 + 1) * (1 : ℤ) + (2 + 1) * (r₃ : ℤ) -
      ((0 + 1) * (1 : ℤ) + (1 + 1) * (1 : ℤ)) +
      (2 : ℤ) * ((1 : ℤ) + (1 : ℤ) - (1 : ℤ)) + 1 ≤
      (#(subsumSetGe 1 (ofRepSeq r a)) : ℤ) at hdir1
    have hcompl1 : #(subsumSetCompl 1 (ofRepSeq r a)) = #(subsumSetGe 1 (ofRepSeq r a)) :=
      (card_subsumSetGe_eq_card_subsumSetCompl _ _).symm
    have hle1 : subsumSetCompl 1 (ofRepSeq r a) = subsumSetLe (r₃ + 1) (ofRepSeq r a) := by
      rw [subsumSetCompl_eq_subsumSetLe (by rw [card_ofRepSeq, hsum_r]; omega), card_ofRepSeq,
        hsum_r, show 2 + r₃ - 1 = r₃ + 1 by omega]
    let S0 := Finset.image (fun c : Fin (r₃ + 1) ↦ (c : ℤ) * (a₁ + a₂)) Finset.univ
    let S1 := Finset.image (fun c : Fin (r₃ + 1) ↦ a₁ + (c : ℤ) * (a₁ + a₂)) Finset.univ
    let S2 := Finset.image (fun c : Fin (r₃ + 1) ↦ a₂ + (c : ℤ) * (a₁ + a₂)) Finset.univ
    have hsub1 : subsumSetLe (r₃ + 1) (ofRepSeq r a) ⊆ S0 ∪ S1 ∪ S2 := by
      intro x hx
      obtain ⟨T, hT, hTc, rfl⟩ := mem_subsumSetLe_iff.mp hx
      have hc0 := hc0_le T hT
      have hc1 := hc1_le T hT
      have hc2 := hc2_le T hT
      obtain ⟨hcard_eq, hsum_eq⟩ := hdecomp T hT
      simp only [Finset.mem_union]
      rcases (by omega : T.count (a 0) = 0 ∨ T.count (a 0) = 1) with h0 | h0 <;>
        rcases (by omega : T.count (a 1) = 0 ∨ T.count (a 1) = 1) with h1 | h1
      · left; left
        refine Finset.mem_image.mpr ⟨⟨T.count (a 2), by omega⟩, Finset.mem_univ _, ?_⟩
        simp [hsum_eq, h0, h1]
      · right
        refine Finset.mem_image.mpr ⟨⟨T.count (a 2), by omega⟩, Finset.mem_univ _, ?_⟩
        simp [hsum_eq, h0, h1]
      · left; right
        refine Finset.mem_image.mpr ⟨⟨T.count (a 2), by omega⟩, Finset.mem_univ _, ?_⟩
        simp [hsum_eq, h0, h1]
      · left; left
        refine Finset.mem_image.mpr ⟨⟨T.count (a 2) + 1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp [hsum_eq, h0, h1]; ring
    have hupp1 : #(subsumSetGe 1 (ofRepSeq r a)) ≤ 3 * r₃ + 3 := by
      rw [← hcompl1, hle1]
      calc #(subsumSetLe (r₃ + 1) (ofRepSeq r a))
          ≤ #(S0 ∪ S1 ∪ S2) := Finset.card_le_card hsub1
        _ ≤ #(S0 ∪ S1) + #S2 := Finset.card_union_le _ _
        _ ≤ #S0 + #S1 + #S2 := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (r₃ + 1) + (r₃ + 1) + (r₃ + 1) :=
            Nat.add_le_add
              (Nat.add_le_add ((Finset.card_image_le).trans_eq (by simp))
                ((Finset.card_image_le).trans_eq (by simp)))
              ((Finset.card_image_le).trans_eq (by simp))
        _ = 3 * r₃ + 3 := by omega
    have hupp1_int : (#(subsumSetGe 1 (ofRepSeq r a)) : ℤ) ≤ 3 * (r₃ : ℤ) + 3 := by
      exact_mod_cast hupp1
    omega
  refine ⟨fun α m hα_le hm1 hmk hlo hhi ↦ ?_, fun hne d hd ↦ ?_⟩
  · have hdir := le_card_subsumSetGe_of_pos_of_mem_interval hpos hmono hr hm1 hmk hlo hhi
    have hcompl_card : #(subsumSetCompl α (ofRepSeq r a)) = #(subsumSetGe α (ofRepSeq r a)) :=
      (card_subsumSetGe_eq_card_subsumSetCompl _ _).symm
    have hle_eq : subsumSetCompl α (ofRepSeq r a) = subsumSetLe (2 + r₃ - α) (ofRepSeq r a) := by
      rw [subsumSetCompl_eq_subsumSetLe (by rw [card_ofRepSeq, hsum_r]; omega), card_ofRepSeq,
        hsum_r]
    let β := 2 + r₃ - α
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl
    · have hf1 : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i < 1) = {0} := by
        ext i; fin_cases i <;> simp
      rw [hf1, Finset.sum_singleton] at hhi
      change α < 1 at hhi
      have hα0_eq : α = 0 := by omega
      subst hα0_eq
      have hins : subsumSetGe 0 (ofRepSeq r a) = insert 0 (subsumSetGe 1 (ofRepSeq r a)) := by
        ext x
        simp only [mem_subsumSetGe_iff, Nat.zero_le, true_and, Finset.mem_insert]
        refine ⟨?_, ?_⟩
        · rintro ⟨T, hT, rfl⟩
          rcases (by omega : T.card = 0 ∨ 1 ≤ T.card) with hTc | hTc
          · rw [Multiset.card_eq_zero.mp hTc]; exact Or.inl rfl
          · exact Or.inr ⟨T, hT, hTc, rfl⟩
        · rintro (rfl | ⟨T, hT, -, rfl⟩)
          · exact ⟨0, zero_le _, rfl⟩
          · exact ⟨T, hT, rfl⟩
      have h0_notMem : (0 : ℤ) ∉ subsumSetGe 1 (ofRepSeq r a) := by
        intro h0
        obtain ⟨T, hT, hTc, hsum0⟩ := mem_subsumSetGe_iff.mp h0
        obtain ⟨y, hyT⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < T.card)
        have hpos_T : ∀ x ∈ T, 0 < x := by
          intro x hx
          obtain ⟨i, -, rfl⟩ := mem_ofRepSeq_iff.mp (Multiset.mem_of_le hT hx)
          exact hpos i
        obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hyT
        have hy_pos : 0 < y := hpos_T y (Multiset.mem_cons_self y s)
        have hs_nn : 0 ≤ s.sum :=
          Multiset.sum_nonneg fun x hx ↦ (hpos_T x (Multiset.mem_cons_of_mem hx)).le
        rw [Multiset.sum_cons] at hsum0
        omega
      have hcard0 : (#(subsumSetGe 0 (ofRepSeq r a)) : ℤ) = 3 * (r₃ : ℤ) + 4 := by
        have hc : #(subsumSetGe 0 (ofRepSeq r a)) = #(subsumSetGe 1 (ofRepSeq r a)) + 1 := by
          rw [hins, Finset.card_insert_of_notMem h0_notMem]
        have hcZ : (#(subsumSetGe 0 (ofRepSeq r a)) : ℤ) =
            (#(subsumSetGe 1 (ofRepSeq r a)) : ℤ) + 1 := by exact_mod_cast hc
        omega
      rw [hf1, Finset.sum_singleton, Finset.sum_singleton, Fin.sum_univ_three]
      change (#(subsumSetGe 0 (ofRepSeq r a)) : ℤ) =
        (0 + 1) * (1 : ℤ) + (1 + 1) * (1 : ℤ) + (2 + 1) * (r₃ : ℤ) -
          (0 + 1) * (1 : ℤ) + (1 : ℤ) * ((1 : ℤ) - (0 : ℤ)) + 1
      omega
    · have hf2 : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i < 2) = {0, 1} := by
        ext i; fin_cases i <;> simp
      have hf1 : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i + 1 < 2) = {0} := by
        ext i; fin_cases i <;> simp
      rw [hf1, Finset.sum_singleton] at hlo
      rw [hf2, Finset.sum_pair (by decide)] at hhi
      change 1 ≤ α at hlo
      change α < 1 + 1 at hhi
      have hα1_eq : α = 1 := by omega
      subst hα1_eq
      rw [hf2, Finset.sum_pair (by decide), Finset.sum_pair (by decide), Fin.sum_univ_three]
      change (#(subsumSetGe 1 (ofRepSeq r a)) : ℤ) =
        (0 + 1) * (1 : ℤ) + (1 + 1) * (1 : ℤ) + (2 + 1) * (r₃ : ℤ) -
          ((0 + 1) * (1 : ℤ) + (1 + 1) * (1 : ℤ)) +
          (2 : ℤ) * ((1 : ℤ) + (1 : ℤ) - (1 : ℤ)) + 1
      omega
    · have hf3 : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i < 3) = Finset.univ := by
        ext i; fin_cases i <;> simp
      have hf2 : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i + 1 < 3) = {0, 1} := by
        ext i; fin_cases i <;> simp
      rw [hf2, Finset.sum_pair (by decide)] at hlo
      change 1 + 1 ≤ α at hlo
      have hβ_pos : 1 ≤ β := by dsimp only [β]; omega
      let S0 := Finset.image (fun c : Fin (β + 1) ↦ (c : ℤ) * (a₁ + a₂)) Finset.univ
      let S1 := Finset.image (fun c : Fin β ↦ a₁ + (c : ℤ) * (a₁ + a₂)) Finset.univ
      let S2 := Finset.image (fun c : Fin β ↦ a₂ + (c : ℤ) * (a₁ + a₂)) Finset.univ
      have hsub : subsumSetLe β (ofRepSeq r a) ⊆ S0 ∪ S1 ∪ S2 := by
        intro x hx
        obtain ⟨T, hT, hTc, rfl⟩ := mem_subsumSetLe_iff.mp hx
        have hc0 := hc0_le T hT
        have hc1 := hc1_le T hT
        obtain ⟨hcard_eq, hsum_eq⟩ := hdecomp T hT
        simp only [Finset.mem_union]
        rcases (by omega : T.count (a 0) = 0 ∨ T.count (a 0) = 1) with h0 | h0 <;>
          rcases (by omega : T.count (a 1) = 0 ∨ T.count (a 1) = 1) with h1 | h1
        · left; left
          refine Finset.mem_image.mpr ⟨⟨T.count (a 2), by omega⟩, Finset.mem_univ _, ?_⟩
          simp [hsum_eq, h0, h1]
        · right
          refine Finset.mem_image.mpr ⟨⟨T.count (a 2), by omega⟩, Finset.mem_univ _, ?_⟩
          simp [hsum_eq, h0, h1]
        · left; right
          refine Finset.mem_image.mpr ⟨⟨T.count (a 2), by omega⟩, Finset.mem_univ _, ?_⟩
          simp [hsum_eq, h0, h1]
        · left; left
          refine Finset.mem_image.mpr ⟨⟨T.count (a 2) + 1, by omega⟩, Finset.mem_univ _, ?_⟩
          simp [hsum_eq, h0, h1]; ring
      have hupp : #(subsumSetGe α (ofRepSeq r a)) ≤ 3 * β + 1 := by
        rw [← hcompl_card, hle_eq]
        calc #(subsumSetLe β (ofRepSeq r a))
            ≤ #(S0 ∪ S1 ∪ S2) := Finset.card_le_card hsub
          _ ≤ #(S0 ∪ S1) + #S2 := Finset.card_union_le _ _
          _ ≤ #S0 + #S1 + #S2 := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ (β + 1) + β + β :=
              Nat.add_le_add
                (Nat.add_le_add ((Finset.card_image_le).trans_eq (by simp))
                  ((Finset.card_image_le).trans_eq (by simp)))
                ((Finset.card_image_le).trans_eq (by simp))
          _ = 3 * β + 1 := by omega
      have hupp_int : (#(subsumSetGe α (ofRepSeq r a)) : ℤ) ≤ 3 * (β : ℤ) + 1 := by
        exact_mod_cast hupp
      have hβ_cast : (β : ℤ) = 2 + (r₃ : ℤ) - (α : ℤ) := by dsimp only [β]; omega
      rw [hβ_cast] at hupp_int
      rw [hf3, Fin.sum_univ_three, Fin.sum_univ_three] at hdir ⊢
      change (0 + 1) * (1 : ℤ) + (1 + 1) * (1 : ℤ) + (2 + 1) * (r₃ : ℤ) -
        ((0 + 1) * (1 : ℤ) + (1 + 1) * (1 : ℤ) + (2 + 1) * (r₃ : ℤ)) +
        (3 : ℤ) * ((1 : ℤ) + (1 : ℤ) + (r₃ : ℤ) - (α : ℤ)) + 1 ≤
        (#(subsumSetGe α (ofRepSeq r a)) : ℤ) at hdir
      change (#(subsumSetGe α (ofRepSeq r a)) : ℤ) =
        (0 + 1) * (1 : ℤ) + (1 + 1) * (1 : ℤ) + (2 + 1) * (r₃ : ℤ) -
          ((0 + 1) * (1 : ℤ) + (1 + 1) * (1 : ℤ) + (2 + 1) * (r₃ : ℤ)) +
          (3 : ℤ) * ((1 : ℤ) + (1 : ℤ) + (r₃ : ℤ) - (α : ℤ)) + 1
      omega
  · have hd_pos : 0 < d := by
      have ha₁_mem : a₁ ∈ ofRepSeq r a := by
        rw [mem_ofRepSeq_iff]; exact ⟨0, by simp [r], rfl⟩
      rw [hd, posIntervalRepSeq_def, Multiset.mem_map] at ha₁_mem
      obtain ⟨y, hy, hdy⟩ := ha₁_mem
      rw [mem_ofRepSeq_iff] at hy
      obtain ⟨i, -, rfl⟩ := hy
      nlinarith
    have hcoeff := (ofRepSeq_eq_map_mul_posIntervalRepSeq_iff hmono hr hd_pos).mp hd
    have h0 : a 0 = d * ((0 : Fin 3) + 1) := hcoeff 0
    have h1 : a 1 = d * ((1 : Fin 3) + 1) := hcoeff 1
    change a₁ = d * (0 + 1) at h0
    change a₂ = d * (1 + 1) at h1
    omega

end PositiveRemarks

/-! ### Remark 3.4: Nonnegative `0 ∈ 𝒜` small-cardinality and boundary extremal sequences -/

section NonnegRemarks

/-- **Remark 3.4(i)**: For any strictly increasing nonnegative tuple `a : Fin k → ℤ` with
`a 0 = 0` (`2 ≤ k`) and positive multiplicities `r : Fin k → ℕ`,
`#(subsumSetGe (∑ i, r i) (ofRepSeq r a)) = 1` and
`#(subsumSetGe ((∑ i, r i) - 1) (ofRepSeq r a)) = k`. -/
theorem card_subsumSetGe_zero_first_pred_sum {k : ℕ} (hk : 2 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) {a : Fin k → ℤ}
    (ha0 : a ⟨0, by omega⟩ = 0) (hmono : StrictMono a) :
    #(subsumSetGe (∑ i, r i) (ofRepSeq r a)) = 1 ∧
      #(subsumSetGe ((∑ i, r i) - 1) (ofRepSeq r a)) = k := by
  refine ⟨card_subsumSetGe_ofRepSeq_sum r a, ?_⟩
  let r' : Fin (k - 1) → ℕ := fun j ↦ r ⟨(j : ℕ) + 1, by omega⟩
  let a' : Fin (k - 1) → ℤ := fun j ↦ a ⟨(j : ℕ) + 1, by omega⟩
  have hr' : ∀ j, 1 ≤ r' j := fun j ↦ hr _
  have ha'_pos : ∀ j, 0 < a' j := fun j ↦ ha0 ▸ hmono (Fin.mk_lt_mk.mpr (by omega))
  have ha'_mono : StrictMono a' := fun _ _ hij ↦ hmono (Nat.add_lt_add_right hij 1)
  have htot : ∑ i : Fin k, r i = r ⟨0, by omega⟩ + ∑ j : Fin (k - 1), r' j := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    rw [Fin.sum_univ_succ]; rfl
  have hsum_tail : 1 ≤ ∑ j : Fin (k - 1), r' j := by
    calc 1 ≤ k - 1 := by omega
      _ = ∑ _j : Fin (k - 1), 1 := by simp
      _ ≤ ∑ j : Fin (k - 1), r' j := Finset.sum_le_sum fun j _ ↦ hr' j
  have hcompl := subsumSetCompl_ofRepSeq_eq_tail_sub (r := r) (α := (∑ i, r i) - 1)
    (by omega : 1 ≤ k) ha0 hmono (by omega : r ⟨0, by omega⟩ ≤ (∑ i, r i) - 1)
  rw [card_subsumSetGe_eq_card_subsumSetCompl, hcompl, tailRepSeq_def,
    ← card_subsumSetGe_eq_card_subsumSetCompl]
  change #(subsumSetGe ((∑ i, r i) - 1 - r ⟨0, by omega⟩) (ofRepSeq r' a')) = k
  rw [show (∑ i, r i) - 1 - r ⟨0, by omega⟩ = (∑ j : Fin (k - 1), r' j) - 1 by omega,
    card_subsumSetGe_ofRepSeq_sum_sub_one ha'_pos ha'_mono hr']
  omega

/-- Non-progression witness (`3 ≤ k`) for Remark 3.4(i) at `α = ∑ r_i` and `α = ∑ r_i - 1`. -/
theorem exists_zero_first_non_progression_pred_sum {k : ℕ} (hk : 3 ≤ k) :
    ∃ (r : Fin k → ℕ) (a : Fin k → ℤ),
      (∀ i, 1 ≤ r i) ∧ a ⟨0, by omega⟩ = 0 ∧ StrictMono a ∧
      #(subsumSetGe (∑ i, r i) (ofRepSeq r a)) = 1 ∧
      #(subsumSetGe ((∑ i, r i) - 1) (ofRepSeq r a)) = k ∧
      ∀ d : ℤ, ofRepSeq r a ≠ (nonnegIntervalRepSeq r).map (d * ·) := by
  let r : Fin k → ℕ := fun _ ↦ 1
  let a : Fin k → ℤ := fun i ↦ if (i : ℕ) + 1 = k then (k : ℤ) else (i : ℤ)
  have hr : ∀ i, 1 ≤ r i := fun _ ↦ le_rfl
  have ha0 : a ⟨0, by omega⟩ = 0 := by dsimp [a]; split_ifs <;> omega
  have hmono : StrictMono a := fun i j hij ↦ by
    have hi := i.isLt; have hj := j.isLt
    dsimp [a]; split_ifs <;> omega
  obtain ⟨htop, hpred⟩ := card_subsumSetGe_zero_first_pred_sum (by omega) hr ha0 hmono
  refine ⟨r, a, hr, ha0, hmono, htop, hpred, fun d hd ↦ ?_⟩
  have h1 : (1 : ℤ) ∈ ofRepSeq r a := by
    rw [mem_ofRepSeq_iff]
    refine ⟨⟨1, by omega⟩, by simp [r], ?_⟩
    dsimp [a]; split_ifs <;> omega
  rw [hd, nonnegIntervalRepSeq_def, Multiset.mem_map] at h1
  obtain ⟨y, hy, hdy⟩ := h1
  rw [mem_ofRepSeq_iff] at hy
  obtain ⟨i, -, rfl⟩ := hy
  have hi_nonneg : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg _
  have hd1 : d = 1 := Int.eq_one_of_mul_eq_one_right (by nlinarith) hdy
  subst hd1
  have hk_mem : (k : ℤ) ∈ ofRepSeq r a := by
    rw [mem_ofRepSeq_iff]
    exact ⟨⟨k - 1, by omega⟩, by simp [r], by dsimp [a]; split_ifs <;> omega⟩
  rw [hd, nonnegIntervalRepSeq_def, Multiset.mem_map] at hk_mem
  obtain ⟨z, hz, h1z⟩ := hk_mem
  rw [mem_ofRepSeq_iff] at hz
  obtain ⟨j, -, rfl⟩ := hz
  have := j.isLt
  omega

/-- **Remark 3.4(ii)**: for `0 < a₁ < a₂` and `1 ≤ r₀, 1 ≤ r₂`, the sequence
`𝒜 = (0, a₁, a₂)_{(r₀, 1, r₂)}` attains the Corollary 3.1 lower bound for every
`0 ≤ α ≤ r₀ + r₂`, and is not `(nonnegIntervalRepSeq ![r₀, 1, r₂]).map (d * ·)` whenever
`a₂ ≠ 2 * a₁`. -/
theorem extremal_zero_pair_triple_repSeq {r₀ r₂ : ℕ} (hr₀ : 1 ≤ r₀) (hr₂ : 1 ≤ r₂)
    {a₁ a₂ : ℤ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) :
    let r : Fin 3 → ℕ := ![r₀, 1, r₂]
    let a : Fin 3 → ℤ := ![0, a₁, a₂]
    (∀ α m : ℕ, α ≤ r₀ + r₂ → 1 ≤ m → m ≤ 3 →
      (∑ i : Fin 3 with Fin.val i + 1 < m, r i) ≤ α →
      α < (∑ i : Fin 3 with Fin.val i < m, r i) →
      (#(subsumSetGe α (ofRepSeq r a)) : ℤ) =
        (∑ i : Fin 3, (i : ℤ) * (r i : ℤ)) -
          (∑ i : Fin 3 with Fin.val i < m, (i : ℤ) * (r i : ℤ)) +
          ((m : ℤ) - 1) * ((∑ i : Fin 3 with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1) ∧
    (a₂ ≠ 2 * a₁ → ∀ d : ℤ, ofRepSeq r a ≠ (nonnegIntervalRepSeq r).map (d * ·)) := by
  intro r a
  have hr : ∀ i, 1 ≤ r i := fun i ↦ by fin_cases i <;> simp [r, hr₀, hr₂]
  have ha0 : a 0 = 0 := rfl
  have hmono : StrictMono a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a, ha₁.trans ha₁₂]
  obtain ⟨-, hpair, _⟩ := extremal_pair_repSeq_of_pos hr₂ ha₁ ha₁₂
  refine ⟨fun α m hα hm1 hmk hlo hhi ↦ ?_, fun hne d hd ↦ ?_⟩
  · have htail_eq : tailRepSeq r a = ofRepSeq ![1, r₂] ![a₁, a₂] := by
      rw [tailRepSeq_def]; congr 1
    by_cases hα_lt : α < r₀
    · have hf1 : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i < 1) = {0} := by
        ext i; fin_cases i <;> simp
      have hf1_2 : (Finset.univ.filter fun i : Fin 2 ↦ Fin.val i < 1) = {0} := by
        ext i; fin_cases i <;> simp
      have hm_eq : m = 1 := by
        refine eq_of_mem_interval hlo hhi (by simp) ?_
        rw [hf1, Finset.sum_singleton]; simp [r, hα_lt]
      subst hm_eq
      have hα_le0 : α ≤ r ⟨0, by decide⟩ := hα_lt.le
      have hcompl := subsumSetCompl_ofRepSeq_eq_tail_zero (r := r) (α := α) (by decide : 1 ≤ 3)
        ha0 hmono hα_le0
      have hcard_eq : #(subsumSetGe α (ofRepSeq r a)) =
          #(subsumSetGe 0 (ofRepSeq ![1, r₂] ![a₁, a₂])) := by
        rw [card_subsumSetGe_eq_card_subsumSetCompl, hcompl, htail_eq,
          ← card_subsumSetGe_eq_card_subsumSetCompl]
      have h0 := hpair 0 1 (Nat.zero_le _) le_rfl (by decide) (by simp)
        (by rw [hf1_2, Finset.sum_singleton]; simp)
      rw [hcard_eq, h0]
      simp [Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_two, r]
      ring
    · have hr0_le : r₀ ≤ α := by omega
      have hr0_le' : r ⟨0, by decide⟩ ≤ α := hr0_le
      have hcompl := subsumSetCompl_ofRepSeq_eq_tail_sub (r := r) (α := α) (by decide : 1 ≤ 3)
        ha0 hmono hr0_le'
      have hcard_eq : #(subsumSetGe α (ofRepSeq r a)) =
          #(subsumSetGe (α - r₀) (ofRepSeq ![1, r₂] ![a₁, a₂])) := by
        rw [card_subsumSetGe_eq_card_subsumSetCompl, hcompl, htail_eq,
          show α - r ⟨0, by decide⟩ = α - r₀ by rfl,
          ← card_subsumSetGe_eq_card_subsumSetCompl]
      have hm2 : 2 ≤ m := by
        by_contra hm_lt
        have hm1_eq : m = 1 := by omega
        subst hm1_eq
        have hf1 : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i < 1) = {0} := by
          ext i; fin_cases i <;> simp
        rw [hf1, Finset.sum_singleton] at hhi
        change α < r₀ at hhi
        omega
      have hf_shift : ∀ (f : Fin 3 → ℤ),
          (∑ i : Fin 3 with Fin.val i < m, f i) =
            f 0 + ∑ j : Fin 2 with Fin.val j < m - 1, f ⟨(j : ℕ) + 1, by omega⟩ := by
        intro f
        rcases (by omega : m = 2 ∨ m = 3) with rfl | rfl
        · have hfL : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i < 2) = {0, 1} := by
            ext i; fin_cases i <;> simp
          have hfR : (Finset.univ.filter fun j : Fin 2 ↦ Fin.val j < 1) = {0} := by
            ext j; fin_cases j <;> simp
          rw [hfL, hfR, Finset.sum_pair (by decide), Finset.sum_singleton]; rfl
        · have hfL : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i < 3) = {0, 1, 2} := by
            ext i; fin_cases i <;> simp
          have hfR : (Finset.univ.filter fun j : Fin 2 ↦ Fin.val j < 2) = {0, 1} := by
            ext j; fin_cases j <;> simp
          rw [hfL, hfR, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
            Finset.sum_pair (by decide)]; rfl
      have hlo' : (∑ j : Fin 2 with Fin.val j + 1 < m - 1, (![1, r₂] : Fin 2 → ℕ) j) ≤ α - r₀ := by
        rcases (by omega : m = 2 ∨ m = 3) with rfl | rfl
        · simp
        · have hfL : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i + 1 < 3) = {0, 1} := by
            ext i; fin_cases i <;> simp
          have hfR : (Finset.univ.filter fun j : Fin 2 ↦ Fin.val j + 1 < 2) = {0} := by
            ext j; fin_cases j <;> simp
          rw [hfL, Finset.sum_pair (by decide)] at hlo
          rw [hfR, Finset.sum_singleton]
          change r₀ + 1 ≤ α at hlo
          change 1 ≤ α - r₀
          omega
      have hhi' : α - r₀ < ∑ j : Fin 2 with Fin.val j < m - 1, (![1, r₂] : Fin 2 → ℕ) j := by
        rcases (by omega : m = 2 ∨ m = 3) with rfl | rfl
        · have hfL : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i < 2) = {0, 1} := by
            ext i; fin_cases i <;> simp
          have hfR : (Finset.univ.filter fun j : Fin 2 ↦ Fin.val j < 1) = {0} := by
            ext j; fin_cases j <;> simp
          rw [hfL, Finset.sum_pair (by decide)] at hhi
          rw [hfR, Finset.sum_singleton]
          change α < r₀ + 1 at hhi
          change α - r₀ < 1
          omega
        · have hfL : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i < 3) = {0, 1, 2} := by
            ext i; fin_cases i <;> simp
          have hfR : (Finset.univ.filter fun j : Fin 2 ↦ Fin.val j < 2) = {0, 1} := by
            ext j; fin_cases j <;> simp
          rw [hfL, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hhi
          rw [hfR, Finset.sum_pair (by decide)]
          change α < r₀ + (1 + r₂) at hhi
          change α - r₀ < 1 + r₂
          omega
      have hsub_eq := hpair (α - r₀) (m - 1) (by omega) (by omega) (by omega) hlo' hhi'
      have htail_r : ∀ j : Fin 2, r ⟨(j : ℕ) + 1, by omega⟩ = (![1, r₂] : Fin 2 → ℕ) j := by
        intro j; fin_cases j <;> rfl
      rw [hcard_eq, hsub_eq, hf_shift (fun i : Fin 3 ↦ ((i : ℕ) : ℤ) * (r i : ℤ)),
        hf_shift (fun i : Fin 3 ↦ (r i : ℤ))]
      have hm_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      have hα_cast : ((α - r₀ : ℕ) : ℤ) = (α : ℤ) - (r₀ : ℤ) := Nat.cast_sub hr0_le
      rw [hm_cast, hα_cast]
      simp only [htail_r]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, r, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Fin.val_zero,
        Nat.cast_zero, zero_mul, zero_add, Fin.val_one, Nat.cast_one, one_mul, Fin.val_two,
        Function.comp_apply, Fin.succ_zero_eq_one, Nat.cast_add]
      ring
  · have hd_pos : 0 < d := by
      have ha₁_mem : a₁ ∈ ofRepSeq r a := by
        rw [mem_ofRepSeq_iff]; exact ⟨1, by simp [r], rfl⟩
      rw [hd, nonnegIntervalRepSeq_def, Multiset.mem_map] at ha₁_mem
      obtain ⟨y, hy, hdy⟩ := ha₁_mem
      rw [mem_ofRepSeq_iff] at hy
      obtain ⟨i, -, rfl⟩ := hy
      nlinarith
    have hcoeff := (ofRepSeq_eq_map_mul_nonnegIntervalRepSeq_iff hmono hr hd_pos).mp hd
    have h1 : a 1 = d * (1 : Fin 3) := hcoeff 1
    have h2 : a 2 = d * (2 : Fin 3) := hcoeff 2
    change a₁ = d * 1 at h1
    change a₂ = d * 2 at h2
    omega

/-- **Remark 3.4(iii)**: for `0 < a₁ < a₂` and `1 ≤ r₀, 1 ≤ r₃`, the sequence
`𝒜 = (0, a₁, a₂, a₁ + a₂)_{(r₀, 1, 1, r₃)}` attains the Corollary 3.1 lower bound for every
`0 ≤ α ≤ r₀ + r₃ + 1`, and is not `(nonnegIntervalRepSeq ![r₀, 1, 1, r₃]).map (d * ·)`
whenever `a₂ ≠ 2 * a₁`. -/
theorem extremal_zero_sum_quadruple_repSeq {r₀ r₃ : ℕ} (hr₀ : 1 ≤ r₀) (hr₃ : 1 ≤ r₃)
    {a₁ a₂ : ℤ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) :
    let r : Fin 4 → ℕ := ![r₀, 1, 1, r₃]
    let a : Fin 4 → ℤ := ![0, a₁, a₂, a₁ + a₂]
    (∀ α m : ℕ, α ≤ r₀ + r₃ + 1 → 1 ≤ m → m ≤ 4 →
      (∑ i : Fin 4 with Fin.val i + 1 < m, r i) ≤ α →
      α < (∑ i : Fin 4 with Fin.val i < m, r i) →
      (#(subsumSetGe α (ofRepSeq r a)) : ℤ) =
        (∑ i : Fin 4, (i : ℤ) * (r i : ℤ)) -
          (∑ i : Fin 4 with Fin.val i < m, (i : ℤ) * (r i : ℤ)) +
          ((m : ℤ) - 1) * ((∑ i : Fin 4 with Fin.val i < m, (r i : ℤ)) - (α : ℤ)) + 1) ∧
    (a₂ ≠ 2 * a₁ → ∀ d : ℤ, ofRepSeq r a ≠ (nonnegIntervalRepSeq r).map (d * ·)) := by
  intro r a
  have hr : ∀ i, 1 ≤ r i := fun i ↦ by fin_cases i <;> simp [r, hr₀, hr₃]
  have ha0 : a 0 = 0 := rfl
  have hmono : StrictMono a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a] <;> linarith
  obtain ⟨htriple, -⟩ := extremal_sum_triple_repSeq_of_pos hr₃ ha₁ ha₁₂
  refine ⟨fun α m hα_hi hm1 hmk hlo hhi ↦ ?_, fun hne d hd ↦ ?_⟩
  · have htail_eq : tailRepSeq r a = ofRepSeq ![1, 1, r₃] ![a₁, a₂, a₁ + a₂] := by
      rw [tailRepSeq_def]; congr 1
    by_cases hα_lt : α < r₀
    · have hf1 : (Finset.univ.filter fun i : Fin 4 ↦ Fin.val i < 1) = {0} := by
        ext i; fin_cases i <;> simp
      have hf1_3 : (Finset.univ.filter fun i : Fin 3 ↦ Fin.val i < 1) = {0} := by
        ext i; fin_cases i <;> simp
      have hm_eq : m = 1 := by
        refine eq_of_mem_interval hlo hhi (by simp) ?_
        rw [hf1, Finset.sum_singleton]; simp [r, hα_lt]
      subst hm_eq
      have hα_le0 : α ≤ r ⟨0, by decide⟩ := hα_lt.le
      have hcompl := subsumSetCompl_ofRepSeq_eq_tail_zero (r := r) (α := α) (by decide : 1 ≤ 4)
        ha0 hmono hα_le0
      have hcard_eq : #(subsumSetGe α (ofRepSeq r a)) =
          #(subsumSetGe 0 (ofRepSeq ![1, 1, r₃] ![a₁, a₂, a₁ + a₂])) := by
        rw [card_subsumSetGe_eq_card_subsumSetCompl, hcompl, htail_eq,
          ← card_subsumSetGe_eq_card_subsumSetCompl]
      have h0 := htriple 0 1 (Nat.zero_le _) le_rfl (by decide) (by simp)
        (by rw [hf1_3, Finset.sum_singleton]; simp)
      rw [hcard_eq, h0]
      simp [Finset.sum_filter, Fin.sum_univ_four, Fin.sum_univ_three, r]
    · have hle0 : r ⟨0, by decide⟩ ≤ α := by change r₀ ≤ α; omega
      have hcompl := subsumSetCompl_ofRepSeq_eq_tail_sub (r := r) (α := α)
        (by decide : 1 ≤ 4) ha0 hmono hle0
      have hcard_eq : #(subsumSetGe α (ofRepSeq r a)) =
          #(subsumSetGe (α - r₀) (ofRepSeq ![1, 1, r₃] ![a₁, a₂, a₁ + a₂])) := by
        rw [card_subsumSetGe_eq_card_subsumSetCompl, hcompl, htail_eq,
          show α - r ⟨0, by decide⟩ = α - r₀ by rfl,
          ← card_subsumSetGe_eq_card_subsumSetCompl]
      have hm2 : 2 ≤ m := by
        by_contra hm_lt
        have hm1_eq : m = 1 := by omega
        subst hm1_eq
        have hf1 : (Finset.univ.filter fun i : Fin 4 ↦ Fin.val i < 1) = {0} := by
          ext i; fin_cases i <;> simp
        rw [hf1, Finset.sum_singleton] at hhi
        change α < r₀ at hhi
        omega
      have hf_shift : ∀ (f : Fin 4 → ℤ),
          (∑ i : Fin 4 with Fin.val i < m, f i) =
            f 0 + ∑ j : Fin 3 with Fin.val j < m - 1, f ⟨(j : ℕ) + 1, by omega⟩ := by
        intro f
        rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl
        · have hfL : (Finset.univ.filter fun i : Fin 4 ↦ Fin.val i < 2) = {0, 1} := by
            ext i; fin_cases i <;> simp
          have hfR : (Finset.univ.filter fun j : Fin 3 ↦ Fin.val j < 1) = {0} := by
            ext j; fin_cases j <;> simp
          rw [hfL, hfR, Finset.sum_pair (by decide), Finset.sum_singleton]; rfl
        · have hfL : (Finset.univ.filter fun i : Fin 4 ↦ Fin.val i < 3) = {0, 1, 2} := by
            ext i; fin_cases i <;> simp
          have hfR : (Finset.univ.filter fun j : Fin 3 ↦ Fin.val j < 2) = {0, 1} := by
            ext j; fin_cases j <;> simp
          rw [hfL, hfR, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
            Finset.sum_pair (by decide)]; rfl
        · have hfL : (Finset.univ.filter fun i : Fin 4 ↦ Fin.val i < 4) = {0, 1, 2, 3} := by
            ext i; fin_cases i <;> simp
          have hfR : (Finset.univ.filter fun j : Fin 3 ↦ Fin.val j < 3) = {0, 1, 2} := by
            ext j; fin_cases j <;> simp
          rw [hfL, hfR, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_pair (by decide), Finset.sum_insert (by decide),
            Finset.sum_pair (by decide)]; rfl
      have hlo' :
          (∑ j : Fin 3 with Fin.val j + 1 < m - 1, (![1, 1, r₃] : Fin 3 → ℕ) j) ≤ α - r₀ := by
        rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl
        · simp
        · have hfL : (Finset.univ.filter fun i : Fin 4 ↦ Fin.val i + 1 < 3) = {0, 1} := by
            ext i; fin_cases i <;> simp
          have hfR : (Finset.univ.filter fun j : Fin 3 ↦ Fin.val j + 1 < 2) = {0} := by
            ext j; fin_cases j <;> simp
          rw [hfL, Finset.sum_pair (by decide)] at hlo
          rw [hfR, Finset.sum_singleton]
          change r₀ + 1 ≤ α at hlo
          change 1 ≤ α - r₀
          omega
        · have hfL : (Finset.univ.filter fun i : Fin 4 ↦ Fin.val i + 1 < 4) = {0, 1, 2} := by
            ext i; fin_cases i <;> simp
          have hfR : (Finset.univ.filter fun j : Fin 3 ↦ Fin.val j + 1 < 3) = {0, 1} := by
            ext j; fin_cases j <;> simp
          rw [hfL, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hlo
          rw [hfR, Finset.sum_pair (by decide)]
          change r₀ + (1 + 1) ≤ α at hlo
          change 1 + 1 ≤ α - r₀
          omega
      have hhi' : α - r₀ < ∑ j : Fin 3 with Fin.val j < m - 1, (![1, 1, r₃] : Fin 3 → ℕ) j := by
        rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl
        · have hfL : (Finset.univ.filter fun i : Fin 4 ↦ Fin.val i < 2) = {0, 1} := by
            ext i; fin_cases i <;> simp
          have hfR : (Finset.univ.filter fun j : Fin 3 ↦ Fin.val j < 1) = {0} := by
            ext j; fin_cases j <;> simp
          rw [hfL, Finset.sum_pair (by decide)] at hhi
          rw [hfR, Finset.sum_singleton]
          change α < r₀ + 1 at hhi
          change α - r₀ < 1
          omega
        · have hfL : (Finset.univ.filter fun i : Fin 4 ↦ Fin.val i < 3) = {0, 1, 2} := by
            ext i; fin_cases i <;> simp
          have hfR : (Finset.univ.filter fun j : Fin 3 ↦ Fin.val j < 2) = {0, 1} := by
            ext j; fin_cases j <;> simp
          rw [hfL, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hhi
          rw [hfR, Finset.sum_pair (by decide)]
          change α < r₀ + (1 + 1) at hhi
          change α - r₀ < 1 + 1
          omega
        · have hfL : (Finset.univ.filter fun i : Fin 4 ↦ Fin.val i < 4) = {0, 1, 2, 3} := by
            ext i; fin_cases i <;> simp
          have hfR : (Finset.univ.filter fun j : Fin 3 ↦ Fin.val j < 3) = {0, 1, 2} := by
            ext j; fin_cases j <;> simp
          rw [hfL, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_pair (by decide)] at hhi
          rw [hfR, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          change α < r₀ + (1 + (1 + r₃)) at hhi
          change α - r₀ < 1 + (1 + r₃)
          omega
      have hsub_eq := htriple (α - r₀) (m - 1) (by omega) (by omega) (by omega) hlo' hhi'
      have htail_r : ∀ j : Fin 3, r ⟨(j : ℕ) + 1, by omega⟩ = (![1, 1, r₃] : Fin 3 → ℕ) j := by
        intro j; fin_cases j <;> rfl
      rw [hcard_eq, hsub_eq, hf_shift (fun i : Fin 4 ↦ ((i : ℕ) : ℤ) * (r i : ℤ)),
        hf_shift (fun i : Fin 4 ↦ (r i : ℤ))]
      have hm_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      have hα_cast : ((α - r₀ : ℕ) : ℤ) = (α : ℤ) - (r₀ : ℤ) := Nat.cast_sub hle0
      rw [hm_cast, hα_cast]
      simp only [htail_r]
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, r, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Fin.val_zero,
        Nat.cast_zero, zero_mul, zero_add, Fin.val_one, Nat.cast_one, one_mul, Fin.val_two,
        Function.comp_apply, Fin.succ_zero_eq_one, Nat.cast_add]
      have h3 : (((3 : Fin 4) : ℕ) : ℤ) = 3 := rfl
      have hr3_val : ((![r₀, 1, 1, r₃] : Fin 4 → ℕ) 3 : ℤ) = (r₃ : ℤ) := rfl
      rw [h3, hr3_val]
      ring
  · have hd_pos : 0 < d := by
      have ha₁_mem : a₁ ∈ ofRepSeq r a := by
        rw [mem_ofRepSeq_iff]; exact ⟨1, by simp [r], rfl⟩
      rw [hd, nonnegIntervalRepSeq_def, Multiset.mem_map] at ha₁_mem
      obtain ⟨y, hy, hdy⟩ := ha₁_mem
      rw [mem_ofRepSeq_iff] at hy
      obtain ⟨i, -, rfl⟩ := hy
      nlinarith
    have hcoeff := (ofRepSeq_eq_map_mul_nonnegIntervalRepSeq_iff hmono hr hd_pos).mp hd
    have h1 : a 1 = d * (1 : Fin 4) := hcoeff 1
    have h2 : a 2 = d * (2 : Fin 4) := hcoeff 2
    change a₁ = d * 1 at h1
    change a₂ = d * 2 at h2
    omega

end NonnegRemarks

end Multiset

end Papers.arxiv_1909_00194
