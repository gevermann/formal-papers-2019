module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas B. G. Blobel, "An Asymptotic Form of
   the Generating Function \prod_{k=1}^\infty (1+x^k/k)", arXiv:1904.07808 (v1, 2019-04-15),
   https://arxiv.org/abs/1904.07808. Original paper copyright (c) 2019 Andreas B. G. Blobel,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Papers.arxiv_1904_07808.Defs

/-!
# Finite Product Polynomials and Recurrences for `q_n(k)` and `r_n(k)`

This module formalizes the finite product polynomials $Q_n(x)$ and $R_n(x)$, their coefficient
sequences $q_n(k)$ and $r_n(k)$, their combinatorial interpretations via distinct-part partitions
with bounded parts, their basic degree and sum identities, their row-by-row recurrence relations,
and the exact finite numerical tables for $0 \le n \le 5$ and $0 \le k \le 16$.

## Main declarations

- `Papers.arxiv_1904_07808.QPoly` , `Papers.arxiv_1904_07808.QPoly_def` ,
  `Papers.arxiv_1904_07808.QPoly_zero` ,
  `Papers.arxiv_1904_07808.QPoly_succ`, `Papers.arxiv_1904_07808.QPoly_eval_one`
- `Papers.arxiv_1904_07808.RPoly` , `Papers.arxiv_1904_07808.RPoly_def` ,
  `Papers.arxiv_1904_07808.RPoly_zero` ,
  `Papers.arxiv_1904_07808.RPoly_succ`, `Papers.arxiv_1904_07808.RPoly_eval_one`
- `Papers.arxiv_1904_07808.qFiniteSeq`, `Papers.arxiv_1904_07808.qFiniteSeq_def`,
  `Papers.arxiv_1904_07808.natCast_qFiniteSeq_eq_coeff_QPoly`,
  `Papers.arxiv_1904_07808.qFiniteSeq_zero_zero`, `Papers.arxiv_1904_07808.qFiniteSeq_zero_succ`,
  `Papers.arxiv_1904_07808.qFiniteSeq_zero_of_pos`, `Papers.arxiv_1904_07808.qFiniteSeq_succ_apply`,
  `Papers.arxiv_1904_07808.qFiniteSeq_eq_pred_of_lt` ,
  `Papers.arxiv_1904_07808.qFiniteSeq_recur_of_le`
- `Papers.arxiv_1904_07808.rFiniteSeq`, `Papers.arxiv_1904_07808.rFiniteSeq_def`,
  `Papers.arxiv_1904_07808.rFiniteSeq_zero_zero`, `Papers.arxiv_1904_07808.rFiniteSeq_zero_succ`,
  `Papers.arxiv_1904_07808.rFiniteSeq_zero_of_pos`, `Papers.arxiv_1904_07808.rFiniteSeq_succ_apply`,
  `Papers.arxiv_1904_07808.rFiniteSeq_eq_pred_of_lt` ,
  `Papers.arxiv_1904_07808.rFiniteSeq_recur_of_le`
- `Papers.arxiv_1904_07808.qFiniteSeq_eq_card_distincts_le` ,
  `Papers.arxiv_1904_07808.qFiniteSeq_le_qSeq` ,
  `Papers.arxiv_1904_07808.rFiniteSeq_eq_sum_distincts_le` ,
  `Papers.arxiv_1904_07808.rFiniteSeq_nonneg` ,
  `Papers.arxiv_1904_07808.rFiniteSeq_le_rSeq`, `Papers.arxiv_1904_07808.rFiniteSeq_le_one`
- `Papers.arxiv_1904_07808.qFiniteSeq_eq_qSeq_of_le` ,
  `Papers.arxiv_1904_07808.qFiniteSeq_eq_zero_of_gt` ,
  `Papers.arxiv_1904_07808.sum_qFiniteSeq_eq_two_pow` ,
  `Papers.arxiv_1904_07808.tsum_qFiniteSeq_eq_two_pow`
- `Papers.arxiv_1904_07808.rFiniteSeq_eq_rSeq_of_le` ,
  `Papers.arxiv_1904_07808.rFiniteSeq_eq_zero_of_gt` ,
  `Papers.arxiv_1904_07808.sum_rFiniteSeq_eq_succ` ,
  `Papers.arxiv_1904_07808.tsum_rFiniteSeq_eq_succ`
- `Papers.arxiv_1904_07808.qTableEval` , `Papers.arxiv_1904_07808.qTableEval_eq` ,
  `Papers.arxiv_1904_07808.table_field_q` ,
  `Papers.arxiv_1904_07808.rTableEval` , `Papers.arxiv_1904_07808.rTableEval_eq` ,
  `Papers.arxiv_1904_07808.table_field_r`

## Source correspondence

Corresponds to `BlobelPapers.arxiv_1904_07808.tex` (lines 266–369):
- `Eq. (17a)`: `Papers.arxiv_1904_07808.RPoly`, `Papers.arxiv_1904_07808.rFiniteSeq`.
- `Eq. (17b)`: `Papers.arxiv_1904_07808.QPoly`, `Papers.arxiv_1904_07808.qFiniteSeq`,
  `Papers.arxiv_1904_07808.natCast_qFiniteSeq_eq_coeff_QPoly`.
- `Eqs. (18a)–(18c)` and bounded-part interpretation:
  `Papers.arxiv_1904_07808.qFiniteSeq_eq_card_distincts_le`,
  `Papers.arxiv_1904_07808.rFiniteSeq_eq_sum_distincts_le`,
  `Papers.arxiv_1904_07808.qFiniteSeq_eq_qSeq_of_le` ,
  `Papers.arxiv_1904_07808.qFiniteSeq_eq_zero_of_gt` ,
  `Papers.arxiv_1904_07808.sum_qFiniteSeq_eq_two_pow` ,
  `Papers.arxiv_1904_07808.tsum_qFiniteSeq_eq_two_pow` ,
  `Papers.arxiv_1904_07808.QPoly_eval_one`.
- `Eqs. (19a)–(19c)`:
  `Papers.arxiv_1904_07808.qFiniteSeq_zero_zero`, `Papers.arxiv_1904_07808.qFiniteSeq_zero_of_pos`,
  `Papers.arxiv_1904_07808.qFiniteSeq_eq_pred_of_lt` ,
  `Papers.arxiv_1904_07808.qFiniteSeq_recur_of_le` .
- `Table 2`: `Papers.arxiv_1904_07808.qTableEval`, `Papers.arxiv_1904_07808.qTableEval_eq`,
  `Papers.arxiv_1904_07808.table_field_q`.
- `Eqs. (20a)–(20c)`:
  `Papers.arxiv_1904_07808.rFiniteSeq_eq_rSeq_of_le` ,
  `Papers.arxiv_1904_07808.rFiniteSeq_eq_zero_of_gt` ,
  `Papers.arxiv_1904_07808.sum_rFiniteSeq_eq_succ` ,
  `Papers.arxiv_1904_07808.tsum_rFiniteSeq_eq_succ` ,
  `Papers.arxiv_1904_07808.RPoly_eval_one`.
- `Eqs. (21a)–(21c)`:
  `Papers.arxiv_1904_07808.rFiniteSeq_zero_zero`, `Papers.arxiv_1904_07808.rFiniteSeq_zero_of_pos`,
  `Papers.arxiv_1904_07808.rFiniteSeq_eq_pred_of_lt` ,
  `Papers.arxiv_1904_07808.rFiniteSeq_recur_of_le` .
- `Table 3`: `Papers.arxiv_1904_07808.rTableEval`, `Papers.arxiv_1904_07808.rTableEval_eq`,
  `Papers.arxiv_1904_07808.table_field_r`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_1904_07808

/-! ### Finite Product Polynomials and Coefficient Sequences -/

/-- The finite product polynomial `Q_n(X) = ∏_{j=1}^n (1 + X^j)` over `ℚ`. -/
noncomputable def QPoly (n : ℕ) : Polynomial ℚ :=
  ∏ k ∈ Finset.range n, (1 + Polynomial.X ^ (k + 1))

/-- Definitional unfolding of `Papers.arxiv_1904_07808.QPoly`. -/
theorem QPoly_def (n : ℕ) :
    QPoly n = ∏ k ∈ Finset.range n, (1 + Polynomial.X ^ (k + 1)) :=
  rfl

/-- At `n = 0`, `QPoly 0 = 1`. -/
@[simp, grind =]
theorem QPoly_zero : QPoly 0 = 1 := by
  rw [QPoly_def, Finset.range_zero, Finset.prod_empty]

/-- Step identity `QPoly (n + 1) = QPoly n * (1 + X ^ (n + 1))`. -/
@[simp, grind =]
theorem QPoly_succ (n : ℕ) : QPoly (n + 1) = QPoly n * (1 + Polynomial.X ^ (n + 1)) := by
  rw [QPoly_def, QPoly_def, Finset.prod_range_succ]

/-- The finite product polynomial `R_n(X) = ∏_{j=1}^n (1 + X^j / j)` over `ℚ`. -/
noncomputable def RPoly (n : ℕ) : Polynomial ℚ :=
  ∏ k ∈ Finset.range n, (1 + Polynomial.C ((k + 1 : ℚ)⁻¹) * Polynomial.X ^ (k + 1))

/-- Definitional unfolding of `Papers.arxiv_1904_07808.RPoly`. -/
theorem RPoly_def (n : ℕ) :
    RPoly n = ∏ k ∈ Finset.range n, (1 + Polynomial.C ((k + 1 : ℚ)⁻¹) * Polynomial.X ^ (k + 1)) :=
  rfl

/-- At `n = 0`, `RPoly 0 = 1`. -/
@[simp, grind =]
theorem RPoly_zero : RPoly 0 = 1 := by
  rw [RPoly_def, Finset.range_zero, Finset.prod_empty]

/-- Step identity `RPoly (n + 1) = RPoly n * (1 + C (n + 1)⁻¹ * X ^ (n + 1))`. -/
@[simp, grind =]
theorem RPoly_succ (n : ℕ) :
    RPoly (n + 1) = RPoly n * (1 + Polynomial.C ((n + 1 : ℚ)⁻¹) * Polynomial.X ^ (n + 1)) := by
  rw [RPoly_def, RPoly_def, Finset.prod_range_succ]

/-- The natural-number coefficient `q_n(k)` of `X^k` in `∏_{j=1}^n (1 + X^j)`. -/
noncomputable def qFiniteSeq (n k : ℕ) : ℕ :=
  (∏ j ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℕ) ^ (j + 1))).coeff k

/-- Definitional unfolding of `Papers.arxiv_1904_07808.qFiniteSeq`. -/
theorem qFiniteSeq_def (n k : ℕ) :
    qFiniteSeq n k =
      (∏ j ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℕ) ^ (j + 1))).coeff k :=
  rfl

/-- The rational coefficient `r_n(k)` of `X^k` in `R_n(X)`. -/
noncomputable def rFiniteSeq (n k : ℕ) : ℚ :=
  (RPoly n).coeff k

/-- Definitional unfolding of `Papers.arxiv_1904_07808.rFiniteSeq`. -/
theorem rFiniteSeq_def (n k : ℕ) : rFiniteSeq n k = (RPoly n).coeff k :=
  rfl

/-- Casting `qFiniteSeq n k` to `ℚ` yields the `k`-th coefficient of `QPoly n`. -/
theorem natCast_qFiniteSeq_eq_coeff_QPoly (n k : ℕ) :
    (qFiniteSeq n k : ℚ) = (QPoly n).coeff k := by
  rw [qFiniteSeq_def, QPoly_def]
  change (Nat.castRingHom ℚ)
      ((∏ j ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℕ) ^ (j + 1))).coeff k) = _
  rw [← Polynomial.coeff_map]
  congr 1
  simp [Polynomial.map_prod]

private theorem coeff_prod_one_add_C_mul_X_pow_succ {R : Type*} [CommSemiring R]
    (c : ℕ → R) (n k : ℕ) :
    (∏ j ∈ Finset.range (n + 1), (1 + Polynomial.C (c j) * Polynomial.X ^ (j + 1))).coeff k =
      (∏ j ∈ Finset.range n, (1 + Polynomial.C (c j) * Polynomial.X ^ (j + 1))).coeff k +
        if n + 1 ≤ k then
          c n * (∏ j ∈ Finset.range n,
            (1 + Polynomial.C (c j) * Polynomial.X ^ (j + 1))).coeff (k - (n + 1))
        else 0 := by
  rw [Finset.prod_range_succ, mul_add, mul_one, Polynomial.coeff_add]
  congr 1
  rw [← mul_assoc, mul_comm _ (Polynomial.C (c n)), mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_X_pow', mul_ite, mul_zero]

/-- Initial value `q_0(0) = 1`. -/
@[simp, grind =]
theorem qFiniteSeq_zero_zero : qFiniteSeq 0 0 = 1 := by
  rw [qFiniteSeq_def, Finset.range_zero, Finset.prod_empty, AddMonoidAlgebra.coeff_one_zero]

/-- Initial value `q_0(k + 1) = 0`. -/
@[simp, grind =]
theorem qFiniteSeq_zero_succ (k : ℕ) : qFiniteSeq 0 (k + 1) = 0 := by
  rw [qFiniteSeq_def, Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one,
    ite_eq_right (Nat.succ_ne_zero k)]

/-- Initial value `q_0(k) = 0` for `k > 0`. -/
theorem qFiniteSeq_zero_of_pos {k : ℕ} (hk : 0 < k) : qFiniteSeq 0 k = 0 := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k => exact qFiniteSeq_zero_succ k

/-- One-step recurrence for `q_{n+1}(k)` in terms of row `n`. -/
theorem qFiniteSeq_succ_apply (n k : ℕ) :
    qFiniteSeq (n + 1) k =
      qFiniteSeq n k + if n + 1 ≤ k then qFiniteSeq n (k - (n + 1)) else 0 := by
  have h := coeff_prod_one_add_C_mul_X_pow_succ (R := ℕ) (fun _ ↦ (1 : ℕ)) n k
  simpa only [Polynomial.C_1, one_mul, qFiniteSeq_def] using h

/-- Initial value `r_0(0) = 1`. -/
@[simp, grind =]
theorem rFiniteSeq_zero_zero : rFiniteSeq 0 0 = 1 := by
  rw [rFiniteSeq_def, RPoly_zero, AddMonoidAlgebra.coeff_one_zero]

/-- Initial value `r_0(k + 1) = 0`. -/
@[simp, grind =]
theorem rFiniteSeq_zero_succ (k : ℕ) : rFiniteSeq 0 (k + 1) = 0 := by
  rw [rFiniteSeq_def, RPoly_zero, Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]

/-- Initial value `r_0(k) = 0` for `k > 0`. -/
theorem rFiniteSeq_zero_of_pos {k : ℕ} (hk : 0 < k) : rFiniteSeq 0 k = 0 := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k => exact rFiniteSeq_zero_succ k

/-- One-step recurrence for `r_{n+1}(k)` in terms of row `n`. -/
theorem rFiniteSeq_succ_apply (n k : ℕ) :
    rFiniteSeq (n + 1) k =
      rFiniteSeq n k + if n + 1 ≤ k then (n + 1 : ℚ)⁻¹ * rFiniteSeq n (k - (n + 1)) else 0 := by
  have h := coeff_prod_one_add_C_mul_X_pow_succ (R := ℚ) (fun j ↦ (j + 1 : ℚ)⁻¹) n k
  simpa only [rFiniteSeq_def, RPoly_def] using h

/-! ### Combinatorial Interpretation via Bounded Distinct-Part Partitions -/

private theorem filter_distincts_le_zero_of_pos {k : ℕ} (hk : 0 < k) :
    (Nat.Partition.distincts k).filter (fun S ↦ ∀ i ∈ S.parts, i ≤ 0) = ∅ := by
  ext S
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_forall, not_le]
  intro _
  have hne : S.parts ≠ 0 := by
    intro hzero
    have hsum := S.parts_sum
    rw [hzero, Multiset.sum_zero] at hsum
    omega
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
  exact ⟨i, hi, S.parts_pos hi⟩

private theorem filter_distincts_le_zero_zero :
    (Nat.Partition.distincts 0).filter (fun S ↦ ∀ i ∈ S.parts, i ≤ 0) = {default} := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_singleton, Nat.Partition.distincts, Finset.mem_univ,
    true_and]
  constructor
  · intro _
    exact Subsingleton.elim S default
  · rintro rfl
    simp

private theorem filter_distincts_le_succ_not_mem (n k : ℕ) :
    ((Nat.Partition.distincts k).filter (fun S ↦ ∀ i ∈ S.parts, i ≤ n + 1)).filter
        (fun S ↦ n + 1 ∉ S.parts) =
      (Nat.Partition.distincts k).filter (fun S ↦ ∀ i ∈ S.parts, i ≤ n) := by
  ext S
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hS, hle⟩, hnot⟩
    refine ⟨hS, fun i hi ↦ ?_⟩
    have hi1 := hle i hi
    have hne : i ≠ n + 1 := fun heq ↦ hnot (heq ▸ hi)
    omega
  · rintro ⟨hS, hle⟩
    refine ⟨⟨hS, fun i hi ↦ (hle i hi).trans (Nat.le_succ n)⟩, fun hmem ↦ ?_⟩
    have hmem_le := hle (n + 1) hmem
    omega

private theorem filter_distincts_le_succ_mem_eq_empty {n k : ℕ} (hk : k < n + 1) :
    ((Nat.Partition.distincts k).filter (fun S ↦ ∀ i ∈ S.parts, i ≤ n + 1)).filter
        (fun S ↦ n + 1 ∈ S.parts) = ∅ := by
  ext S
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ hmem
  have hle := Nat.Partition.le_of_mem_parts hmem
  omega

private theorem filter_distincts_le_succ_mem_card {n k : ℕ} (hk : n + 1 ≤ k) :
    #(((Nat.Partition.distincts k).filter (fun S ↦ ∀ i ∈ S.parts, i ≤ n + 1)).filter
        (fun S ↦ n + 1 ∈ S.parts)) =
      #((Nat.Partition.distincts (k - (n + 1))).filter (fun T ↦ ∀ i ∈ T.parts, i ≤ n)) := by
  refine Finset.card_bij
    (fun S hS ↦ Nat.Partition.partitionWithPartEquiv (Nat.succ_pos n) hk
      ⟨S, (Finset.mem_filter.mp hS).2⟩)
    (fun S hS ↦ ?_) (fun S₁ h₁ S₂ h₂ heq ↦ ?_) (fun T hT ↦ ?_)
  · have hS1 := Finset.mem_filter.mp hS
    have hS2 := Finset.mem_filter.mp hS1.1
    have hnodup : S.parts.Nodup := (Finset.mem_filter.mp hS2.1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [Nat.Partition.partitionWithPartEquiv_apply_parts]
      exact hnodup.erase (n + 1)
    · intro i hi
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
      obtain ⟨hne, hiS⟩ := (Multiset.Nodup.mem_erase_iff hnodup).mp hi
      have hi_le := hS2.2 i hiS
      omega
  · have h1 := (Finset.mem_filter.mp h₁).2
    have h2 := (Finset.mem_filter.mp h₂).2
    have hinj := (Nat.Partition.partitionWithPartEquiv (Nat.succ_pos n) hk).injective heq
    exact congrArg Subtype.val hinj
  · have hT1 := Finset.mem_filter.mp hT
    have hnodup : T.parts.Nodup := (Finset.mem_filter.mp hT1.1).2
    let S := (Nat.Partition.partitionWithPartEquiv (Nat.succ_pos n) hk).symm T
    have hS_parts : S.1.parts = (n + 1) ::ₘ T.parts :=
      Nat.Partition.partitionWithPartEquiv_symm_apply_parts (Nat.succ_pos n) hk T
    have hnot : n + 1 ∉ T.parts := fun hmem ↦ by
      have := hT1.2 (n + 1) hmem
      omega
    refine ⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, S.2⟩, ?_⟩
    · rw [hS_parts]
      exact Multiset.nodup_cons.mpr ⟨hnot, hnodup⟩
    · intro i hi
      rw [hS_parts, Multiset.mem_cons] at hi
      rcases hi with rfl | hiT
      · exact le_rfl
      · exact (hT1.2 i hiT).trans (Nat.le_succ n)
    · exact (Nat.Partition.partitionWithPartEquiv (Nat.succ_pos n) hk).apply_symm_apply T

private theorem filter_distincts_le_succ_mem_sum {n k : ℕ} (hk : n + 1 ≤ k) :
    ∑ S ∈ ((Nat.Partition.distincts k).filter (fun S ↦ ∀ i ∈ S.parts, i ≤ n + 1)).filter
        (fun S ↦ n + 1 ∈ S.parts), invPartProd S =
      ∑ T ∈ (Nat.Partition.distincts (k - (n + 1))).filter (fun T ↦ ∀ i ∈ T.parts, i ≤ n),
        (n + 1 : ℚ)⁻¹ * invPartProd T := by
  refine Finset.sum_bij
    (fun S hS ↦ Nat.Partition.partitionWithPartEquiv (Nat.succ_pos n) hk
      ⟨S, (Finset.mem_filter.mp hS).2⟩)
    (fun S hS ↦ ?_) (fun S₁ h₁ S₂ h₂ heq ↦ ?_) (fun T hT ↦ ?_) (fun S hS ↦ ?_)
  · have hS1 := Finset.mem_filter.mp hS
    have hS2 := Finset.mem_filter.mp hS1.1
    have hnodup : S.parts.Nodup := (Finset.mem_filter.mp hS2.1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [Nat.Partition.partitionWithPartEquiv_apply_parts]
      exact hnodup.erase (n + 1)
    · intro i hi
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
      obtain ⟨hne, hiS⟩ := (Multiset.Nodup.mem_erase_iff hnodup).mp hi
      have hi_le := hS2.2 i hiS
      omega
  · exact congrArg Subtype.val
      ((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos n) hk).injective heq)
  · have hT1 := Finset.mem_filter.mp hT
    have hnodup : T.parts.Nodup := (Finset.mem_filter.mp hT1.1).2
    let S := (Nat.Partition.partitionWithPartEquiv (Nat.succ_pos n) hk).symm T
    have hS_parts : S.1.parts = (n + 1) ::ₘ T.parts :=
      Nat.Partition.partitionWithPartEquiv_symm_apply_parts (Nat.succ_pos n) hk T
    have hnot : n + 1 ∉ T.parts := fun hmem ↦ by
      have := hT1.2 (n + 1) hmem
      omega
    refine ⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, S.2⟩, ?_⟩
    · rw [hS_parts]
      exact Multiset.nodup_cons.mpr ⟨hnot, hnodup⟩
    · intro i hi
      rw [hS_parts, Multiset.mem_cons] at hi
      rcases hi with rfl | hiT
      · exact le_rfl
      · exact (hT1.2 i hiT).trans (Nat.le_succ n)
    · exact (Nat.Partition.partitionWithPartEquiv (Nat.succ_pos n) hk).apply_symm_apply T
  · have hS1 := Finset.mem_filter.mp hS
    have hS2 := Finset.mem_filter.mp hS1.1
    have hnodup : S.parts.Nodup := (Finset.mem_filter.mp hS2.1).2
    let T := Nat.Partition.partitionWithPartEquiv (Nat.succ_pos n) hk ⟨S, hS1.2⟩
    have hT_parts : T.parts = S.parts.erase (n + 1) :=
      Nat.Partition.partitionWithPartEquiv_apply_parts (Nat.succ_pos n) hk ⟨S, hS1.2⟩
    have hT_toFinset : T.parts.toFinset = S.parts.toFinset.erase (n + 1) := by
      ext j
      rw [Finset.mem_erase, Multiset.mem_toFinset, Multiset.mem_toFinset, hT_parts]
      exact Multiset.Nodup.mem_erase_iff hnodup
    rw [invPartProd_def, invPartProd_def]
    change (∏ i ∈ S.parts.toFinset, (i : ℚ))⁻¹ =
      (n + 1 : ℚ)⁻¹ * (∏ i ∈ T.parts.toFinset, (i : ℚ))⁻¹
    rw [hT_toFinset]
    have hprod : ∏ i ∈ S.parts.toFinset, (i : ℚ) =
        (n + 1 : ℚ) * ∏ i ∈ S.parts.toFinset.erase (n + 1), (i : ℚ) := by
      have h0 := Finset.mul_prod_erase S.parts.toFinset (fun i ↦ (i : ℚ))
        (Multiset.mem_toFinset.mpr hS1.2)
      rw [Nat.cast_add, Nat.cast_one] at h0
      exact h0.symm
    rw [hprod, mul_inv, mul_comm ((n + 1 : ℚ)⁻¹)]

/-- Combinatorial interpretation of `q_n(k)`: number of partitions of `k` into distinct positive
parts all at most `n`. -/
theorem qFiniteSeq_eq_card_distincts_le (n k : ℕ) :
    qFiniteSeq n k = #((Nat.Partition.distincts k).filter fun S ↦ ∀ i ∈ S.parts, i ≤ n) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [qFiniteSeq_zero_zero, filter_distincts_le_zero_zero, Finset.card_singleton]
    | succ k =>
      rw [qFiniteSeq_zero_succ, filter_distincts_le_zero_of_pos (Nat.succ_pos k),
        Finset.card_empty]
  | succ n ih =>
    let V := (Nat.Partition.distincts k).filter fun S ↦ ∀ i ∈ S.parts, i ≤ n + 1
    have hsplit : #(V.filter (fun S ↦ n + 1 ∈ S.parts)) +
        #(V.filter (fun S ↦ n + 1 ∉ S.parts)) = #V :=
      Finset.card_filter_add_card_filter_not (s := V) (p := fun S ↦ n + 1 ∈ S.parts)
    have hnot : #(V.filter (fun S ↦ n + 1 ∉ S.parts)) = qFiniteSeq n k := by
      rw [filter_distincts_le_succ_not_mem, ih k]
    have hmem : #(V.filter (fun S ↦ n + 1 ∈ S.parts)) =
        if n + 1 ≤ k then qFiniteSeq n (k - (n + 1)) else 0 := by
      by_cases hk : n + 1 ≤ k
      · rw [ite_eq_left hk, ih (k - (n + 1))]
        exact filter_distincts_le_succ_mem_card hk
      · rw [ite_eq_right hk, filter_distincts_le_succ_mem_eq_empty (Nat.lt_of_not_ge hk),
          Finset.card_empty]
    rw [qFiniteSeq_succ_apply, ← hsplit, hnot, hmem, add_comm]

/-- Combinatorial interpretation of `r_n(k)`: sum of inverse part products over partitions of `k`
into distinct positive parts all at most `n`. -/
theorem rFiniteSeq_eq_sum_distincts_le (n k : ℕ) :
    rFiniteSeq n k =
      ∑ S ∈ (Nat.Partition.distincts k).filter (fun S ↦ ∀ i ∈ S.parts, i ≤ n),
        invPartProd S := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [rFiniteSeq_zero_zero, filter_distincts_le_zero_zero, Finset.sum_singleton,
        invPartProd_zero]
    | succ k =>
      rw [rFiniteSeq_zero_succ, filter_distincts_le_zero_of_pos (Nat.succ_pos k),
        Finset.sum_empty]
  | succ n ih =>
    let V := (Nat.Partition.distincts k).filter fun S ↦ ∀ i ∈ S.parts, i ≤ n + 1
    have hsplit : ∑ S ∈ V.filter (fun S ↦ n + 1 ∈ S.parts), invPartProd S +
        ∑ S ∈ V.filter (fun S ↦ n + 1 ∉ S.parts), invPartProd S = ∑ S ∈ V, invPartProd S :=
      Finset.sum_filter_add_sum_filter_not (s := V) (p := fun S ↦ n + 1 ∈ S.parts)
        invPartProd
    have hnot : ∑ S ∈ V.filter (fun S ↦ n + 1 ∉ S.parts), invPartProd S = rFiniteSeq n k := by
      rw [filter_distincts_le_succ_not_mem, ih k]
    have hmem : ∑ S ∈ V.filter (fun S ↦ n + 1 ∈ S.parts), invPartProd S =
        if n + 1 ≤ k then (n + 1 : ℚ)⁻¹ * rFiniteSeq n (k - (n + 1)) else 0 := by
      by_cases hk : n + 1 ≤ k
      · rw [ite_eq_left hk, ih (k - (n + 1)), Finset.mul_sum]
        exact filter_distincts_le_succ_mem_sum hk
      · rw [ite_eq_right hk, filter_distincts_le_succ_mem_eq_empty (Nat.lt_of_not_ge hk),
          Finset.sum_empty]
    rw [rFiniteSeq_succ_apply, ← hsplit, hnot, hmem, add_comm]

/-- For all `n` and `k`, `q_n(k) ≤ q(k)`. -/
theorem qFiniteSeq_le_qSeq (n k : ℕ) : qFiniteSeq n k ≤ qSeq k := by
  rw [qFiniteSeq_eq_card_distincts_le, qSeq_def]
  exact Finset.card_filter_le _ _

/-- For all `n` and `k`, `0 ≤ r_n(k)`. -/
theorem rFiniteSeq_nonneg (n k : ℕ) : 0 ≤ rFiniteSeq n k := by
  rw [rFiniteSeq_eq_sum_distincts_le]
  exact Finset.sum_nonneg fun S _ ↦ (invPartProd_pos S).le

/-- For all `n` and `k`, `r_n(k) ≤ r(k)`. -/
theorem rFiniteSeq_le_rSeq (n k : ℕ) : rFiniteSeq n k ≤ rSeq k := by
  rw [rFiniteSeq_eq_sum_distincts_le, rSeq_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun S _ _ ↦ (invPartProd_pos S).le

/-- For all `n` and `k`, `r_n(k) ≤ 1`. -/
theorem rFiniteSeq_le_one (n k : ℕ) : rFiniteSeq n k ≤ 1 :=
  (rFiniteSeq_le_rSeq n k).trans (rSeq_le_one k)

/-! ### Basic Stabilization, Degree Vanishing, and Sum Identities -/

/-- When `k ≤ n`, `q_n(k) = q(k)`. -/
theorem qFiniteSeq_eq_qSeq_of_le {n k : ℕ} (hk : k ≤ n) : qFiniteSeq n k = qSeq k := by
  rw [qFiniteSeq_eq_card_distincts_le, qSeq_def, Finset.filter_true_of_mem]
  intro S _ i hi
  exact (Nat.Partition.le_of_mem_parts hi).trans hk

/-- When `k ≤ n`, `r_n(k) = r(k)`. -/
theorem rFiniteSeq_eq_rSeq_of_le {n k : ℕ} (hk : k ≤ n) : rFiniteSeq n k = rSeq k := by
  rw [rFiniteSeq_eq_sum_distincts_le, rSeq_def, Finset.filter_true_of_mem]
  intro S _ i hi
  exact (Nat.Partition.le_of_mem_parts hi).trans hk

private theorem sum_range_add_one (n : ℕ) : ∑ j ∈ Finset.range n, (j + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : n * (n + 1) / 2 * 2 = n * (n + 1) :=
      Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
    have heq : (n + 1) * (n + 1 + 1) = (n * (n + 1) / 2 + (n + 1)) * 2 := by
      calc
        (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by ring
        _ = n * (n + 1) / 2 * 2 + (n + 1) * 2 := by rw [h2]
        _ = (n * (n + 1) / 2 + (n + 1)) * 2 := by ring
    rw [heq, Nat.mul_div_cancel _ (by decide)]

private theorem natDegree_prod_one_add_C_mul_X_pow_le {R : Type*} [CommSemiring R]
    (c : ℕ → R) (n : ℕ) :
    (∏ j ∈ Finset.range n, (1 + Polynomial.C (c j) * Polynomial.X ^ (j + 1))).natDegree ≤
      n * (n + 1) / 2 := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ j ∈ Finset.range n, (1 + Polynomial.C (c j) * Polynomial.X ^ (j + 1)).natDegree
        ≤ ∑ j ∈ Finset.range n, (j + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ (Polynomial.natDegree_add_le _ _).trans ?_
          rw [Polynomial.natDegree_one, Nat.zero_max]
          exact Polynomial.natDegree_C_mul_X_pow_le _ _
    _ = n * (n + 1) / 2 := sum_range_add_one n

private theorem natDegree_QNatPoly_le (n : ℕ) :
    (∏ j ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℕ) ^ (j + 1))).natDegree ≤
      n * (n + 1) / 2 := by
  have h := natDegree_prod_one_add_C_mul_X_pow_le (R := ℕ) (fun _ ↦ (1 : ℕ)) n
  simpa only [Polynomial.C_1, one_mul] using h

private theorem natDegree_RPoly_le (n : ℕ) : (RPoly n).natDegree ≤ n * (n + 1) / 2 := by
  rw [RPoly_def]
  exact natDegree_prod_one_add_C_mul_X_pow_le (R := ℚ) (fun j ↦ (j + 1 : ℚ)⁻¹) n

/-- Vanishing above the triangular degree: `q_n(k) = 0` for `n * (n + 1) / 2 < k`. -/
theorem qFiniteSeq_eq_zero_of_gt {n k : ℕ} (hk : n * (n + 1) / 2 < k) : qFiniteSeq n k = 0 := by
  rw [qFiniteSeq_def]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_QNatPoly_le n).trans_lt hk)

/-- Vanishing above the triangular degree: `r_n(k) = 0` for `n * (n + 1) / 2 < k`. -/
theorem rFiniteSeq_eq_zero_of_gt {n k : ℕ} (hk : n * (n + 1) / 2 < k) : rFiniteSeq n k = 0 := by
  rw [rFiniteSeq_def]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_RPoly_le n).trans_lt hk)

/-- Evaluation of `QPoly n` at `1`: `Q_n(1) = 2^n`. -/
theorem QPoly_eval_one (n : ℕ) : (QPoly n).eval 1 = (2 : ℚ) ^ n := by
  rw [QPoly_def, Polynomial.eval_prod]
  have hfac : ∀ k ∈ Finset.range n,
      (1 + (Polynomial.X : Polynomial ℚ) ^ (k + 1)).eval 1 = (2 : ℚ) := fun k _ ↦ by
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow]
    norm_num
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]

/-- Finite row sum of `q_n(k)` up to `N ≥ n * (n + 1) / 2` equals `2^n`. -/
theorem sum_qFiniteSeq_eq_two_pow {n N : ℕ} (hN : n * (n + 1) / 2 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), qFiniteSeq n k = 2 ^ n := by
  let P : Polynomial ℕ := ∏ j ∈ Finset.range n, (1 + Polynomial.X ^ (j + 1))
  have hdeg : P.natDegree < N + 1 :=
    Nat.lt_succ_iff.mpr ((natDegree_QNatPoly_le n).trans hN)
  have heval1 : P.eval 1 = ∑ k ∈ Finset.range (N + 1), qFiniteSeq n k := by
    rw [Polynomial.eval_eq_sum_range' hdeg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, qFiniteSeq_def]
  have heval2 : P.eval 1 = 2 ^ n := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.prod_const, Finset.card_range,
      Nat.reduceAdd]
  exact heval1.symm.trans heval2

/-- Total series sum of `q_n(k)` over `k : ℕ` equals `2^n`. -/
theorem tsum_qFiniteSeq_eq_two_pow (n : ℕ) : ∑' k : ℕ, qFiniteSeq n k = 2 ^ n := by
  let N := n * (n + 1) / 2
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · exact sum_qFiniteSeq_eq_two_pow le_rfl
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    exact qFiniteSeq_eq_zero_of_gt (Nat.lt_of_succ_le hk)

/-- Evaluation of `RPoly n` at `1`: `R_n(1) = n + 1`. -/
theorem RPoly_eval_one (n : ℕ) : (RPoly n).eval 1 = (n : ℚ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [RPoly_succ, Polynomial.eval_mul, ih, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      mul_one]
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

/-- Finite row sum of `r_n(k)` up to `N ≥ n * (n + 1) / 2` equals `n + 1`. -/
theorem sum_rFiniteSeq_eq_succ {n N : ℕ} (hN : n * (n + 1) / 2 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), rFiniteSeq n k = (n : ℚ) + 1 := by
  have hdeg : (RPoly n).natDegree < N + 1 :=
    Nat.lt_succ_iff.mpr ((natDegree_RPoly_le n).trans hN)
  have heval : (RPoly n).eval 1 = ∑ k ∈ Finset.range (N + 1), rFiniteSeq n k := by
    rw [Polynomial.eval_eq_sum_range' hdeg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, rFiniteSeq_def]
  exact heval.symm.trans (RPoly_eval_one n)

/-- Total series sum of `r_n(k)` over `k : ℕ` equals `n + 1`. -/
theorem tsum_rFiniteSeq_eq_succ (n : ℕ) : ∑' k : ℕ, rFiniteSeq n k = (n : ℚ) + 1 := by
  let N := n * (n + 1) / 2
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · exact sum_rFiniteSeq_eq_succ le_rfl
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    exact rFiniteSeq_eq_zero_of_gt (Nat.lt_of_succ_le hk)

/-! ### Row-by-Row Recurrence Relations -/

/-- When `k < n`, `q_n(k) = q_{n-1}(k)`. -/
theorem qFiniteSeq_eq_pred_of_lt {n k : ℕ} (hk : k < n) :
    qFiniteSeq n k = qFiniteSeq (n - 1) k := by
  cases n with
  | zero => exact (Nat.not_lt_zero k hk).elim
  | succ n =>
    rw [qFiniteSeq_succ_apply, ite_eq_right (Nat.not_le_of_gt hk), add_zero, Nat.succ_sub_one]

/-- Full recurrence for `q_n(k)` when `0 < n ≤ k`:
`q_n(k) = ∑_{j=0}^{n-1} q_j(k - (j + 1))`. -/
theorem qFiniteSeq_recur_of_le {n k : ℕ} (hn : 0 < n) (hk : n ≤ k) :
    qFiniteSeq n k = ∑ j ∈ Finset.range n, qFiniteSeq j (k - (j + 1)) := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n ih =>
    rw [qFiniteSeq_succ_apply, ite_eq_left hk, Finset.sum_range_succ]
    congr 1
    cases n with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact qFiniteSeq_zero_of_pos hk
    | succ n =>
      exact ih (Nat.succ_pos n) (Nat.le_of_succ_le hk)

/-- When `k < n`, `r_n(k) = r_{n-1}(k)`. -/
theorem rFiniteSeq_eq_pred_of_lt {n k : ℕ} (hk : k < n) :
    rFiniteSeq n k = rFiniteSeq (n - 1) k := by
  cases n with
  | zero => exact (Nat.not_lt_zero k hk).elim
  | succ n =>
    rw [rFiniteSeq_succ_apply, ite_eq_right (Nat.not_le_of_gt hk), add_zero, Nat.succ_sub_one]

/-- Full recurrence for `r_n(k)` when `0 < n ≤ k`:
`r_n(k) = ∑_{j=0}^{n-1} (j + 1)⁻¹ * r_j(k - (j + 1))`. -/
theorem rFiniteSeq_recur_of_le {n k : ℕ} (hn : 0 < n) (hk : n ≤ k) :
    rFiniteSeq n k = ∑ j ∈ Finset.range n, (j + 1 : ℚ)⁻¹ * rFiniteSeq j (k - (j + 1)) := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n ih =>
    rw [rFiniteSeq_succ_apply, ite_eq_left hk, Finset.sum_range_succ]
    congr 1
    cases n with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact rFiniteSeq_zero_of_pos hk
    | succ n =>
      exact ih (Nat.succ_pos n) (Nat.le_of_succ_le hk)

/-! ### Exact Table Computations for `0 ≤ n ≤ 5` and `0 ≤ k ≤ 16` -/

/-- Computable step evaluator for `q_n(k)` matching `qFiniteSeq_zero_*` and
`qFiniteSeq_succ_apply`. -/
def qTableEval : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k => qTableEval n k + if n + 1 ≤ k then qTableEval n (k - (n + 1)) else 0

/-- Agreement between the computable evaluator `qTableEval n k` and `qFiniteSeq n k`. -/
theorem qTableEval_eq (n k : ℕ) : qTableEval n k = qFiniteSeq n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [qTableEval]
    | succ k => simp [qTableEval]
  | succ n ih =>
    rw [qTableEval, qFiniteSeq_succ_apply, ih k]
    split_ifs
    · rw [ih (k - (n + 1))]
    · rfl

/-- Computable step evaluator for `r_n(k)` matching `rFiniteSeq_zero_*` and
`rFiniteSeq_succ_apply`. -/
def rTableEval : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k =>
    rTableEval n k + if n + 1 ≤ k then (n + 1 : ℚ)⁻¹ * rTableEval n (k - (n + 1)) else 0

/-- Agreement between the computable evaluator `rTableEval n k` and `rFiniteSeq n k`. -/
theorem rTableEval_eq (n k : ℕ) : rTableEval n k = rFiniteSeq n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [rTableEval]
    | succ k => simp [rTableEval]
  | succ n ih =>
    rw [rTableEval, rFiniteSeq_succ_apply, ih k]
    split_ifs
    · rw [ih (k - (n + 1))]
    · rfl

/-- Exact values of `q_n(k)` for `0 ≤ n ≤ 5` and `0 ≤ k ≤ 16`. -/
theorem table_field_q :
    (List.ofFn fun k : Fin 17 ↦ qFiniteSeq 0 k.1) =
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      (List.ofFn fun k : Fin 17 ↦ qFiniteSeq 1 k.1) =
        [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      (List.ofFn fun k : Fin 17 ↦ qFiniteSeq 2 k.1) =
        [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      (List.ofFn fun k : Fin 17 ↦ qFiniteSeq 3 k.1) =
        [1, 1, 1, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      (List.ofFn fun k : Fin 17 ↦ qFiniteSeq 4 k.1) =
        [1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0] ∧
      (List.ofFn fun k : Fin 17 ↦ qFiniteSeq 5 k.1) =
        [1, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 0] := by
  simp_rw [← qTableEval_eq]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact values of `r_n(k)` for `0 ≤ n ≤ 5` and `0 ≤ k ≤ 16`. -/
theorem table_field_r :
    (List.ofFn fun k : Fin 17 ↦ rFiniteSeq 0 k.1) =
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      (List.ofFn fun k : Fin 17 ↦ rFiniteSeq 1 k.1) =
        [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      (List.ofFn fun k : Fin 17 ↦ rFiniteSeq 2 k.1) =
        [1, 1, 1 / 2, 1 / 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      (List.ofFn fun k : Fin 17 ↦ rFiniteSeq 3 k.1) =
        [1, 1, 1 / 2, 5 / 6, 1 / 3, 1 / 6, 1 / 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      (List.ofFn fun k : Fin 17 ↦ rFiniteSeq 4 k.1) =
        [1, 1, 1 / 2, 5 / 6, 7 / 12, 5 / 12, 7 / 24, 5 / 24, 1 / 12, 1 / 24, 1 / 24,
          0, 0, 0, 0, 0, 0] ∧
      (List.ofFn fun k : Fin 17 ↦ rFiniteSeq 5 k.1) =
        [1, 1, 1 / 2, 5 / 6, 7 / 12, 37 / 60, 59 / 120, 37 / 120, 1 / 4, 19 / 120, 1 / 8,
          7 / 120, 1 / 24, 1 / 60, 1 / 120, 1 / 120, 0] := by
  simp_rw [← rTableEval_eq]
  simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, List.ofFn_zero,
    rTableEval]
  norm_num [rTableEval]

end Papers.arxiv_1904_07808
