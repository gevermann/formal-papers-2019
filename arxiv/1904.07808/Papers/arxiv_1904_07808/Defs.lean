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

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Rat

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Distinct-Part Partitions and Generating Functions for $\prod_{k=1}^\infty (1 + x^k / k)$

This module formalizes the combinatorial definitions and formal ordinary generating functions from
Andreas B. G. Blobel, *An Asymptotic Form of the Generating Function
$\prod_{k=1}^\infty (1 + x^k / k)$* (`arXiv:1904.07808v1`):

- the inverse part-product weight $\mathrm{ip}(S) = \bigl(\prod_{i \in S} i\bigr)^{-1}$ on
  partitions (`Papers.arxiv_1904_07808.invPartProd`) and the canonical bijection identifying
  distinct-part
  partitions of $k$ with subsets $S \subseteq \{1, \dots, k\}$ summing to $k$;
- the distinct-part partition counter `Papers.arxiv_1904_07808.qSeq` and inverse-product sum
  `Papers.arxiv_1904_07808.rSeq`, together with the uniform elementary bound $0 < r(k) \le 1$;
- the formal power series `Papers.arxiv_1904_07808.QPowerSeries` and
  `Papers.arxiv_1904_07808.RPowerSeries` and their
  Euler-type infinite-product factorizations over $\mathbb{Q}$ and $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_1904_07808.invPartProd` , `Papers.arxiv_1904_07808.invPartProd_def` ,
  `Papers.arxiv_1904_07808.invPartProd_zero` ,
  `Papers.arxiv_1904_07808.invPartProd_pos`, `Papers.arxiv_1904_07808.invPartProd_le_one`,
  `Papers.arxiv_1904_07808.invPartProd_eq_parts_prod_inv` ,
  `Papers.arxiv_1904_07808.sum_toFinset_eq_of_mem_distincts` ,
  `Papers.arxiv_1904_07808.distinctsEquivSubset` ,
  `Papers.arxiv_1904_07808.distinctsEquivSubset_apply_val` ,
  `Papers.arxiv_1904_07808.distinctsEquivSubset_symm_apply_val`
- `Papers.arxiv_1904_07808.qSeq` , `Papers.arxiv_1904_07808.qSeq_def` ,
  `Papers.arxiv_1904_07808.qSeq_pos` ,
  `Papers.arxiv_1904_07808.qSeq_eq_card_filter` , `Papers.arxiv_1904_07808.qSeq_zero` ,
  `Papers.arxiv_1904_07808.qSeq_one` ,
  `Papers.arxiv_1904_07808.qSeq_two`, `Papers.arxiv_1904_07808.qSeq_three`
- `Papers.arxiv_1904_07808.rSeq` , `Papers.arxiv_1904_07808.rSeq_def` ,
  `Papers.arxiv_1904_07808.rSeq_zero` ,
  `Papers.arxiv_1904_07808.rSeq_eq_sum_filter` , `Papers.arxiv_1904_07808.rSeq_nonneg` ,
  `Papers.arxiv_1904_07808.rSeq_pos` ,
  `Papers.arxiv_1904_07808.rSeq_le_one` , `Papers.arxiv_1904_07808.rSeq_le_qSeq` ,
  `Papers.arxiv_1904_07808.rSeq_one` ,
  `Papers.arxiv_1904_07808.rSeq_two`, `Papers.arxiv_1904_07808.rSeq_three`
- `Papers.arxiv_1904_07808.QPowerSeries`, `Papers.arxiv_1904_07808.RPowerSeries`,
  `Papers.arxiv_1904_07808.hasProd_QPowerSeries`, `Papers.arxiv_1904_07808.QPowerSeries_eq_tprod`,
  `Papers.arxiv_1904_07808.hasProd_RPowerSeries`, `Papers.arxiv_1904_07808.RPowerSeries_eq_tprod`,
  `Papers.arxiv_1904_07808.hasProd_QPowerSeries_real` ,
  `Papers.arxiv_1904_07808.hasProd_RPowerSeries_real`

## Source correspondence

Corresponds to `BlobelPapers.arxiv_1904_07808.tex` (lines 70–103):
- `Eq. (1a)` : `Papers.arxiv_1904_07808.RPowerSeries` ,
  `Papers.arxiv_1904_07808.hasProd_RPowerSeries` ,
  `Papers.arxiv_1904_07808.RPowerSeries_eq_tprod` ,
  `Papers.arxiv_1904_07808.hasProd_RPowerSeries_real` .
- `Eq. (1b)` : `Papers.arxiv_1904_07808.QPowerSeries` ,
  `Papers.arxiv_1904_07808.hasProd_QPowerSeries` ,
  `Papers.arxiv_1904_07808.QPowerSeries_eq_tprod` ,
  `Papers.arxiv_1904_07808.hasProd_QPowerSeries_real` .
- `Eq. (2)`: `Papers.arxiv_1904_07808.sum_toFinset_eq_of_mem_distincts`,
  `Papers.arxiv_1904_07808.distinctsEquivSubset`.
- `Eq. (3)`: `Papers.arxiv_1904_07808.invPartProd`,
  `Papers.arxiv_1904_07808.invPartProd_eq_parts_prod_inv`.
- `Eqs. (4a)–(4b)`: `Papers.arxiv_1904_07808.rSeq`, `Papers.arxiv_1904_07808.rSeq_zero`,
  `Papers.arxiv_1904_07808.rSeq_def`, `Papers.arxiv_1904_07808.rSeq_eq_sum_filter`.
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_1904_07808

/-- The inverse of the product of the distinct parts of a partition `S : Nat.Partition k`. -/
def invPartProd {k : ℕ} (S : Nat.Partition k) : ℚ :=
  (∏ i ∈ S.parts.toFinset, (i : ℚ))⁻¹

/-- Definitional unfolding of `Papers.arxiv_1904_07808.invPartProd`. -/
theorem invPartProd_def {k : ℕ} (S : Nat.Partition k) :
    invPartProd S = (∏ i ∈ S.parts.toFinset, (i : ℚ))⁻¹ :=
  rfl

/-- For the unique partition of `0`, the inverse part product is `1`. -/
@[simp, grind =]
theorem invPartProd_zero (S : Nat.Partition 0) : invPartProd S = 1 := by
  simp [invPartProd_def]

private theorem prod_toFinset_pos {k : ℕ} (S : Nat.Partition k) :
    0 < ∏ i ∈ S.parts.toFinset, i :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ hi ↦
    (S.parts_pos (Multiset.mem_toFinset.mp hi)).ne')

/-- Every partition has strictly positive inverse part product. -/
theorem invPartProd_pos {k : ℕ} (S : Nat.Partition k) : 0 < invPartProd S := by
  rw [invPartProd_def, inv_pos, ← Nat.cast_prod]
  exact Nat.cast_pos.mpr (prod_toFinset_pos S)

/-- Every partition has inverse part product at most `1`. -/
theorem invPartProd_le_one {k : ℕ} (S : Nat.Partition k) : invPartProd S ≤ 1 := by
  rw [invPartProd_def, ← Nat.cast_prod]
  exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (prod_toFinset_pos S))

/-- When `S` has distinct parts, `invPartProd S` equals `(S.parts.prod : ℚ)⁻¹`. -/
theorem invPartProd_eq_parts_prod_inv {k : ℕ} {S : Nat.Partition k}
    (hS : S ∈ Nat.Partition.distincts k) : invPartProd S = (S.parts.prod : ℚ)⁻¹ := by
  have hnodup : S.parts.Nodup := (Finset.mem_filter.mp hS).2
  rw [invPartProd_def, ← Nat.cast_prod]
  congr 2
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val, hnodup.dedup]

/-- For a partition `S` with distinct parts summing to `k`, the sum of the underlying `Finset`
of parts equals `k`. -/
theorem sum_toFinset_eq_of_mem_distincts {k : ℕ} {S : Nat.Partition k}
    (hS : S ∈ Nat.Partition.distincts k) : ∑ i ∈ S.parts.toFinset, i = k := by
  have hnodup : S.parts.Nodup := (Finset.mem_filter.mp hS).2
  rw [Finset.sum_eq_multiset_sum, Multiset.map_id', Multiset.toFinset_val, hnodup.dedup,
    S.parts_sum]

/-- Bijection identifying partitions of `k` into distinct parts (`Nat.Partition.distincts k`)
with subsets `s ⊆ Finset.Icc 1 k` whose sum is `k`. -/
def distinctsEquivSubset (k : ℕ) :
    {S : Nat.Partition k // S ∈ Nat.Partition.distincts k} ≃
      {s : Finset ℕ // s ∈ (Finset.Icc 1 k).powerset.filter (fun s ↦ ∑ i ∈ s, i = k)} where
  toFun S :=
    ⟨S.1.parts.toFinset, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr fun i hi ↦ Finset.mem_Icc.mpr
          ⟨S.1.parts_pos (Multiset.mem_toFinset.mp hi),
           Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hi)⟩,
        sum_toFinset_eq_of_mem_distincts S.2⟩⟩
  invFun s :=
    let hs := Finset.mem_filter.mp s.2
    let hsub : s.1 ⊆ Finset.Icc 1 k := Finset.mem_powerset.mp hs.1
    ⟨⟨s.1.val, fun hi ↦ (Finset.mem_Icc.mp (hsub hi)).1,
      by rw [Finset.sum_val]; exact hs.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.1.nodup⟩⟩
  left_inv S := by
    apply Subtype.ext
    ext1
    have hnodup : S.1.parts.Nodup := (Finset.mem_filter.mp S.2).2
    change S.1.parts.toFinset.val = S.1.parts
    rw [Multiset.toFinset_val, hnodup.dedup]
  right_inv s := by
    apply Subtype.ext
    ext x
    simp

/-- Forward projection of `distinctsEquivSubset k` onto the finset of parts. -/
@[simp]
theorem distinctsEquivSubset_apply_val {k : ℕ}
    (S : {S : Nat.Partition k // S ∈ Nat.Partition.distincts k}) :
    (distinctsEquivSubset k S).1 = S.1.parts.toFinset :=
  rfl

/-- Inverse projection of `distinctsEquivSubset k` onto partition parts. -/
@[simp]
theorem distinctsEquivSubset_symm_apply_val {k : ℕ}
    (s : {s : Finset ℕ // s ∈ (Finset.Icc 1 k).powerset.filter (fun s ↦ ∑ i ∈ s, i = k)}) :
    ((distinctsEquivSubset k).symm s).1.parts = s.1.val :=
  rfl

/-- Number `q(k)` of partitions of `k` into distinct positive parts. -/
def qSeq (k : ℕ) : ℕ :=
  #(Nat.Partition.distincts k)

/-- Definitional unfolding of `Papers.arxiv_1904_07808.qSeq`. -/
theorem qSeq_def (k : ℕ) : qSeq k = #(Nat.Partition.distincts k) :=
  rfl

private theorem indiscrete_mem_distincts (k : ℕ) :
    Nat.Partition.indiscrete k ∈ Nat.Partition.distincts k := by
  rw [Nat.Partition.distincts, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [Nat.Partition.indiscrete_parts hk]
    exact Multiset.nodup_singleton k

/-- For every `k : ℕ`, there is at least one partition of `k` into distinct parts (`q(k) > 0`). -/
theorem qSeq_pos (k : ℕ) : 0 < qSeq k := by
  rw [qSeq_def]
  exact Finset.card_pos.mpr ⟨Nat.Partition.indiscrete k, indiscrete_mem_distincts k⟩

/-- Sum `r(k)` of `invPartProd S` over all partitions `S` of `k` into distinct positive parts. -/
def rSeq (k : ℕ) : ℚ :=
  ∑ S ∈ Nat.Partition.distincts k, invPartProd S

/-- Definitional unfolding of `Papers.arxiv_1904_07808.rSeq`. -/
theorem rSeq_def (k : ℕ) : rSeq k = ∑ S ∈ Nat.Partition.distincts k, invPartProd S :=
  rfl

/-- Subset-filter formula for `q(k)`: number of subsets `S ⊆ {1, ..., k}` summing to `k`. -/
theorem qSeq_eq_card_filter (k : ℕ) :
    qSeq k = #((Finset.Icc 1 k).powerset.filter (fun s ↦ ∑ i ∈ s, i = k)) := by
  rw [qSeq_def, ← Fintype.card_coe (Nat.Partition.distincts k),
    ← Fintype.card_coe ((Finset.Icc 1 k).powerset.filter (fun s ↦ ∑ i ∈ s, i = k))]
  exact Fintype.card_congr (distinctsEquivSubset k)

/-- Subset-filter formula for `r(k)`: sum of `(∏ i ∈ S, i)⁻¹` over subsets `S ⊆ {1, ..., k}`
summing to `k`. -/
theorem rSeq_eq_sum_filter (k : ℕ) :
    rSeq k =
      ∑ s ∈ (Finset.Icc 1 k).powerset.filter (fun s ↦ ∑ i ∈ s, i = k),
        (∏ i ∈ s, (i : ℚ))⁻¹ := by
  rw [rSeq_def, ← Finset.sum_coe_sort (Nat.Partition.distincts k),
    ← Finset.sum_coe_sort ((Finset.Icc 1 k).powerset.filter (fun s ↦ ∑ i ∈ s, i = k))]
  refine Fintype.sum_equiv (distinctsEquivSubset k) _ _ fun S ↦ ?_
  rw [invPartProd_def, distinctsEquivSubset_apply_val]

/-- At `k = 0`, `r(0) = 1`. -/
@[simp, grind =]
theorem rSeq_zero : rSeq 0 = 1 := by
  rw [rSeq_eq_sum_filter]
  have h : (Finset.Icc 1 0).powerset.filter (fun s ↦ ∑ i ∈ s, i = 0) = {∅} := by decide
  rw [h]
  norm_num

/-- For every `k : ℕ`, `0 ≤ r(k)`. -/
theorem rSeq_nonneg (k : ℕ) : 0 ≤ rSeq k :=
  Finset.sum_nonneg fun S _ ↦ (invPartProd_pos S).le

/-- For every `k : ℕ`, `0 < r(k)`. -/
theorem rSeq_pos (k : ℕ) : 0 < rSeq k :=
  Finset.sum_pos (fun S _ ↦ invPartProd_pos S)
    ⟨Nat.Partition.indiscrete k, indiscrete_mem_distincts k⟩

/-- For every `k : ℕ`, `r(k) ≤ q(k)`. -/
theorem rSeq_le_qSeq (k : ℕ) : rSeq k ≤ (qSeq k : ℚ) := by
  rw [rSeq_def, qSeq_def]
  calc
    ∑ S ∈ Nat.Partition.distincts k, invPartProd S
        ≤ ∑ _S ∈ Nat.Partition.distincts k, (1 : ℚ) :=
          Finset.sum_le_sum fun S _ ↦ invPartProd_le_one S
    _ = (#(Nat.Partition.distincts k) : ℚ) := by simp

private theorem mul_invPartProd_eq_invPartProd_erase {k i : ℕ} {S : Nat.Partition k}
    (hS : S ∈ Nat.Partition.distincts k) (hi : i ∈ S.parts) :
    (i : ℚ) * invPartProd S =
      invPartProd (Nat.Partition.partitionWithPartEquiv (Nat.succ_le_of_lt (S.parts_pos hi))
        (Nat.Partition.le_of_mem_parts hi) ⟨S, hi⟩) := by
  have hnodup : S.parts.Nodup := (Finset.mem_filter.mp hS).2
  have hi_fin : i ∈ S.parts.toFinset := Multiset.mem_toFinset.mpr hi
  have hi_ne : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (S.parts_pos hi).ne'
  let T := Nat.Partition.partitionWithPartEquiv (Nat.succ_le_of_lt (S.parts_pos hi))
    (Nat.Partition.le_of_mem_parts hi) ⟨S, hi⟩
  have hT_parts : T.parts = S.parts.erase i :=
    Nat.Partition.partitionWithPartEquiv_apply_parts _ _ _
  have hT_toFinset : T.parts.toFinset = S.parts.toFinset.erase i := by
    ext j
    rw [Finset.mem_erase, Multiset.mem_toFinset, Multiset.mem_toFinset, hT_parts]
    exact Multiset.Nodup.mem_erase_iff hnodup
  rw [invPartProd_def, invPartProd_def, hT_toFinset]
  have hprod : ∏ j ∈ S.parts.toFinset, (j : ℚ) =
      (i : ℚ) * ∏ j ∈ S.parts.toFinset.erase i, (j : ℚ) :=
    (Finset.mul_prod_erase S.parts.toFinset (fun j ↦ (j : ℚ)) hi_fin).symm
  rw [hprod, mul_inv, ← mul_assoc, mul_inv_cancel₀ hi_ne, one_mul]

private theorem sum_filter_erase_le_rSeq {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ∑ S ∈ (Nat.Partition.distincts k).filter (fun S ↦ i ∈ S.parts),
      (if h : i ∈ S.parts then
        invPartProd (Nat.Partition.partitionWithPartEquiv hi1 hik ⟨S, h⟩)
      else 0) ≤ rSeq (k - i) := by
  let g : Nat.Partition k → Nat.Partition (k - i) := fun S ↦
    if h : i ∈ S.parts then Nat.Partition.partitionWithPartEquiv hi1 hik ⟨S, h⟩ else default
  let V := (Nat.Partition.distincts k).filter (fun S ↦ i ∈ S.parts)
  have hg_val : ∀ S ∈ V,
      (if h : i ∈ S.parts then
        invPartProd (Nat.Partition.partitionWithPartEquiv hi1 hik ⟨S, h⟩)
      else 0) = invPartProd (g S) := fun S hS ↦ by
    have hiS : i ∈ S.parts := (Finset.mem_filter.mp hS).2
    simp only [g, dite_eq_left hiS]
  have hg_mem : ∀ S ∈ V, g S ∈ Nat.Partition.distincts (k - i) := fun S hS ↦ by
    obtain ⟨hS_dist, hiS⟩ := Finset.mem_filter.mp hS
    have hnodup : S.parts.Nodup := (Finset.mem_filter.mp hS_dist).2
    simp only [g, dite_eq_left hiS, Nat.Partition.distincts, Finset.mem_filter,
      Finset.mem_univ, true_and, Nat.Partition.partitionWithPartEquiv_apply_parts]
    exact hnodup.erase i
  have hg_inj : Set.InjOn g V := fun S₁ h₁ S₂ h₂ heq ↦ by
    have hi₁ : i ∈ S₁.parts := (Finset.mem_filter.mp h₁).2
    have hi₂ : i ∈ S₂.parts := (Finset.mem_filter.mp h₂).2
    simp only [g, dite_eq_left hi₁, dite_eq_left hi₂] at heq
    exact congrArg Subtype.val ((Nat.Partition.partitionWithPartEquiv hi1 hik).injective heq)
  calc
    ∑ S ∈ V,
        (if h : i ∈ S.parts then
          invPartProd (Nat.Partition.partitionWithPartEquiv hi1 hik ⟨S, h⟩)
        else 0)
        = ∑ S ∈ V, invPartProd (g S) := Finset.sum_congr rfl hg_val
    _ = ∑ T ∈ V.image g, invPartProd T :=
        (Finset.sum_image (fun a ha b hb h ↦ hg_inj ha hb h)).symm
    _ ≤ ∑ T ∈ Nat.Partition.distincts (k - i), invPartProd T :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hg_mem)
          fun T _ _ ↦ (invPartProd_pos T).le
    _ = rSeq (k - i) := (rSeq_def (k - i)).symm

private theorem natCast_mul_rSeq_le_sum_Icc (k : ℕ) :
    (k : ℚ) * rSeq k ≤ ∑ i ∈ Finset.Icc 1 k, rSeq (k - i) := by
  rw [rSeq_def, Finset.mul_sum]
  have hS_rewrite : ∀ S ∈ Nat.Partition.distincts k,
      (k : ℚ) * invPartProd S =
        ∑ i ∈ Finset.Icc 1 k,
          if h : i ∈ S.parts then
            invPartProd (Nat.Partition.partitionWithPartEquiv (Nat.succ_le_of_lt (S.parts_pos h))
              (Nat.Partition.le_of_mem_parts h) ⟨S, h⟩)
          else 0 := by
    intro S hS
    have hsum_k : ∑ i ∈ S.parts.toFinset, (i : ℚ) = (k : ℚ) := by
      rw [← Nat.cast_sum, sum_toFinset_eq_of_mem_distincts hS]
    have hsub : S.parts.toFinset ⊆ Finset.Icc 1 k := fun i hi ↦
      Finset.mem_Icc.mpr ⟨S.parts_pos (Multiset.mem_toFinset.mp hi),
        Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hi)⟩
    rw [← hsum_k, Finset.sum_mul]
    calc
      ∑ i ∈ S.parts.toFinset, (i : ℚ) * invPartProd S
          = ∑ i ∈ S.parts.toFinset,
              if h : i ∈ S.parts then
                invPartProd (Nat.Partition.partitionWithPartEquiv
                  (Nat.succ_le_of_lt (S.parts_pos h))
                  (Nat.Partition.le_of_mem_parts h) ⟨S, h⟩)
              else 0 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi_parts : i ∈ S.parts := Multiset.mem_toFinset.mp hi
            rw [dite_eq_left hi_parts, mul_invPartProd_eq_invPartProd_erase hS hi_parts]
      _ = ∑ i ∈ Finset.Icc 1 k,
              if h : i ∈ S.parts then
                invPartProd (Nat.Partition.partitionWithPartEquiv
                  (Nat.succ_le_of_lt (S.parts_pos h))
                  (Nat.Partition.le_of_mem_parts h) ⟨S, h⟩)
              else 0 := by
            refine Finset.sum_subset hsub fun i _ hni ↦ ?_
            have hi_not : i ∉ S.parts := fun hmem ↦ hni (Multiset.mem_toFinset.mpr hmem)
            rw [dite_eq_right hi_not]
  calc
    ∑ S ∈ Nat.Partition.distincts k, (k : ℚ) * invPartProd S
        = ∑ S ∈ Nat.Partition.distincts k, ∑ i ∈ Finset.Icc 1 k,
            if h : i ∈ S.parts then
              invPartProd (Nat.Partition.partitionWithPartEquiv
                (Nat.succ_le_of_lt (S.parts_pos h))
                (Nat.Partition.le_of_mem_parts h) ⟨S, h⟩)
            else 0 := Finset.sum_congr rfl hS_rewrite
    _ = ∑ i ∈ Finset.Icc 1 k, ∑ S ∈ Nat.Partition.distincts k,
            if h : i ∈ S.parts then
              invPartProd (Nat.Partition.partitionWithPartEquiv
                (Nat.succ_le_of_lt (S.parts_pos h))
                (Nat.Partition.le_of_mem_parts h) ⟨S, h⟩)
            else 0 := Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.Icc 1 k, rSeq (k - i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
        have hstep :
            ∑ S ∈ Nat.Partition.distincts k,
                (if h : i ∈ S.parts then
                  invPartProd (Nat.Partition.partitionWithPartEquiv
                    (Nat.succ_le_of_lt (S.parts_pos h))
                    (Nat.Partition.le_of_mem_parts h) ⟨S, h⟩)
                else 0) =
              ∑ S ∈ (Nat.Partition.distincts k).filter (fun S ↦ i ∈ S.parts),
                (if h : i ∈ S.parts then
                  invPartProd (Nat.Partition.partitionWithPartEquiv hi1 hik ⟨S, h⟩)
                else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          by_cases hS : i ∈ S.parts
          · simp only [ite_eq_left hS, dite_eq_left hS]
          · simp only [ite_eq_right hS, dite_eq_right hS]
        rw [hstep]
        exact sum_filter_erase_le_rSeq hi1 hik

/-- For every `k : ℕ`, `r(k) ≤ 1`. -/
theorem rSeq_le_one (k : ℕ) : rSeq k ≤ 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hbound := natCast_mul_rSeq_le_sum_Icc k
      have hsum : ∑ i ∈ Finset.Icc 1 k, rSeq (k - i) ≤ (k : ℚ) := by
        calc
          ∑ i ∈ Finset.Icc 1 k, rSeq (k - i)
              ≤ ∑ _i ∈ Finset.Icc 1 k, (1 : ℚ) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
                exact ih (k - i) (Nat.sub_lt hk hi1)
          _ = (k : ℚ) := by simp
      have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr hk
      nlinarith

/-- Explicit evaluation `q(0) = 1`. -/
theorem qSeq_zero : qSeq 0 = 1 := by
  rw [qSeq_eq_card_filter]
  decide

/-- Explicit evaluation `q(1) = 1`. -/
theorem qSeq_one : qSeq 1 = 1 := by
  rw [qSeq_eq_card_filter]
  decide

/-- Explicit evaluation `q(2) = 1`. -/
theorem qSeq_two : qSeq 2 = 1 := by
  rw [qSeq_eq_card_filter]
  decide

/-- Explicit evaluation `q(3) = 2`. -/
theorem qSeq_three : qSeq 3 = 2 := by
  rw [qSeq_eq_card_filter]
  decide

/-- Explicit evaluation `r(1) = 1`. -/
theorem rSeq_one : rSeq 1 = 1 := by
  rw [rSeq_eq_sum_filter]
  have h : (Finset.Icc 1 1).powerset.filter (fun s ↦ ∑ i ∈ s, i = 1) = {{1}} := by decide
  rw [h]
  norm_num

/-- Explicit evaluation `r(2) = 1 / 2`. -/
theorem rSeq_two : rSeq 2 = 1 / 2 := by
  rw [rSeq_eq_sum_filter]
  have h : (Finset.Icc 1 2).powerset.filter (fun s ↦ ∑ i ∈ s, i = 2) = {{2}} := by decide
  rw [h]
  norm_num

/-- Explicit evaluation `r(3) = 5 / 6`. -/
theorem rSeq_three : rSeq 3 = 5 / 6 := by
  rw [rSeq_eq_sum_filter]
  have h : (Finset.Icc 1 3).powerset.filter (fun s ↦ ∑ i ∈ s, i = 3) = {{3}, {1, 2}} := by
    decide
  rw [h, Finset.sum_pair (by decide)]
  norm_num

/-- The formal ordinary generating series `Q(X) = ∑_{k=0}^∞ q(k) X^k` over `ℚ`. -/
noncomputable def QPowerSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ (qSeq k : ℚ)

/-- Definitional unfolding of `Papers.arxiv_1904_07808.QPowerSeries`. -/
theorem QPowerSeries_def :
    QPowerSeries = PowerSeries.mk (fun k ↦ (qSeq k : ℚ)) :=
  rfl

/-- The `k`-th coefficient of `QPowerSeries` is `(qSeq k : ℚ)`. -/
@[simp, grind =]
theorem coeff_QPowerSeries (k : ℕ) : PowerSeries.coeff k QPowerSeries = (qSeq k : ℚ) :=
  PowerSeries.coeff_mk k _

/-- The formal ordinary generating series `R(X) = ∑_{k=0}^∞ r(k) X^k` over `ℚ`. -/
noncomputable def RPowerSeries : PowerSeries ℚ :=
  PowerSeries.mk rSeq

/-- Definitional unfolding of `Papers.arxiv_1904_07808.RPowerSeries`. -/
theorem RPowerSeries_def : RPowerSeries = PowerSeries.mk rSeq :=
  rfl

/-- The `k`-th coefficient of `RPowerSeries` is `rSeq k`. -/
@[simp, grind =]
theorem coeff_RPowerSeries (k : ℕ) : PowerSeries.coeff k RPowerSeries = rSeq k :=
  PowerSeries.coeff_mk k rSeq

private theorem prod_toFinsupp_distinct_weight {R : Type*} [CommRing R] [Algebra ℚ R]
    {k : ℕ} (p : Nat.Partition k) :
    p.parts.toFinsupp.prod (fun i c ↦ if c = 1 then algebraMap ℚ R (i : ℚ)⁻¹ else 0) =
      if p ∈ Nat.Partition.distincts k then algebraMap ℚ R (invPartProd p) else 0 := by
  by_cases hp : p ∈ Nat.Partition.distincts k
  · rw [ite_eq_left hp]
    have hnodup : p.parts.Nodup := (Finset.mem_filter.mp hp).2
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    have hprod :
        ∏ x ∈ p.parts.toFinset,
            (if p.parts.toFinsupp x = 1 then algebraMap ℚ R (x : ℚ)⁻¹ else 0) =
          ∏ x ∈ p.parts.toFinset, algebraMap ℚ R (x : ℚ)⁻¹ := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx1 : p.parts.count x = 1 :=
        Nat.le_antisymm (Multiset.nodup_iff_count_le_one.mp hnodup x)
          (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx))
      simp [Multiset.toFinsupp_apply, hx1]
    rw [hprod, ← map_prod, invPartProd_def, Finset.prod_inv_distrib]
  · rw [ite_eq_right hp]
    have hnot : ¬ p.parts.Nodup := fun hnd ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
    rw [Multiset.nodup_iff_count_le_one, not_forall] at hnot
    obtain ⟨i, hi⟩ := hnot
    have hi_supp : i ∈ p.parts.toFinsupp.support := by
      rw [Multiset.toFinsupp_support, Multiset.mem_toFinset]
      exact Multiset.count_pos.mp (by omega)
    have hterm :
        (if p.parts.toFinsupp i = 1 then algebraMap ℚ R (i : ℚ)⁻¹ else 0) = 0 := by
      rw [Multiset.toFinsupp_apply, ite_eq_right (by omega)]
    exact Finset.prod_eq_zero hi_supp hterm

private theorem hasProd_QPowerSeries_over (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    HasProd (fun k : ℕ ↦ (1 + PowerSeries.X ^ (k + 1) : PowerSeries R))
      (PowerSeries.mk fun k ↦ (qSeq k : R)) := by
  have h := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted R (m := 2) (by decide)
  have hfac : ∀ i : ℕ,
      ∑ j ∈ Finset.range 2, (PowerSeries.X : PowerSeries R) ^ ((i + 1) * j) =
        1 + PowerSeries.X ^ (i + 1) := by
    intro i
    rw [Finset.sum_range_succ, Finset.sum_range_one, mul_zero, pow_zero, mul_one]
  simp_rw [hfac, Nat.Partition.countRestricted_two] at h
  simpa only [qSeq_def] using h

private theorem hasProd_RPowerSeries_over (R : Type*) [CommRing R] [Algebra ℚ R]
    [TopologicalSpace R] [T2Space R] :
    HasProd (fun k : ℕ ↦
        (1 + PowerSeries.C (algebraMap ℚ R (k + 1 : ℚ)⁻¹) * PowerSeries.X ^ (k + 1) :
          PowerSeries R))
      (PowerSeries.mk fun k ↦ algebraMap ℚ R (rSeq k)) := by
  let f : ℕ → ℕ → R := fun i c ↦ if c = 1 then algebraMap ℚ R (i : ℚ)⁻¹ else 0
  have h := Nat.Partition.hasProd_genFun f
  have hfac : ∀ i : ℕ,
      (1 : PowerSeries R) + ∑' j : ℕ, f (i + 1) (j + 1) • PowerSeries.X ^ ((i + 1) * (j + 1)) =
        1 + PowerSeries.C (algebraMap ℚ R (i + 1 : ℚ)⁻¹) * PowerSeries.X ^ (i + 1) := by
    intro i
    congr 1
    rw [tsum_eq_single 0]
    · simp only [f, zero_add, ite_true, mul_one, PowerSeries.smul_eq_C_mul]
      push_cast
      rfl
    · intro j hj
      simp [f, hj]
  have hgen :
      Nat.Partition.genFun f = PowerSeries.mk fun k ↦ algebraMap ℚ R (rSeq k) := by
    ext k
    rw [Nat.Partition.coeff_genFun, PowerSeries.coeff_mk]
    dsimp only [f]
    simp_rw [prod_toFinsupp_distinct_weight (R := R), Finset.sum_ite_mem, Finset.univ_inter,
      rSeq_def, map_sum]
  simpa only [hfac, hgen] using h

/-- Formal infinite-product identity for `Q(X) = ∏_{k=1}^∞ (1 + X^k)` over `ℚ`. -/
theorem hasProd_QPowerSeries :
    HasProd (fun k : ℕ ↦ (1 + PowerSeries.X ^ (k + 1) : PowerSeries ℚ)) QPowerSeries :=
  hasProd_QPowerSeries_over ℚ

/-- `QPowerSeries` equals the infinite product `∏' k, (1 + X ^ (k + 1))` over `ℚ`. -/
theorem QPowerSeries_eq_tprod :
    QPowerSeries = ∏' k : ℕ, (1 + PowerSeries.X ^ (k + 1) : PowerSeries ℚ) :=
  hasProd_QPowerSeries.tprod_eq.symm

/-- Formal infinite-product identity for `R(X) = ∏_{k=1}^∞ (1 + X^k / k)` over `ℚ`. -/
theorem hasProd_RPowerSeries :
    HasProd
      (fun k : ℕ ↦ (1 + PowerSeries.C ((k + 1 : ℚ)⁻¹) * PowerSeries.X ^ (k + 1) : PowerSeries ℚ))
      RPowerSeries := by
  simpa only [RPowerSeries_def, RingHom.id_apply, Algebra.algebraMap_self] using
    hasProd_RPowerSeries_over ℚ

/-- `RPowerSeries` equals the infinite product `∏' k, (1 + C (k + 1)⁻¹ * X ^ (k + 1))` over `ℚ`. -/
theorem RPowerSeries_eq_tprod :
    RPowerSeries =
      ∏' k : ℕ, (1 + PowerSeries.C ((k + 1 : ℚ)⁻¹) * PowerSeries.X ^ (k + 1) : PowerSeries ℚ) :=
  hasProd_RPowerSeries.tprod_eq.symm

/-- Formal infinite-product identity for `Q(X)` over `ℝ`. -/
theorem hasProd_QPowerSeries_real :
    HasProd (fun k : ℕ ↦ (1 + PowerSeries.X ^ (k + 1) : PowerSeries ℝ))
      (PowerSeries.mk fun k ↦ (qSeq k : ℝ)) :=
  hasProd_QPowerSeries_over ℝ

/-- Formal infinite-product identity for `R(X)` over `ℝ`. -/
theorem hasProd_RPowerSeries_real :
    HasProd
      (fun k : ℕ ↦ (1 + PowerSeries.C ((k + 1 : ℝ)⁻¹) * PowerSeries.X ^ (k + 1) : PowerSeries ℝ))
      (PowerSeries.mk fun k ↦ (rSeq k : ℝ)) := by
  have h := hasProd_RPowerSeries_over ℝ
  have hcast : ∀ q : ℚ, algebraMap ℚ ℝ q = (q : ℝ) := fun q ↦ by
    rw [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
  simp_rw [hcast, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at h
  exact h

end Papers.arxiv_1904_07808
