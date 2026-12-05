module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivkumar K. Manickam, "Probability Mass
   Functions for which Sources have the Maximum Minimum Expected Length", arXiv:1903.03755 (v1),
   https://arxiv.org/abs/1903.03755v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_03755.OptimalHuffmanTree
public import Papers.arxiv_1903_03755.UniformHuffmanTree

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Points of Maximum of $\mathcal{L}_D$: Lemma 2, Theorem 3, and Erratum Classification

This module completes the formalization of `arXiv:1903.03755v1` (`arxiv_points_of_maximum.tex`),
proving Lemma 2, Theorem 3, the
repaired classification across all three regimes ($n = D^m$, $n \neq D^m$ with
`1 ≤ uniformShallowLeafCount D n`, and $n \neq D^m$ with `uniformShallowLeafCount D n = 0`),
an explicit unsorted PMF corollary via `SortedProbDist.ofProbDist`, and the counterexamples at
$(D, n) = (3, 8)$ refuting the unconditional non-power uniqueness claims.

## Main declarations

- `Papers.arxiv_1903_03755.isPointOfMax_uniform`: the uniform distribution $U_n$ maximizes
  $\mathcal{L}_D$ for every $D \ge 2$ and $n \ge 1$.
- `hwang_modified_optimalLengthSeq`: Lemma 2(i), showing $\mathsf{L}_U$ is optimal for every
  point of maximum.
- `Papers.arxiv_1903_03755.eq_uniform_of_isPointOfMax_of_one_le_shallow`,
  `Papers.arxiv_1903_03755.eq_uniform_of_isPointOfMax_two`: repaired Lemma 2(ii) under
  `1 ≤ uniformShallowLeafCount D n` and unconditionally for $D = 2$.
- `Papers.arxiv_1903_03755.isPointOfMax_iff_of_pow`: Theorem 3(i).
- `Papers.arxiv_1903_03755.isPointOfMax_iff_of_one_le_shallow`,
  `Papers.arxiv_1903_03755.isPointOfMax_iff_two_of_ne_pow`: repaired Theorem 3(ii) and its
  unconditional binary corollary.
- `Papers.arxiv_1903_03755.isPointOfMax_iff_of_zero_shallow`: complete characterization in the
  non-power zero-shallow regime (`uniformShallowLeafCount D n = 0`).
- `Papers.arxiv_1903_03755.isPointOfMax_iff_classification`,
  `Papers.arxiv_1903_03755.isPointOfMax_ofProbDist_iff_classification`: unified classification
  for all $D \ge 2, n \ge 2$ on sorted and arbitrary PMFs.
- `Papers.arxiv_1903_03755.eightPointCounterexample`,
  `Papers.arxiv_1903_03755.refuted_hwang_modified_non_pow`,
  `Papers.arxiv_1903_03755.refuted_huffman_main_non_pow`: disproofs of the unqualified
  non-power uniqueness claims in Lemma 2(ii) and Theorem 3(ii).

## Source correspondence

In `arxiv_points_of_maximum.tex` (`arXiv:1903.03755v1`):
- Section 1: `isPointOfMax_uniform`, `isPointOfMax_iff_minExpectedLength_eq_uniform`.
- Lemma 2: `hwang_modified_optimalLengthSeq`,
  `eq_uniform_of_isPointOfMax_of_one_le_shallow`, `eq_uniform_of_isPointOfMax_two`,
  `refuted_hwang_modified_non_pow`.
- Theorem 3: `isPointOfMax_iff_of_pow`,
  `isPointOfMax_iff_of_one_le_shallow`, `isPointOfMax_iff_two_of_ne_pow`,
  `isPointOfMax_iff_of_zero_shallow`, `isPointOfMax_iff_classification`,
  `isPointOfMax_ofProbDist_iff_classification`, `refuted_huffman_main_non_pow`.

## Formalization Notes

Lemma 2(ii) (`arxiv_points_of_maximum.tex:421-470`) and Theorem 3(ii) (`533-540`) assert that
whenever $n$ is not a power of $D$, $U_n$ is the unique point of maximum. That claim implicitly
assumes $T_U$ has at least one leaf at level $m = \lfloor \log_D n \rfloor$
(`1 ≤ uniformShallowLeafCount D n`), which fails when $D \ge 3$ and either $2 \le n < D$ or
$D^{m+1} - D + 2 \le n \le D^{m+1} - 1$. For $(D, n) = (3, 8)$,
$P_8 = (1/7, 1/7, 1/7, 1/7, 1/7, 1/7, 1/14, 1/14) \ne U_8$ attains $\mathcal{L}_3(P_8) = 2 =
\mathcal{L}_3(U_8)$. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_1903_03755

/-! ### Uniform distribution as a point of maximum and Lemma 2(i) -/

/-- The uniform distribution $U_n$ is a point of maximum of $\mathcal{L}_D$ for every
$D \ge 2$ and $n \ge 1$. -/
theorem isPointOfMax_uniform (D n : ℕ) (hD : 2 ≤ D) (hn : 1 ≤ n) :
    IsPointOfMax D (@SortedProbDist.uniform n ⟨by omega⟩) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun _ ↦ ?_, fun Q _ ↦ minExpectedLength_le_of_le hD hn (SortedProbDist.uniform_le Q)⟩
  simp only [SortedProbDist.uniform_apply]
  positivity

/-- A strictly positive sorted PMF $P \in \mathcal{P}_n$ ($D \ge 2$, $n \ge 1$) is a point of
maximum iff $\mathcal{L}_D(P) = \mathcal{L}_D(U_n)$. -/
theorem isPointOfMax_iff_minExpectedLength_eq_uniform {D n : ℕ} (hD : 2 ≤ D) (hn : 1 ≤ n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i) :
    IsPointOfMax D P ↔
      minExpectedLength D P = minExpectedLength D (@SortedProbDist.uniform n ⟨by omega⟩) := by
  have : NeZero n := ⟨by omega⟩
  have hU_max := isPointOfMax_uniform D n hD hn
  constructor
  · intro hP
    exact le_antisymm (minExpectedLength_le_of_le hD hn (SortedProbDist.uniform_le P))
      (hP.2 _ hU_max.1)
  · intro heq
    refine ⟨hP_pos, fun Q hQ_pos ↦ ?_⟩
    rw [heq]
    exact hU_max.2 Q hQ_pos

/-- For $D \ge 2$ and $n \ge 2$, if $P \in \mathcal{P}_n$ is a point of maximum of
$\mathcal{L}_D$, then $\mathsf{L}_U$ (`uniformLengthSeq D n`) is an optimal length sequence for
$P$, realized by `uniformCodeTree D n hD hn`. -/
theorem hwang_modified_optimalLengthSeq {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {P : SortedProbDist n} (hP : IsPointOfMax D P) :
    IsOptimalTree D P (uniformCodeTree D n hD hn) ∧
      (uniformCodeTree D n hD hn).lengthSeq = uniformLengthSeq D n ∧
      expectedCodeLength P.toPMF (uniformLengthSeq D n) = minExpectedLength D P := by
  have : NeZero n := ⟨by omega⟩
  let T := uniformCodeTree D n hD hn
  let U := @SortedProbDist.uniform n ⟨by omega⟩
  have hT_exp_eq : ∀ Q : SortedProbDist n,
      T.expectedLength Q = ∑ i : Fin n, Q i * (uniformLengthSeq D n i : ℝ) := fun Q ↦ by
    rw [T.expectedLength_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [uniformCodeTree_leaf, uniformLeafWord_length]
  have hP_le_U : T.expectedLength P ≤ T.expectedLength U := by
    rw [hT_exp_eq P, hT_exp_eq U,
      sum_mul_eq_sum_diff_suffix (P : Fin n → ℝ) (uniformLengthSeq D n),
      sum_mul_eq_sum_diff_suffix (U : Fin n → ℝ) (uniformLengthSeq D n)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiff_nonneg : 0 ≤ (uniformLengthSeq D n i : ℝ) -
        if h : 0 < i.1 then (uniformLengthSeq D n ⟨i.1 - 1, by omega⟩ : ℝ) else 0 := by
      split_ifs with hi
      · exact sub_nonneg.mpr (Nat.cast_le.mpr
          (monotone_uniformLengthSeq D n (Fin.le_def.mpr (Nat.sub_le i.1 1))))
      · rw [sub_zero]; exact Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left
      (suffixSum_le_of_le (SortedProbDist.uniform_le P) i.1) hdiff_nonneg
  have hmin_eq : minExpectedLength D P = minExpectedLength D U :=
    (isPointOfMax_iff_minExpectedLength_eq_uniform hD (by omega) hP.1).mp hP
  have hopt_U : T.expectedLength U = minExpectedLength D U := by
    rw [← isOptimalTree_iff]; exact isOptimalTree_uniformCodeTree D n hD hn
  have hmin_le : minExpectedLength D P ≤ T.expectedLength P :=
    minExpectedLength_le_expectedLength T P
  have hopt_P : IsOptimalTree D P T := by
    rw [isOptimalTree_iff]
    linarith
  have hlen_code : expectedCodeLength P.toPMF (uniformLengthSeq D n) = minExpectedLength D P := by
    have h1 := T.expectedLength_eq_expectedCodeLength P
    have h2 : (fun i : Fin n ↦ (T.leaf i).length) = uniformLengthSeq D n :=
      funext fun i ↦ by rw [uniformCodeTree_leaf, uniformLeafWord_length]
    rw [h2] at h1
    rw [← h1, ← isOptimalTree_iff]
    exact hopt_P
  exact ⟨hopt_P, uniformCodeTree_lengthSeq D n hD hn, hlen_code⟩

/-! ### Repaired Lemma 2(ii) -/

private lemma sum_mul_uniformLengthSeq_eq (D n : ℕ) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i * (uniformLengthSeq D n i : ℝ) =
      (Nat.log D n : ℝ) * (∑ i : Fin n, f i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ uniformShallowLeafCount D n ≤ i.1), f i := by
  have hterm : ∀ i : Fin n,
      f i * (uniformLengthSeq D n i : ℝ) =
        (Nat.log D n : ℝ) * f i +
          if uniformShallowLeafCount D n ≤ i.1 then f i else 0 := fun i ↦ by
    rw [uniformLengthSeq_apply]
    split_ifs with h1 h2 h2
    · omega
    · ring
    · push_cast; ring
    · omega
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]

private lemma card_fin_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.1 < k)).card = k := by
  have heq : Finset.univ.filter (fun i : Fin n ↦ i.1 < k) = Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma card_fin_ge_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1)).card = n - k := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (p := fun i : Fin n ↦ i.1 < k) (s := (Finset.univ : Finset (Fin n)))
  have hnot_eq : Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < k) =
      Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1) := by
    ext i; simp
  rw [hnot_eq, card_fin_lt_eq hk, Finset.card_univ, Fintype.card_fin] at hsplit
  omega

/-- When $D \ge 2$, $n \ge 2$, $n \neq D^{\lfloor \log_D n \rfloor}$, and $T_U$ has at least one
shallow leaf at level $\lfloor \log_D n \rfloor$ (`1 ≤ uniformShallowLeafCount D n`,
equivalently $D^m < n \le D^{m+1} - D + 1$), the uniform distribution $U_n$ is the unique point
of maximum of $\mathcal{L}_D$. -/
theorem eq_uniform_of_isPointOfMax_of_one_le_shallow {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) (hsh : 1 ≤ uniformShallowLeafCount D n)
    {P : SortedProbDist n} (hP : IsPointOfMax D P) :
    P = @SortedProbDist.uniform n ⟨by omega⟩ := by
  have : NeZero n := ⟨by omega⟩
  let U := @SortedProbDist.uniform n ⟨by omega⟩
  let k := uniformShallowLeafCount D n
  have hk_lt : k < n := uniformShallowLeafCount_lt_of_ne_pow hD hn hnot
  have hopt_P := (hwang_modified_optimalLengthSeq hD hn hP).1
  have hopt_U := isOptimalTree_uniformCodeTree D n hD hn
  have hmin_eq : minExpectedLength D P = minExpectedLength D U :=
    (isPointOfMax_iff_minExpectedLength_eq_uniform hD (by omega) hP.1).mp hP
  have hexp_eq : (uniformCodeTree D n hD hn).expectedLength P =
      (uniformCodeTree D n hD hn).expectedLength U := by
    rw [isOptimalTree_iff] at hopt_P hopt_U
    linarith
  have hsum_eq : ∑ i : Fin n, P i * (uniformLengthSeq D n i : ℝ) =
      ∑ i : Fin n, U i * (uniformLengthSeq D n i : ℝ) := by
    simpa only [CodeTree.expectedLength_def, uniformCodeTree_leaf, uniformLeafWord_length]
      using hexp_eq
  rw [sum_mul_uniformLengthSeq_eq D n P, sum_mul_uniformLengthSeq_eq D n U,
    P.sum_eq_one, U.sum_eq_one] at hsum_eq
  have htail_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), P i =
      ((n - k : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
    have htail_U : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), U i =
        ((n - k : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
      simp only [U, SortedProbDist.uniform_apply, Finset.sum_const,
        card_fin_ge_eq hk_lt.le, nsmul_eq_mul]
    linarith
  have hhead_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), P i =
      (k : ℝ) * (n : ℝ)⁻¹ := by
    have hpart := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin n)) (fun i : Fin n ↦ i.1 < k) (P : Fin n → ℝ)
    have hnot_eq : Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < k) =
        Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1) := by
      ext i; simp
    rw [hnot_eq, P.sum_eq_one, htail_eq, Nat.cast_sub hk_lt.le] at hpart
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp at hpart ⊢
    linarith
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPk_ge : (n : ℝ)⁻¹ ≤ P ⟨k, hk_lt⟩ := by
    have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), P i ≤
        ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), P ⟨k, hk_lt⟩ := by
      refine Finset.sum_le_sum fun i hi ↦ P.antitone (Fin.le_def.mpr ?_)
      exact (Finset.mem_filter.mp hi).2
    rw [Finset.sum_const, card_fin_ge_eq hk_lt.le, nsmul_eq_mul, htail_eq] at hsum_le
    exact le_of_mul_le_mul_left hsum_le hnk_pos
  have hhead_const : ∀ i : Fin n, i.1 < k → P i = (n : ℝ)⁻¹ := by
    have hdiff_zero :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), (P i - (n : ℝ)⁻¹) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_fin_lt_eq hk_lt.le, nsmul_eq_mul,
        hhead_eq, sub_self]
    have hnonneg : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k),
        0 ≤ P i - (n : ℝ)⁻¹ := fun i hi ↦ by
      have hi_lt : i.1 < k := (Finset.mem_filter.mp hi).2
      have hPi_ge : P ⟨k, hk_lt⟩ ≤ P i := P.antitone (Fin.le_def.mpr hi_lt.le)
      linarith
    intro i hi
    have hz := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hdiff_zero i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    linarith
  have hPk_eq : P ⟨k, hk_lt⟩ = (n : ℝ)⁻¹ := by
    have hk_pred : k - 1 < k := by omega
    have hle_pred : P ⟨k, hk_lt⟩ ≤ P ⟨k - 1, by omega⟩ :=
      P.antitone (Fin.le_def.mpr (by dsimp; omega))
    rw [hhead_const ⟨k - 1, by omega⟩ hk_pred] at hle_pred
    exact le_antisymm hle_pred hPk_ge
  have htail_const : ∀ i : Fin n, k ≤ i.1 → P i = (n : ℝ)⁻¹ := by
    have hdiff_zero :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1), ((n : ℝ)⁻¹ - P i) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_fin_ge_eq hk_lt.le, nsmul_eq_mul,
        htail_eq, sub_self]
    have hnonneg : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1),
        0 ≤ (n : ℝ)⁻¹ - P i := fun i hi ↦ by
      have hi_ge : k ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hPi_le : P i ≤ P ⟨k, hk_lt⟩ := P.antitone (Fin.le_def.mpr hi_ge)
      linarith
    intro i hi
    have hz := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hdiff_zero i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    linarith
  ext i
  rw [SortedProbDist.uniform_apply]
  rcases lt_or_ge i.1 k with hik | hik
  · exact hhead_const i hik
  · exact htail_const i hik

/-- In the binary case ($D = 2$), whenever $n \ge 2$ is not a power of $2$, $U_n$ is
unconditionally the unique point of maximum of $\mathcal{L}_2$. -/
theorem eq_uniform_of_isPointOfMax_two {n : ℕ} (hn : 2 ≤ n) (hnot : n ≠ 2 ^ Nat.log 2 n)
    {P : SortedProbDist n} (hP : IsPointOfMax 2 P) :
    P = @SortedProbDist.uniform n ⟨by omega⟩ :=
  eq_uniform_of_isPointOfMax_of_one_le_shallow (le_refl 2) hn hnot
    (uniformShallowLeafCount_two_pos hn hnot) hP

/-! ### Theorem 3(i) and Repaired Theorem 3(ii) -/

/-- When $n = D^m$ ($D \ge 2$, $m \ge 1$), a positive sorted PMF $P \in \mathcal{P}_n$ is a point
of maximum of $\mathcal{L}_D$ if and only if $\sum_{j = n - D}^{n - 1} P_j \ge P_0$. -/
theorem isPointOfMax_iff_of_pow {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    {P : SortedProbDist (D ^ m)} (hP_pos : ∀ i : Fin (D ^ m), 0 < P i) :
    IsPointOfMax D P ↔
      P ⟨0, pow_pos (by omega) m⟩ ≤
        ∑ j ∈ Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1), P j := by
  refine ⟨fun hP ↦ ?_, isPointOfMax_of_pow_of_tail_ge hD hm hP_pos⟩
  have hn_ge2 : 2 ≤ D ^ m := by
    calc 2 ≤ D := hD
      _ = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ m := Nat.pow_le_pow_right (by omega) hm
  obtain ⟨hopt_T, hlen_T, _⟩ := hwang_modified_optimalLengthSeq hD hn_ge2 hP
  obtain ⟨T', hh', hlen_T'⟩ := exists_huffmanTree_of_isOptimalTree hD hn_ge2 hP_pos hopt_T
  have hlog : Nat.log D (D ^ m) = m := Nat.log_pow (by omega) m
  have hseq_const : ∀ j : Fin (D ^ m), T'.lengthSeq j = m := fun j ↦ by
    rw [hlen_T', hlen_T, uniformLengthSeq_apply, uniformShallowLeafCount_def, hlog,
      ite_eq_left rfl, ite_eq_left j.2]
  have hleaf_len : ∀ i : Fin (D ^ m), (T'.leaf i).length = m := fun i ↦ by
    let τ : Equiv.Perm (Fin (D ^ m)) := Tuple.sort (fun j ↦ (T'.leaf j).length)
    have hj := hseq_const (τ.symm i)
    change (T'.leaf (τ (τ.symm i))).length = m at hj
    simpa [τ] using hj
  let φ : Fin (D ^ m) → Fin (D ^ m) := fun i ↦
    (⟨baseDVal D (T'.leaf i),
      Nat.lt_of_lt_of_eq (baseDVal_lt D hD (T'.leaf i)) (congrArg (D ^ ·) (hleaf_len i))⟩ :
        Fin (D ^ m)).rev
  have hφ_leaf : ∀ i : Fin (D ^ m), (fullCodeTree D m hD).leaf (φ i) = T'.leaf i := fun i ↦ by
    rw [fullCodeTree_leaf, Fin.rev_rev]
    exact (baseDWord_eq_of_length_eq hD (hleaf_len i) _ _ rfl).symm.trans
      (baseDWord_baseDVal D hD (T'.leaf i))
  have hφ_inj : Function.Injective φ := fun i₁ i₂ h ↦ by
    apply T'.leaf.injective
    rw [← hφ_leaf i₁, ← hφ_leaf i₂, h]
  let σ : Fin (D ^ m) ≃ Fin (D ^ m) :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, rfl⟩)
  have hT'_eq : T' = (fullCodeTree D m hD).relabelLeaves σ := by
    refine CodeTree.ext ?_ ?_
    · ext w
      rw [CodeTree.relabelLeaves_nodes, mem_fullCodeTree_nodes_iff]
      constructor
      · intro hw
        obtain ⟨i, hi⟩ := T'.exists_leaf_prefix hw
        exact hi.length_le.trans_eq (hleaf_len i)
      · intro hwm
        obtain ⟨k, hk⟩ := exists_baseDWord_prefix_of_le hD hwm
        let j : Fin (D ^ m) := σ.symm k.rev
        have hleaf_j : T'.leaf j = baseDWord D hD m k := by
          have := hφ_leaf j
          change (fullCodeTree D m hD).leaf (σ j) = T'.leaf j at this
          simpa [j, fullCodeTree_leaf] using this.symm
        exact T'.prefix_closed (T'.leaf_isLeaf j).1 (hleaf_j ▸ hk)
    · refine Function.Embedding.ext fun i ↦ ?_
      rw [CodeTree.relabelLeaves_leaf]
      exact (hφ_leaf i).symm
  exact (exists_huffmanTree_fullCodeTree_iff hD hm hP_pos).mp ⟨σ, hT'_eq ▸ hh'⟩

/-- When $D \ge 2$, $n \ge 2$, $n \neq D^{\lfloor \log_D n \rfloor}$, and
`1 ≤ uniformShallowLeafCount D n`, a sorted PMF $P$ is a point of maximum of $\mathcal{L}_D$
iff $P = U_n$. -/
theorem isPointOfMax_iff_of_one_le_shallow {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) (hsh : 1 ≤ uniformShallowLeafCount D n)
    {P : SortedProbDist n} :
    IsPointOfMax D P ↔ P = @SortedProbDist.uniform n ⟨by omega⟩ :=
  ⟨eq_uniform_of_isPointOfMax_of_one_le_shallow hD hn hnot hsh,
    fun h ↦ h ▸ isPointOfMax_uniform D n hD (by omega)⟩

/-- In the binary case ($D = 2$), for every $n \ge 2$ not a power of $2$, a sorted PMF $P$ is a
point of maximum of $\mathcal{L}_2$ iff $P = U_n$. -/
theorem isPointOfMax_iff_two_of_ne_pow {n : ℕ} (hn : 2 ≤ n) (hnot : n ≠ 2 ^ Nat.log 2 n)
    {P : SortedProbDist n} :
    IsPointOfMax 2 P ↔ P = @SortedProbDist.uniform n ⟨by omega⟩ :=
  isPointOfMax_iff_of_one_le_shallow (le_refl 2) hn hnot
    (uniformShallowLeafCount_two_pos hn hnot)

/-! ### Complete classification in the non-power zero-shallow regime -/

private lemma minExpectedLength_eq_one_of_lt {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hlt : n < D) (P : SortedProbDist n) : minExpectedLength D P = 1 := by
  have hlog0 : Nat.log D n = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hlt)
  have hnot : n ≠ D ^ Nat.log D n := by rw [hlog0, pow_zero]; omega
  have hic : uniformInternalCount D n = 1 := by
    rw [uniformInternalCount_def, hlog0, pow_zero]
    have hle : 1 * (D - 1) ≤ n - 1 + (D - 2) := by omega
    have hlt2 : n - 1 + (D - 2) < 2 * (D - 1) := by omega
    have h1 := (Nat.le_div_iff_mul_le (by omega : 0 < D - 1)).mpr hle
    have h2 := Nat.div_lt_of_lt_mul (Nat.mul_comm 2 (D - 1) ▸ hlt2)
    omega
  have hsh0 : uniformShallowLeafCount D n = 0 := by
    rw [uniformShallowLeafCount_def, ite_eq_right hnot, hlog0, pow_zero, hic]
    rfl
  let TU := uniformCodeTree D n hD hn
  have hTU_one : TU.expectedLength P = 1 := by
    rw [TU.expectedLength_def]
    have hlen : ∀ i : Fin n, (TU.leaf i).length = 1 := fun i ↦ by
      rw [uniformCodeTree_leaf, uniformLeafWord_length, uniformLengthSeq_apply, hsh0, hlog0]
      simp
    simp_rw [hlen, Nat.cast_one, mul_one, P.sum_eq_one]
  refine le_antisymm (hTU_one ▸ minExpectedLength_le_expectedLength TU P) ?_
  rw [minExpectedLength_def]
  refine le_csInf (achievableExpectedLengths_nonempty hD P) ?_
  rintro L ⟨c, hc_pf, rfl⟩
  have hlen_ge1 : ∀ i : Fin n, 1 ≤ (c i).length := fun i ↦ by
    by_contra h0
    have hnil : c i = [] := List.length_eq_zero_iff.mp (by omega)
    let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hij : i ≠ j := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [j] at hv
      rcases Nat.lt_or_ge (i.1 + 1) n with hlt' | hge'
      · rw [Nat.mod_eq_of_lt hlt'] at hv; omega
      · have hmod : (i.1 + 1) % n = 0 := by
          have : i.1 + 1 = n := by omega
          rw [this, Nat.mod_self]
        rw [hmod] at hv; omega
    exact hij (isPrefixFreeCode_iff_forall_prefix.mp hc_pf i j (hnil ▸ List.nil_prefix))
  rw [expectedCodeLength_def]
  calc
    (1 : ℝ) = ∑ i : Fin n, (P.toPMF i).toReal := by
      rw [← P.sum_eq_one]
      exact Finset.sum_congr rfl fun i _ ↦ (P.isProbDist.toReal_toPMF_apply i).symm
    _ = ∑ i : Fin n, (P.toPMF i).toReal * 1 := by simp
    _ ≤ ∑ i : Fin n, (P.toPMF i).toReal * ((c i).length : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr (hlen_ge1 i)) ENNReal.toReal_nonneg

private lemma isHuffmanTree_relabel_rev_of_zero_shallow {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) (h0 : uniformShallowLeafCount D n = 0)
    (hm_pos : 1 ≤ Nat.log D n) {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i)
    (htail : P ⟨0, by omega⟩ ≤
      ∑ j ∈ Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1), P j) :
    IsHuffmanTree ((uniformCodeTree D n hD hn).relabelLeaves Fin.revPerm) P := by
  let m := Nat.log D n
  let T := uniformCodeTree D n hD hn
  let T_rev := T.relabelLeaves Fin.revPerm
  let c₀ := huffmanFirstMergeSize D n
  have hsum_n : c₀ + (D ^ m - 1) * D = n :=
    uniformCodeTree_zero_shallow_sum_eq hD hn hnot h0
  have hc₀_ge2 : 2 ≤ c₀ := two_le_huffmanFirstMergeSize D n
  have hc₀_leD : c₀ ≤ D := huffmanFirstMergeSize_le hD n
  have hc₀_le_n : c₀ ≤ n := by omega
  have hDm_pos : 0 < D ^ m := pow_pos (by omega) m
  have : NeZero n := ⟨by omega⟩
  have : NeZero (D ^ m) := ⟨hDm_pos.ne'⟩
  have hDm_geD : D ≤ D ^ m := by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ m := Nat.pow_le_pow_right (by omega) hm_pos
  have hDm_ge2 : 2 ≤ D ^ m := hD.trans hDm_geD
  have hleaf_len : ∀ j : Fin n, (T.leaf j).length = m + 1 := fun j ↦ by
    rw [uniformCodeTree_leaf, uniformLeafWord_length, uniformLengthSeq_apply, h0]
    simp [m]
  have hT_rev_prob : ∀ w : List (Fin D),
      T_rev.nodeProb P w = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ w <+: T.leaf j), P j.rev :=
    fun w ↦ by
      rw [CodeTree.nodeProb_def]
      refine Finset.sum_nbij Fin.rev ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_
        (fun i _ ↦ by rw [Fin.rev_rev])
      · intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [T_rev, CodeTree.relabelLeaves_leaf, Fin.revPerm_apply]
          using (Finset.mem_filter.mp hi).2
      · intro j hj
        refine ⟨j.rev, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
          Fin.rev_rev j⟩
        simpa [T_rev, CodeTree.relabelLeaves_leaf, Fin.revPerm_apply, Fin.rev_rev]
          using (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
  let qBase : Fin (D ^ m) → ℝ := fun k ↦ T_rev.nodeProb P (baseDWord D hD m k)
  have hqBase_eq : ∀ k : Fin (D ^ m), qBase k =
      if k.1 = 0 then
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - c₀ ≤ i.1), P i
      else
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦
          c₀ + (k.1 - 1) * D ≤ j.1 ∧ j.1 < c₀ + k.1 * D), P j.rev := fun k ↦ by
    dsimp only [qBase]
    rw [hT_rev_prob, uniformCodeTree_filter_baseDWord_of_zero_shallow hD hn hnot h0 k]
    split_ifs with hk0
    · refine Finset.sum_nbij Fin.rev ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_
        (fun _ _ ↦ rfl)
      · intro j hj
        have hj' : j.1 < c₀ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.val_rev]; omega
      · intro i hi
        have hi' : n - c₀ ≤ i.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
        refine ⟨i.rev, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
          Fin.rev_rev i⟩
        rw [Fin.val_rev]; omega
    · rfl
  have hqBase_pos : ∀ k : Fin (D ^ m), 0 < qBase k := fun k ↦ by
    rw [hqBase_eq]
    split_ifs with hk0
    · have hmem : (⟨n - 1, by omega⟩ : Fin n) ∈
          Finset.univ.filter (fun i : Fin n ↦ n - c₀ ≤ i.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      exact (hP_pos _).trans_le (Finset.single_le_sum (fun i _ ↦ P.nonneg i) hmem)
    · have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero hk0
      have hk_lt : k.1 < D ^ m := k.2
      have hbd : c₀ + (k.1 - 1) * D < n := by
        have hle_mul : (k.1 - 1) * D + D ≤ (D ^ m - 1) * D := by
          have hsub1 : k.1 - 1 + 1 ≤ D ^ m - 1 := by omega
          calc (k.1 - 1) * D + D = (k.1 - 1 + 1) * D := by ring
            _ ≤ (D ^ m - 1) * D := Nat.mul_le_mul_right D hsub1
        omega
      have hmem : (⟨c₀ + (k.1 - 1) * D, hbd⟩ : Fin n) ∈
          Finset.univ.filter (fun j : Fin n ↦
            c₀ + (k.1 - 1) * D ≤ j.1 ∧ j.1 < c₀ + k.1 * D) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩
        dsimp
        have : (k.1 - 1) * D + D = k.1 * D := by
          calc (k.1 - 1) * D + D = (k.1 - 1 + 1) * D := by ring
            _ = k.1 * D := by rw [Nat.sub_add_cancel hk1]
        omega
      exact (hP_pos _).trans_le (Finset.single_le_sum (fun j _ ↦ P.nonneg _) hmem)
  have hqBase_mono : Monotone qBase := fun k₁ k₂ hk ↦ by
    rw [hqBase_eq, hqBase_eq]
    by_cases hk1_0 : k₁.1 = 0
    · by_cases hk2_0 : k₂.1 = 0
      · simp [hk1_0, hk2_0]
      · simp only [hk1_0, ↓reduceIte, hk2_0]
        have hk2_pos : 1 ≤ k₂.1 := Nat.pos_of_ne_zero hk2_0
        have hk2_lt : k₂.1 < D ^ m := k₂.2
        have hmul_k2 : (k₂.1 - 1) * D + D = k₂.1 * D := by
          calc (k₂.1 - 1) * D + D = (k₂.1 - 1 + 1) * D := by ring
            _ = k₂.1 * D := by rw [Nat.sub_add_cancel hk2_pos]
        have hk2D_le : k₂.1 * D ≤ (D ^ m - 1) * D := Nat.mul_le_mul_right D (by omega)
        let f : Fin n → Fin n := fun i ↦
          if h : c₀ + (k₂.1 - 1) * D + (i.1 - (n - c₀)) < n then
            ⟨c₀ + (k₂.1 - 1) * D + (i.1 - (n - c₀)), h⟩
          else i
        refine Finset.sum_le_sum_of_injOn f ?_ ?_ ?_ (fun _ _ _ ↦ P.nonneg _)
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hlt1 : c₀ + (k₂.1 - 1) * D + (i₁.1 - (n - c₀)) < n := by omega
          have hlt2 : c₀ + (k₂.1 - 1) * D + (i₂.1 - (n - c₀)) < n := by omega
          simp only [f, dite_eq_left hlt1, dite_eq_left hlt2, Fin.ext_iff] at heq
          exact Fin.ext (by omega)
        · intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have hi' := (Finset.mem_filter.mp hi).2
          have hlt : c₀ + (k₂.1 - 1) * D + (i.1 - (n - c₀)) < n := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [f, dite_eq_left hlt]
          exact ⟨by omega, by omega⟩
        · intro i hi
          have hi' := (Finset.mem_filter.mp hi).2
          have hlt : c₀ + (k₂.1 - 1) * D + (i.1 - (n - c₀)) < n := by omega
          refine P.antitone (Fin.le_def.mpr ?_)
          rw [Fin.val_rev]
          simp only [f, dite_eq_left hlt]
          omega
    · have hk1_pos : 1 ≤ k₁.1 := Nat.pos_of_ne_zero hk1_0
      have hk2_0 : k₂.1 ≠ 0 := by have := Fin.le_def.mp hk; omega
      simp only [hk1_0, ↓reduceIte, hk2_0]
      have hk2_lt : k₂.1 < D ^ m := k₂.2
      have hk_le : k₁.1 ≤ k₂.1 := hk
      have hk_mul_add : k₁.1 * D + (k₂.1 - k₁.1) * D = k₂.1 * D := by
        calc k₁.1 * D + (k₂.1 - k₁.1) * D = (k₁.1 + (k₂.1 - k₁.1)) * D := by ring
          _ = k₂.1 * D := by rw [Nat.add_sub_of_le hk_le]
      have hk_pred_add : (k₁.1 - 1) * D + (k₂.1 - k₁.1) * D = (k₂.1 - 1) * D := by
        calc (k₁.1 - 1) * D + (k₂.1 - k₁.1) * D = ((k₁.1 - 1) + (k₂.1 - k₁.1)) * D := by ring
          _ = (k₂.1 - 1) * D := by congr 1; omega
      have hk2D_le : k₂.1 * D ≤ (D ^ m - 1) * D := Nat.mul_le_mul_right D (by omega)
      let f : Fin n → Fin n := fun j ↦
        if h : j.1 + (k₂.1 - k₁.1) * D < n then ⟨j.1 + (k₂.1 - k₁.1) * D, h⟩ else j
      refine Finset.sum_le_sum_of_injOn f ?_ ?_ ?_ (fun _ _ _ ↦ P.nonneg _)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have hlt1 : j₁.1 + (k₂.1 - k₁.1) * D < n := by omega
        have hlt2 : j₂.1 + (k₂.1 - k₁.1) * D < n := by omega
        simp only [f, dite_eq_left hlt1, dite_eq_left hlt2, Fin.ext_iff] at heq
        exact Fin.ext (by omega)
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hj' := (Finset.mem_filter.mp hj).2
        have hlt : j.1 + (k₂.1 - k₁.1) * D < n := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [f, dite_eq_left hlt]
        exact ⟨by omega, by omega⟩
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        have hlt : j.1 + (k₂.1 - k₁.1) * D < n := by omega
        simp only [f, dite_eq_left hlt]
        refine P.antitone (Fin.rev_le_rev.mpr (Fin.le_def.mpr ?_))
        dsimp; omega
  let pref : Fin n → Fin (D ^ m) := fun j ↦
    ⟨baseDVal D (T.leaf j).dropLast, by
      have hlen_drop : (T.leaf j).dropLast.length = m := by
        rw [List.length_dropLast, hleaf_len]; omega
      exact hlen_drop ▸ baseDVal_lt D hD (T.leaf j).dropLast⟩
  have hpref_iff : ∀ (k : Fin (D ^ m)) (j : Fin n),
      baseDWord D hD m k <+: T.leaf j ↔ pref j = k := fun k j ↦ by
    have hlen_drop : (T.leaf j).dropLast.length = m := by
      rw [List.length_dropLast, hleaf_len]; omega
    have hdrop_eq : baseDWord D hD m (pref j) = (T.leaf j).dropLast :=
      (baseDWord_eq_of_length_eq hD hlen_drop _ _ rfl).symm.trans
        (baseDWord_baseDVal D hD (T.leaf j).dropLast)
    constructor
    · intro hp
      have htake := List.IsPrefix.take hp m
      have hdrop_tk : (T.leaf j).take m = (T.leaf j).dropLast := by
        rw [List.dropLast_eq_take, hleaf_len j, Nat.add_sub_cancel]
      rw [List.take_of_length_le (baseDWord_length D hD m k).le, hdrop_tk] at htake
      have hpre : baseDWord D hD m k = (T.leaf j).dropLast :=
        htake.eq_of_length (by rw [baseDWord_length, hlen_drop])
      have hpeq : baseDWord D hD m k = baseDWord D hD m (pref j) := hpre.trans hdrop_eq.symm
      exact (baseDWord_injective D hD m hpeq).symm
    · intro h
      rw [← h, hdrop_eq]
      exact List.dropLast_prefix _
  have hsum_qBase : ∑ k : Fin (D ^ m), qBase k = 1 := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin (D ^ m))))
      (g := pref) (f := fun j : Fin n ↦ P j.rev) (fun _ _ ↦ Finset.mem_univ _)
    have hsum_rev : ∑ j : Fin n, P j.rev = 1 := by
      simpa [Fin.revPerm_apply] using (Equiv.sum_comp Fin.revPerm P).trans P.sum_eq_one
    rw [hsum_rev] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [qBase]
    rw [hT_rev_prob]
    simp_rw [hpref_iff k]
  let Q : SortedProbDist (D ^ m) :=
    { toFun := fun i ↦ qBase i.rev
      nonneg := fun i ↦ (hqBase_pos i.rev).le
      sum_eq_one := by
        simpa [Fin.revPerm_apply] using (Equiv.sum_comp Fin.revPerm qBase).trans hsum_qBase
      antitone := fun _ _ hij ↦ hqBase_mono (Fin.rev_le_rev.mpr hij) }
  have hQ_pos : ∀ i : Fin (D ^ m), 0 < Q i := fun i ↦ hqBase_pos i.rev
  have hQ_tail : Q ⟨0, hDm_pos⟩ ≤
      ∑ r ∈ Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1), Q r := by
    let kTop : Fin (D ^ m) := ⟨D ^ m - 1, Nat.sub_lt hDm_pos zero_lt_one⟩
    have hQ0_eq : Q ⟨0, hDm_pos⟩ = qBase kTop := by
      change qBase (⟨0, hDm_pos⟩ : Fin (D ^ m)).rev = qBase kTop
      rfl
    have hkTop_ne : kTop.1 ≠ 0 := by dsimp [kTop]; omega
    have hQ0_le : Q ⟨0, hDm_pos⟩ ≤ (D : ℝ) * P ⟨0, by omega⟩ := by
      rw [hQ0_eq, hqBase_eq, ite_eq_right hkTop_ne]
      have hcard_le :
          (Finset.univ.filter (fun j : Fin n ↦
            c₀ + (kTop.1 - 1) * D ≤ j.1 ∧ j.1 < c₀ + kTop.1 * D)).card ≤ D := by
        let g : Fin n → Fin D := fun j ↦
          if h : j.1 - (c₀ + (kTop.1 - 1) * D) < D then ⟨j.1 - (c₀ + (kTop.1 - 1) * D), h⟩
          else ⟨0, by omega⟩
        calc
          (Finset.univ.filter (fun j : Fin n ↦
              c₀ + (kTop.1 - 1) * D ≤ j.1 ∧ j.1 < c₀ + kTop.1 * D)).card
            ≤ (Finset.univ : Finset (Fin D)).card := by
                refine Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) ?_
                intro j₁ hj₁ j₂ hj₂ heq
                have h1 := (Finset.mem_filter.mp hj₁).2
                have h2 := (Finset.mem_filter.mp hj₂).2
                have hdiff : (kTop.1 - 1) * D + D = kTop.1 * D := by
                  calc (kTop.1 - 1) * D + D = (kTop.1 - 1 + 1) * D := by ring
                    _ = kTop.1 * D := by rw [Nat.sub_add_cancel (by dsimp [kTop]; omega)]
                have hlt1 : j₁.1 - (c₀ + (kTop.1 - 1) * D) < D := by omega
                have hlt2 : j₂.1 - (c₀ + (kTop.1 - 1) * D) < D := by omega
                simp only [g, dite_eq_left hlt1, dite_eq_left hlt2, Fin.ext_iff] at heq
                exact Fin.ext (by omega)
          _ = D := Finset.card_fin D
      calc
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦
            c₀ + (kTop.1 - 1) * D ≤ j.1 ∧ j.1 < c₀ + kTop.1 * D), P j.rev
          ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦
              c₀ + (kTop.1 - 1) * D ≤ j.1 ∧ j.1 < c₀ + kTop.1 * D), P ⟨0, by omega⟩ :=
            Finset.sum_le_sum fun j _ ↦ P.antitone (Fin.zero_le _)
        _ = ((Finset.univ.filter (fun j : Fin n ↦
              c₀ + (kTop.1 - 1) * D ≤ j.1 ∧ j.1 < c₀ + kTop.1 * D)).card : ℝ) *
              P ⟨0, by omega⟩ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * P ⟨0, by omega⟩ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (P.nonneg _)
    have hcard_tail :
        (Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1)).card = D := by
      have hbij : Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1) =
          (Finset.range D).attach.image
            (fun a ↦ (⟨D ^ m - D + a.1, by have := Finset.mem_range.mp a.2; omega⟩ :
              Fin (D ^ m))) := by
        ext i
        have hi := i.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨i.1 - (D ^ m - D), by omega, Fin.ext (by dsimp; omega)⟩,
          fun ⟨_, _, h⟩ ↦ by rw [← h]; dsimp; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
        have := congrArg Fin.val h; dsimp at this; omega))]
      simp
    have hD_q0_le : (D : ℝ) * qBase ⟨0, hDm_pos⟩ ≤
        ∑ r ∈ Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1), Q r := by
      calc
        (D : ℝ) * qBase ⟨0, hDm_pos⟩ =
            ∑ _r ∈ Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1),
              qBase ⟨0, hDm_pos⟩ := by
          rw [Finset.sum_const, hcard_tail, nsmul_eq_mul]
        _ ≤ ∑ r ∈ Finset.univ.filter (fun i : Fin (D ^ m) ↦ D ^ m - D ≤ i.1), Q r :=
          Finset.sum_le_sum fun r _ ↦ hqBase_mono (Fin.zero_le r.rev)
    have hq0_eq : qBase ⟨0, hDm_pos⟩ =
        ∑ j ∈ Finset.univ.filter (fun i : Fin n ↦ n - c₀ ≤ i.1), P j := by
      rw [hqBase_eq, ite_eq_left rfl]
    have hD_nonneg : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith
  let T₀ := fullCodeTree D m hD
  have hprob_eq : ∀ w : List (Fin D), w.length ≤ m → T_rev.nodeProb P w = T₀.nodeProb Q w := by
    intro w hwm
    rw [T₀.nodeProb_def, hT_rev_prob]
    have hrev_sum :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (D ^ m) ↦ w <+: T₀.leaf i), Q i =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (D ^ m) ↦ w <+: baseDWord D hD m k), qBase k := by
      refine Finset.sum_nbij Fin.rev ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_
        (fun _ _ ↦ rfl)
      · intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [T₀, fullCodeTree_leaf] using (Finset.mem_filter.mp hi).2
      · intro k hk
        refine ⟨k.rev, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
          Fin.rev_rev k⟩
        simpa [T₀, fullCodeTree_leaf, Fin.rev_rev]
          using (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
    rw [hrev_sum]
    have hw_pref_iff : ∀ j : Fin n, w <+: T.leaf j ↔ w <+: baseDWord D hD m (pref j) := fun j ↦ by
      have hlen_drop : (T.leaf j).dropLast.length = m := by
        rw [List.length_dropLast, hleaf_len]; omega
      have hdrop_eq : baseDWord D hD m (pref j) = (T.leaf j).dropLast :=
        (baseDWord_eq_of_length_eq hD hlen_drop _ _ rfl).symm.trans
          (baseDWord_baseDVal D hD (T.leaf j).dropLast)
      rw [hdrop_eq]
      constructor
      · intro hp
        rcases List.prefix_or_prefix_of_prefix hp (List.dropLast_prefix (T.leaf j)) with h1 | h2
        · exact h1
        · have hlen := h2.length_le
          have hlen_eq : w.length = m := by omega
          exact (h2.eq_of_length (by rw [hlen_drop, hlen_eq])).symm ▸ List.prefix_refl _
      · intro hp; exact hp.trans (List.dropLast_prefix _)
    have hfib_w := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun j : Fin n ↦ w <+: T.leaf j))
      (t := Finset.univ.filter (fun k : Fin (D ^ m) ↦ w <+: baseDWord D hD m k))
      (g := pref) (f := fun j : Fin n ↦ P j.rev) (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (hw_pref_iff j).mp hj)
    rw [← hfib_w]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [qBase]
    rw [hT_rev_prob]
    simp_rw [hpref_iff k]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(hw_pref_iff j).mpr (by
      rw [h]; exact (Finset.mem_filter.mp hk).2), h⟩⟩
  have hT₀_props := (isHuffmanTree_iff_properties hD hDm_ge2 hQ_pos T₀).mp
    (fullCodeTree_isHuffmanTree_of_tail_ge hD hm_pos hQ_pos hQ_tail)
  have hT_rev_node_le : ∀ {w : List (Fin D)}, w ∈ T_rev.nodes → w.length ≤ m + 1 :=
    fun hw ↦ uniformCodeTree_node_length_le hD hn hw
  have hP1 : HasLevelProperty T_rev P := by
    intro u hu v hv hlt
    have hv_le := hT_rev_node_le hv
    by_cases hvm : v.length ≤ m
    · have hu₀ : u ∈ T₀.nodes := (mem_fullCodeTree_nodes_iff D m hD u).mpr (by omega)
      have hv₀ : v ∈ T₀.nodes := (mem_fullCodeTree_nodes_iff D m hD v).mpr hvm
      rw [hprob_eq u (by omega), hprob_eq v hvm]
      exact hT₀_props.1 u hu₀ v hv₀ hlt
    · obtain ⟨iv, rfl⟩ := (T_rev.isLeaf_iff_mem_range).mp
        (uniformCodeTree_isLeaf_of_length_eq hD hn hv (by omega))
      have hu₀ : u ∈ T₀.nodes := (mem_fullCodeTree_nodes_iff D m hD u).mpr (by omega)
      obtain ⟨i₀, hi₀⟩ := T₀.exists_leaf_prefix hu₀
      rw [T_rev.nodeProb_leaf, hprob_eq u (by omega)]
      have h1 : P iv ≤ P ⟨0, by omega⟩ := P.antitone (Fin.zero_le iv)
      have h2 : qBase ⟨0, hDm_pos⟩ ≤ T₀.nodeProb Q (T₀.leaf i₀) := by
        rw [T₀.nodeProb_leaf]; exact hqBase_mono (Fin.zero_le i₀.rev)
      have h3 : T₀.nodeProb Q (T₀.leaf i₀) ≤ T₀.nodeProb Q u := T₀.nodeProb_le_of_prefix Q hi₀
      have hq0_eq : qBase ⟨0, hDm_pos⟩ =
          ∑ j ∈ Finset.univ.filter (fun i : Fin n ↦ n - c₀ ≤ i.1), P j := by
        rw [hqBase_eq, ite_eq_left rfl]
      linarith
  have hmax_T_rev : T_rev.maxLevel = m + 1 := by
    refine le_antisymm (Finset.sup_le fun w hw ↦ hT_rev_node_le hw) ?_
    calc
      m + 1 = (T_rev.leaf ⟨0, by omega⟩).length := by
        rw [CodeTree.relabelLeaves_leaf]; exact (hleaf_len _).symm
      _ ≤ T_rev.maxLevel := T_rev.length_le_maxLevel (T_rev.leaf_isLeaf _).1
  have hP2 : HasMaxLevelSiblingProperty T_rev P := by
    obtain ⟨hu₀_mem, hu₀_int, hch_u₀, hothers⟩ :=
      uniformCodeTree_children_props_of_zero_shallow hD hn hnot h0
    let u₀ := baseDWord D hD m ⟨0, hDm_pos⟩
    have hch_rev : T_rev.children u₀ =
        (Finset.univ.filter (fun i : Fin n ↦ n - c₀ ≤ i.1)).image T_rev.leaf := by
      change T.children u₀ = _
      rw [hch_u₀]
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j.rev, by rw [Fin.val_rev]; omega,
          by simp only [T_rev, CodeTree.relabelLeaves_leaf, Fin.revPerm_apply, Fin.rev_rev]; rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i.rev, by rw [Fin.val_rev]; omega,
          by simp only [T_rev, CodeTree.relabelLeaves_leaf, Fin.revPerm_apply]; rfl⟩
    have hu₀_card : (T_rev.children u₀).card = c₀ := by
      rw [hch_rev, Finset.card_image_of_injective _ T_rev.leaf.injective]
      have hbij : Finset.univ.filter (fun i : Fin n ↦ n - c₀ ≤ i.1) =
          (Finset.range c₀).attach.image
            (fun a ↦ (⟨n - c₀ + a.1, by have := Finset.mem_range.mp a.2; omega⟩ : Fin n)) := by
        ext i
        have hi := i.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨i.1 - (n - c₀), by omega, Fin.ext (by dsimp; omega)⟩,
          fun ⟨_, _, h⟩ ↦ by rw [← h]; dsimp; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (by
        have := congrArg Fin.val h; dsimp at this; omega))]
      simp
    refine ⟨u₀, hu₀_mem, hu₀_int, by simp [u₀, hmax_T_rev], hu₀_card, ?_, ?_⟩
    · rw [hch_rev, Finset.image_val_of_injOn (fun a _ b _ h ↦ T_rev.leaf.injective h),
        Multiset.map_map]
      simp only [Function.comp_def, T_rev.nodeProb_leaf]
      rfl
    · intro v hv hint hv_ne
      exact hothers v hv hint hv_ne
  have hP3 : HasSiblingProperty T_rev P := by
    intro l
    by_cases hlm : l ≤ m
    · obtain ⟨L, hL_nodup, hL_mem, hL_pair, hL_sib⟩ := hT₀_props.2.2 l
      refine ⟨L, hL_nodup, ?_, ?_, hL_sib⟩
      · intro w
        rw [hL_mem, mem_fullCodeTree_nodes_iff]
        exact ⟨fun ⟨_, h⟩ ↦ ⟨mem_uniformCodeTree_nodes_of_le hD hn hnot (by omega), h⟩,
          fun ⟨_, h⟩ ↦ ⟨by omega, h⟩⟩
      · rw [List.pairwise_iff_getElem] at hL_pair ⊢
        intro a b ha hb hab
        have ha_in := (hL_mem L[a]).mp (List.getElem_mem ha)
        have hb_in := (hL_mem L[b]).mp (List.getElem_mem hb)
        rw [hprob_eq L[a] (by omega), hprob_eq L[b] (by omega)]
        exact hL_pair a b ha hb hab
    · by_cases hlm1 : l = m + 1
      · subst hlm1
        let idxs := (List.finRange n).reverse
        let L := idxs.map T_rev.leaf
        have hidxs_len : idxs.length = n := by simp [idxs]
        have hidxs_get : ∀ a : ℕ, (ha : a < idxs.length) →
            idxs[a] = (⟨a, hidxs_len ▸ ha⟩ : Fin n).rev := fun a ha ↦ by
          have ha_n : a < n := hidxs_len ▸ ha
          simp only [idxs, List.getElem_reverse, List.length_finRange, List.getElem_finRange]
          exact Fin.ext (by simp [Fin.val_rev]; omega)
        refine ⟨L, List.Nodup.map T_rev.leaf.injective
            (List.nodup_reverse.mpr (List.nodup_finRange n)), ?_, ?_, ?_⟩
        · intro w
          simp only [L, idxs, List.mem_map, List.mem_reverse, List.mem_finRange, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨(T_rev.leaf_isLeaf i).1, hleaf_len i.rev⟩
          · rintro ⟨hw_mem, hw_len⟩
            obtain ⟨i, rfl⟩ := (T_rev.isLeaf_iff_mem_range).mp
              (uniformCodeTree_isLeaf_of_length_eq hD hn hw_mem hw_len)
            exact ⟨i, rfl⟩
        · rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp only [L, List.getElem_map, T_rev.nodeProb_leaf]
          have ha' : a < idxs.length := by simpa [L] using ha
          have hb' : b < idxs.length := by simpa [L] using hb
          rw [hidxs_get a ha', hidxs_get b hb']
          refine P.antitone (Fin.rev_le_rev.mpr (Fin.le_def.mpr ?_))
          exact hab.le
        · intro a b c hab hbc hac
          simp only [L, List.get_eq_getElem, List.getElem_map] at hac ⊢
          have ha' : a.1 < idxs.length := by simpa [L] using a.2
          have hb' : b.1 < idxs.length := by simpa [L] using b.2
          have hc' : c.1 < idxs.length := by simpa [L] using c.2
          rw [hidxs_get a.1 ha', hidxs_get c.1 hc'] at hac
          rw [hidxs_get a.1 ha', hidxs_get b.1 hb']
          simp only [T_rev, CodeTree.relabelLeaves_leaf, Fin.revPerm_apply, Fin.rev_rev] at hac ⊢
          exact uniformCodeTree_leaf_dropLast_contiguous hD hn hnot h0
            (Fin.le_def.mpr (Fin.le_def.mp hab)) (Fin.le_def.mpr (Fin.le_def.mp hbc)) hac
      · refine ⟨[], List.nodup_nil, ?_, List.Pairwise.nil, fun i ↦ Fin.elim0 i⟩
        intro w; simp only [List.not_mem_nil, false_iff]
        intro ⟨hw_mem, hw_len⟩
        have := hT_rev_node_le hw_mem; omega
  exact isHuffmanTree_of_properties hD hn hP_pos hP1 hP2 hP3

/-- Complete characterization in the non-power zero-shallow regime (`uniformShallowLeafCount D n`
$= 0$, i.e. $2 \le n < D$ or $D^{m+1} - D + 2 \le n \le D^{m+1} - 1$ for $D \ge 3$): a positive
sorted PMF $P \in \mathcal{P}_n$ is a point of maximum of $\mathcal{L}_D$ if and only if
$\sum_{j = n - c_0}^{n - 1} P_j \ge P_0$, where $c_0 = \mathrm{huffmanFirstMergeSize}\,D\,n$. -/
theorem isPointOfMax_iff_of_zero_shallow {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    (hnot : n ≠ D ^ Nat.log D n) (h0 : uniformShallowLeafCount D n = 0)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i) :
    IsPointOfMax D P ↔
      P ⟨0, by omega⟩ ≤
        ∑ j ∈ Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1), P j := by
  have : NeZero n := ⟨by omega⟩
  by_cases hm0 : Nat.log D n = 0
  · have hlt : n < D := by
      have h := Nat.lt_pow_succ_log_self (by omega : 1 < D) n
      simpa [hm0] using h
    have hmerge : huffmanFirstMergeSize D n = n := by
      rw [huffmanFirstMergeSize_def, Nat.mod_eq_of_lt (by omega)]; omega
    have hrhs : P ⟨0, by omega⟩ ≤
        ∑ j ∈ Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1), P j := by
      have hall : Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1) =
          Finset.univ := by
        ext i; simp [hmerge]
      rw [hall, P.sum_eq_one]
      exact P.le_one _
    have hlhs : IsPointOfMax D P := by
      rw [isPointOfMax_iff_minExpectedLength_eq_uniform hD (by omega) hP_pos,
        minExpectedLength_eq_one_of_lt hD hn hlt P,
        minExpectedLength_eq_one_of_lt hD hn hlt (@SortedProbDist.uniform n ⟨by omega⟩)]
    exact ⟨fun _ ↦ hrhs, fun _ ↦ hlhs⟩
  · have hm_pos : 1 ≤ Nat.log D n := Nat.pos_of_ne_zero hm0
    let T := uniformCodeTree D n hD hn
    have hleaf_len : ∀ (Q : SortedProbDist n) (σ : Fin n ≃ Fin n),
        (T.relabelLeaves σ).expectedLength Q = (Nat.log D n + 1 : ℝ) := fun Q σ ↦ by
      rw [CodeTree.expectedLength_def]
      have hlen : ∀ i : Fin n, ((T.relabelLeaves σ).leaf i).length = Nat.log D n + 1 := fun i ↦ by
        rw [CodeTree.relabelLeaves_leaf, uniformCodeTree_leaf, uniformLeafWord_length,
          uniformLengthSeq_apply, h0]
        simp
      simp_rw [hlen, Nat.cast_add, Nat.cast_one, ← Finset.sum_mul, Q.sum_eq_one, one_mul]
    constructor
    · intro hP
      obtain ⟨hopt, hlen_eq, _⟩ := hwang_modified_optimalLengthSeq hD hn hP
      obtain ⟨T', hh', hlen_T'⟩ := exists_huffmanTree_of_isOptimalTree hD hn hP_pos hopt
      have hT'_leaf_len : ∀ i : Fin n, (T'.leaf i).length = Nat.log D n + 1 := fun i ↦ by
        let τ : Equiv.Perm (Fin n) := Tuple.sort (fun j ↦ (T'.leaf j).length)
        have hj := congrFun hlen_T' (τ.symm i)
        change (T'.leaf (τ (τ.symm i))).length = T.lengthSeq (τ.symm i) at hj
        rw [hlen_eq, uniformLengthSeq_apply, h0] at hj
        simpa [τ] using hj
      have hmax_T' : T'.maxLevel = Nat.log D n + 1 := by
        refine le_antisymm (Finset.sup_le fun w hw ↦ ?_) ?_
        · obtain ⟨i, hi⟩ := T'.exists_leaf_prefix hw
          exact hi.length_le.trans_eq (hT'_leaf_len i)
        · calc Nat.log D n + 1 = (T'.leaf ⟨0, by omega⟩).length := (hT'_leaf_len _).symm
            _ ≤ T'.maxLevel := T'.length_le_maxLevel (T'.leaf_isLeaf _).1
      obtain ⟨hP1, hP2, _⟩ := (isHuffmanTree_iff_properties hD hn hP_pos T').mp hh'
      obtain ⟨u, hu_mem, hu_int, hu_len, _, hu_mult, _⟩ := hP2
      have hsum_mult := congrArg Multiset.sum hu_mult
      simp only [Finset.sum_map_val] at hsum_mult
      rw [← T'.nodeProb_eq_sum_children P hu_int] at hsum_mult
      have h0_mem : T'.leaf ⟨0, by omega⟩ ∈ T'.nodes := (T'.leaf_isLeaf _).1
      have h0_len : (T'.leaf ⟨0, by omega⟩).length = Nat.log D n + 1 := hT'_leaf_len _
      have hlev := hP1 u hu_mem (T'.leaf ⟨0, by omega⟩) h0_mem (by omega)
      rwa [T'.nodeProb_leaf, hsum_mult] at hlev
    · intro htail
      have hh := isHuffmanTree_relabel_rev_of_zero_shallow hD hn hnot h0 hm_pos hP_pos htail
      have hmin_P : minExpectedLength D P = (Nat.log D n + 1 : ℝ) := by
        rw [← hh.isOptimal hD hn hP_pos, hleaf_len P Fin.revPerm]
      have hU_opt := isOptimalTree_uniformCodeTree D n hD hn
      have hmin_U : minExpectedLength D (@SortedProbDist.uniform n ⟨by omega⟩) =
          (Nat.log D n + 1 : ℝ) := by
        rw [isOptimalTree_iff] at hU_opt
        rw [← hU_opt]
        have heq_refl : uniformCodeTree D n hD hn = T.relabelLeaves (Equiv.refl _) :=
          CodeTree.ext rfl rfl
        rw [heq_refl, hleaf_len _ (Equiv.refl _)]
      rw [isPointOfMax_iff_minExpectedLength_eq_uniform hD (by omega) hP_pos, hmin_P, hmin_U]

/-! ### Unified Classification and Unsorted PMF Corollary -/

/-- Complete three-regime classification of strictly positive points of maximum of
$\mathcal{L}_D$ across all $D \ge 2$ and $n \ge 2$: power ($n = D^m$), non-power
shallow-positive, and non-power zero-shallow. -/
theorem isPointOfMax_iff_classification {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {P : SortedProbDist n} (hP_pos : ∀ i : Fin n, 0 < P i) :
    IsPointOfMax D P ↔
      if n = D ^ Nat.log D n then
        P ⟨0, by omega⟩ ≤ ∑ j ∈ Finset.univ.filter (fun i : Fin n ↦ n - D ≤ i.1), P j
      else if 1 ≤ uniformShallowLeafCount D n then
        P = @SortedProbDist.uniform n ⟨by omega⟩
      else
        P ⟨0, by omega⟩ ≤
          ∑ j ∈ Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1), P j := by
  by_cases hpow : n = D ^ Nat.log D n
  · rw [ite_eq_left hpow]
    generalize Nat.log D n = m at hpow
    subst hpow
    have hm : 1 ≤ m := by
      by_contra hm0
      have hm_z : m = 0 := by omega
      rw [hm_z, pow_zero] at hn; omega
    exact isPointOfMax_iff_of_pow hD hm hP_pos
  · rw [ite_eq_right hpow]
    by_cases hsh : 1 ≤ uniformShallowLeafCount D n
    · rw [ite_eq_left hsh]
      exact isPointOfMax_iff_of_one_le_shallow hD hn hpow hsh
    · rw [ite_eq_right hsh]
      exact isPointOfMax_iff_of_zero_shallow hD hn hpow (by omega) hP_pos

/-- Equality between the raw prefix-free infimum expected length for an arbitrary PMF `p` and
`minExpectedLength D (SortedProbDist.ofProbDist hp)`. -/
theorem minExpectedLength_ofProbDist {D n : ℕ} (p : Fin n → ℝ) (hp : IsProbDist p) :
    sInf { L : ℝ | ∃ c : Fin n → List (Fin D),
      IsPrefixFreeCode c ∧ L = expectedCodeLength hp.toPMF (fun i ↦ (c i).length) } =
      minExpectedLength D (SortedProbDist.ofProbDist hp) := by
  rw [minExpectedLength_def]
  congr 1
  ext L
  let σ := Tuple.sortDesc p
  let P := SortedProbDist.ofProbDist hp
  have hexp : ∀ c : Fin n → List (Fin D),
      expectedCodeLength P.toPMF (fun i ↦ (c (σ i)).length) =
        expectedCodeLength hp.toPMF (fun i ↦ (c i).length) := fun c ↦ by
    rw [expectedCodeLength_def, expectedCodeLength_def]
    calc
      ∑ i : Fin n, (P.toPMF i).toReal * ((c (σ i)).length : ℝ)
        = ∑ i : Fin n, p (σ i) * ((c (σ i)).length : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hto : (P.toPMF i).toReal = P i := P.isProbDist.toReal_toPMF_apply i
          rw [hto, SortedProbDist.ofProbDist_apply, TauCeti.decSort_eq_comp_sortDesc]
          rfl
      _ = ∑ i : Fin n, p i * ((c i).length : ℝ) :=
          Equiv.sum_comp σ (fun i ↦ p i * ((c i).length : ℝ))
      _ = ∑ i : Fin n, (hp.toPMF i).toReal * ((c i).length : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hp.toReal_toPMF_apply]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c ∘ σ, hc.comp_equiv σ, (hexp c).symm⟩
  · rintro ⟨c', hc', rfl⟩
    refine ⟨c' ∘ σ.symm, hc'.comp_equiv σ.symm, ?_⟩
    simpa [Function.comp_def] using hexp (c' ∘ σ.symm)

/-- Unsorted-PMF classification corollary: a strictly positive `p : Fin n → ℝ` (`IsProbDist p`,
$D \ge 2$, $n \ge 2$) maximizes $\mathcal{L}_D$ iff its sorted rearrangement
`P = SortedProbDist.ofProbDist hp` satisfies the three-regime condition. -/
theorem isPointOfMax_ofProbDist_iff_classification {D n : ℕ} (hD : 2 ≤ D) (hn : 2 ≤ n)
    {p : Fin n → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i : Fin n, 0 < p i) :
    (∀ q : Fin n → ℝ, ∀ hq : IsProbDist q, (∀ i : Fin n, 0 < q i) →
      sInf { L : ℝ | ∃ c : Fin n → List (Fin D),
        IsPrefixFreeCode c ∧ L = expectedCodeLength hq.toPMF (fun i ↦ (c i).length) } ≤
      sInf { L : ℝ | ∃ c : Fin n → List (Fin D),
        IsPrefixFreeCode c ∧ L = expectedCodeLength hp.toPMF (fun i ↦ (c i).length) }) ↔
      let P := SortedProbDist.ofProbDist hp
      if n = D ^ Nat.log D n then
        P ⟨0, by omega⟩ ≤ ∑ j ∈ Finset.univ.filter (fun i : Fin n ↦ n - D ≤ i.1), P j
      else if 1 ≤ uniformShallowLeafCount D n then
        ∀ i : Fin n, p i = (n : ℝ)⁻¹
      else
        P ⟨0, by omega⟩ ≤
          ∑ j ∈ Finset.univ.filter (fun i : Fin n ↦ n - huffmanFirstMergeSize D n ≤ i.1),
            P j := by
  have : NeZero n := ⟨by omega⟩
  let P := SortedProbDist.ofProbDist hp
  have hP_pos : ∀ i : Fin n, 0 < P i := fun i ↦ by
    rw [SortedProbDist.ofProbDist_apply, TauCeti.decSort_eq_comp_sortDesc]
    exact hp_pos _
  have hmax_iff : (∀ q : Fin n → ℝ, ∀ hq : IsProbDist q, (∀ i : Fin n, 0 < q i) →
      sInf { L : ℝ | ∃ c : Fin n → List (Fin D),
        IsPrefixFreeCode c ∧ L = expectedCodeLength hq.toPMF (fun i ↦ (c i).length) } ≤
      sInf { L : ℝ | ∃ c : Fin n → List (Fin D),
        IsPrefixFreeCode c ∧ L = expectedCodeLength hp.toPMF (fun i ↦ (c i).length) }) ↔
      IsPointOfMax D P := by
    simp_rw [minExpectedLength_ofProbDist]
    constructor
    · intro h
      refine ⟨hP_pos, fun Q hQ_pos ↦ ?_⟩
      simpa only [SortedProbDist.ofProbDist_self] using h Q Q.isProbDist hQ_pos
    · intro hmax q hq hq_pos
      exact hmax.2 (SortedProbDist.ofProbDist hq) fun i ↦ by
        rw [SortedProbDist.ofProbDist_apply, TauCeti.decSort_eq_comp_sortDesc]
        exact hq_pos _
  have hunif_iff : P = SortedProbDist.uniform n ↔ ∀ i : Fin n, p i = (n : ℝ)⁻¹ := by
    constructor
    · intro h i
      let σ := Tuple.sortDesc p
      have h1 := congrFun (congrArg (fun Q : SortedProbDist n ↦ (Q : Fin n → ℝ)) h) (σ.symm i)
      rw [SortedProbDist.ofProbDist_apply, TauCeti.decSort_eq_comp_sortDesc,
        SortedProbDist.uniform_apply] at h1
      simpa [σ] using h1
    · intro h
      have hp_eq : p = (SortedProbDist.uniform n : Fin n → ℝ) := funext fun i ↦ by
        rw [SortedProbDist.uniform_apply]; exact h i
      subst hp_eq
      exact SortedProbDist.ofProbDist_self (SortedProbDist.uniform n)
  rw [hmax_iff, isPointOfMax_iff_classification hD hn hP_pos]
  by_cases hpow : n = D ^ Nat.log D n
  · simp_rw [ite_eq_left hpow]; rfl
  · by_cases hsh : 1 ≤ uniformShallowLeafCount D n
    · simp_rw [ite_eq_right hpow, ite_eq_left hsh]; rw [hunif_iff]
    · simp_rw [ite_eq_right hpow, ite_eq_right hsh]; rfl

/-! ### Source Erratum Disproofs (`D = 3, n = 8`) and Non-Vacuity Witnesses -/

/-- The 8-point strictly positive non-uniform PMF $P_8 = (1/7, 1/7, 1/7, 1/7, 1/7, 1/7, 1/14,
1/14) \neq U_8$, which attains $\mathcal{L}_3(P_8) = 2 = \mathcal{L}_3(U_8)$ despite $8$ not
being a power of $3$. -/
@[expose] def eightPointCounterexample : SortedProbDist 8 where
  toFun i := if i.1 < 6 then (1 : ℝ) / 7 else 1 / 14
  nonneg i := by split_ifs <;> norm_num
  sum_eq_one := by
    rw [Fin.sum_univ_eight]
    norm_num
  antitone i j hij := by
    have hij' : i.1 ≤ j.1 := hij
    dsimp only
    split_ifs <;> first | (norm_num; done) | omega

@[simp, grind =]
lemma eightPointCounterexample_apply (i : Fin 8) :
    eightPointCounterexample i = if i.1 < 6 then (1 : ℝ) / 7 else 1 / 14 := rfl

/-- `eightPointCounterexample` has strictly positive probabilities. -/
lemma eightPointCounterexample_pos (i : Fin 8) : 0 < eightPointCounterexample i := by
  rw [eightPointCounterexample_apply]
  split_ifs <;> norm_num

/-- `eightPointCounterexample` is distinct from the uniform distribution $U_8$. -/
lemma eightPointCounterexample_ne_uniform :
    eightPointCounterexample ≠ SortedProbDist.uniform 8 := by
  intro h
  have h0 := congrArg (fun Q : SortedProbDist 8 ↦ Q 0) h
  rw [eightPointCounterexample_apply, SortedProbDist.uniform_apply] at h0
  norm_num at h0

/-- For $D = 3$ and $n = 8$, `eightPointCounterexample` is a point of maximum of $\mathcal{L}_3$
with minimum expected length $2$. -/
theorem eightPointCounterexample_isPointOfMax :
    IsPointOfMax 3 eightPointCounterexample ∧
      minExpectedLength 3 eightPointCounterexample = 2 := by
  have hlog : Nat.log 3 8 = 1 := by
    refine Nat.eq_of_le_of_lt_succ (Nat.le_log_of_pow_le (by norm_num) (by norm_num))
      (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))
  have hic : uniformInternalCount 3 8 = 3 := by
    rw [uniformInternalCount_def, hlog]; norm_num
  have h0 : uniformShallowLeafCount 3 8 = 0 := by
    rw [uniformShallowLeafCount_def, hlog, hic]; norm_num
  have hnot : (8 : ℕ) ≠ 3 ^ Nat.log 3 8 := by rw [hlog]; norm_num
  have hmerge : huffmanFirstMergeSize 3 8 = 2 := by
    rw [huffmanFirstMergeSize_def]
  have htail : eightPointCounterexample ⟨0, by norm_num⟩ ≤
      ∑ j ∈ Finset.univ.filter (fun i : Fin 8 ↦ 8 - huffmanFirstMergeSize 3 8 ≤ i.1),
        eightPointCounterexample j := by
    rw [hmerge, Finset.sum_filter, Fin.sum_univ_eight]
    simp only [eightPointCounterexample_apply]
    norm_num
  have hmax : IsPointOfMax 3 eightPointCounterexample :=
    (isPointOfMax_iff_of_zero_shallow (by norm_num) (by norm_num) hnot h0
      eightPointCounterexample_pos).mpr htail
  have hlen : minExpectedLength 3 eightPointCounterexample = 2 := by
    have hopt := (hwang_modified_optimalLengthSeq (by norm_num) (by norm_num) hmax).1
    rw [isOptimalTree_iff] at hopt
    rw [← hopt, CodeTree.expectedLength_def]
    have hleaf : ∀ i : Fin 8,
        ((uniformCodeTree 3 8 (by norm_num) (by norm_num)).leaf i).length = 2 := fun i ↦ by
      rw [uniformCodeTree_leaf, uniformLeafWord_length, uniformLengthSeq_apply, h0, hlog]
      simp
    simp_rw [hleaf, Nat.cast_ofNat, ← Finset.sum_mul, eightPointCounterexample.sum_eq_one,
      one_mul]
  exact ⟨hmax, hlen⟩

/-- Counterexample-based refutation showing it is false that for every $D \ge 2$ and $n \ge 2$ not
a power of $D$, every point of maximum $P \in \mathcal{P}_n$ must equal $U_n$. -/
theorem refuted_hwang_modified_non_pow :
    ¬ (∀ (D n : ℕ) [NeZero n], 2 ≤ D → 2 ≤ n → (∀ m : ℕ, n ≠ D ^ m) →
      ∀ P : SortedProbDist n, IsPointOfMax D P → P = SortedProbDist.uniform n) := by
  intro h
  have hnot : ∀ m : ℕ, (8 : ℕ) ≠ 3 ^ m := fun m hm ↦ by
    rcases lt_or_ge m 2 with hm2 | hm2
    · interval_cases m <;> norm_num at hm
    · have h9 : 9 ≤ 3 ^ m := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
      omega
  exact eightPointCounterexample_ne_uniform
    (h 3 8 (by norm_num) (by norm_num) hnot eightPointCounterexample
      eightPointCounterexample_isPointOfMax.1)

/-- Counterexample-based refutation showing there exist $D \ge 2$, $n \ge 2$ not a power of $D$,
and a strictly positive PMF $P \neq U_n$ attaining $\mathcal{L}_D(P) = \mathcal{L}_D(U_n)$. -/
theorem refuted_huffman_main_non_pow :
    ¬ (∀ (D n : ℕ) [NeZero n], 2 ≤ D → 2 ≤ n → (∀ m : ℕ, n ≠ D ^ m) →
      ∀ P : SortedProbDist n, (∀ i, 0 < P i) →
        (minExpectedLength D P = minExpectedLength D (SortedProbDist.uniform n) ↔
          P = SortedProbDist.uniform n)) := by
  intro h
  have hnot : ∀ m : ℕ, (8 : ℕ) ≠ 3 ^ m := fun m hm ↦ by
    rcases lt_or_ge m 2 with hm2 | hm2
    · interval_cases m <;> norm_num at hm
    · have h9 : 9 ≤ 3 ^ m := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
      omega
  have heq_len : minExpectedLength 3 eightPointCounterexample =
      minExpectedLength 3 (SortedProbDist.uniform 8) :=
    (isPointOfMax_iff_minExpectedLength_eq_uniform (by norm_num) (by norm_num)
      eightPointCounterexample_pos).mp eightPointCounterexample_isPointOfMax.1
  exact eightPointCounterexample_ne_uniform
    ((h 3 8 (by norm_num) (by norm_num) hnot eightPointCounterexample
      eightPointCounterexample_pos).mp heq_len)

/-- Non-vacuity witness for the power regime ($D = 2, n = 4 = 2^2$): the non-uniform positive PMF
$(3/8, 1/4, 1/4, 1/8)$ is a point of maximum of $\mathcal{L}_2$. -/
theorem nonvacuous_pow_non_uniform :
    ∃ P : SortedProbDist 4,
      (∀ i : Fin 4, 0 < P i) ∧ P ≠ SortedProbDist.uniform 4 ∧ IsPointOfMax 2 P := by
  let P : SortedProbDist 4 :=
    { toFun := ![3 / 8, 1 / 4, 1 / 4, 1 / 8]
      nonneg := fun i ↦ by fin_cases i <;> norm_num
      sum_eq_one := by rw [Fin.sum_univ_four]; norm_num
      antitone := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | norm_num }
  have hpos : ∀ i : Fin 4, 0 < P i := fun i ↦ by fin_cases i <;> dsimp [P] <;> norm_num
  have hne : P ≠ SortedProbDist.uniform 4 := fun h ↦ by
    have h0 := congrArg (fun Q : SortedProbDist 4 ↦ Q 0) h
    dsimp [P] at h0
    norm_num at h0
  have htail : P ⟨0, by norm_num⟩ ≤
      ∑ j ∈ Finset.univ.filter (fun i : Fin 4 ↦ 2 ^ 2 - 2 ≤ i.1), P j := by
    rw [Finset.sum_filter, Fin.sum_univ_four]
    dsimp [P]
    norm_num
  exact ⟨P, hpos, hne, (isPointOfMax_iff_of_pow (D := 2) (m := 2) (by norm_num) (by norm_num)
    hpos).mpr htail⟩

/-- Non-vacuity witnesses for the non-power shallow-positive regime ($D = 2, n = 3$):
$U_3$ is a point of maximum, while $(1/2, 1/4, 1/4)$ is positive and not a point of maximum. -/
theorem nonvacuous_shallow_pos :
    (1 ≤ uniformShallowLeafCount 2 3 ∧ IsPointOfMax 2 (SortedProbDist.uniform 3)) ∧
      ∃ P : SortedProbDist 3, (∀ i : Fin 3, 0 < P i) ∧ ¬ IsPointOfMax 2 P := by
  have hlog : Nat.log 2 3 = 1 := by
    refine Nat.eq_of_le_of_lt_succ (Nat.le_log_of_pow_le (by norm_num) (by norm_num))
      (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))
  have hnot : (3 : ℕ) ≠ 2 ^ Nat.log 2 3 := by rw [hlog]; norm_num
  let P : SortedProbDist 3 :=
    { toFun := ![1 / 2, 1 / 4, 1 / 4]
      nonneg := fun i ↦ by fin_cases i <;> norm_num
      sum_eq_one := by rw [Fin.sum_univ_three]; norm_num
      antitone := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | norm_num }
  have hne : P ≠ SortedProbDist.uniform 3 := fun h ↦ by
    have h0 := congrArg (fun Q : SortedProbDist 3 ↦ Q 0) h
    dsimp [P] at h0
    norm_num at h0
  refine ⟨⟨uniformShallowLeafCount_two_pos (by norm_num) hnot,
    isPointOfMax_uniform 2 3 (by norm_num) (by norm_num)⟩,
    P, fun i ↦ by fin_cases i <;> dsimp [P] <;> norm_num, fun hmax ↦
      hne (eq_uniform_of_isPointOfMax_two (by norm_num) hnot hmax)⟩

end Papers.arxiv_1903_03755
