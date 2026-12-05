module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg P. Bachmann, "The SuperM-Tree:
   Indexing metric spaces with sized objects", arXiv:1901.11453,
   https://arxiv.org/abs/1901.11453. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_1901_11453.MetricSubsetSpace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Windowed L2 Distance on Subsequences (Section 2.1, Proposition 4)

This module formalizes Section 2.1 (`sec:l2subseq`, `main.tex:263-322`) of Jörg P. Bachmann,
*"The SuperM-Tree: Indexing metric spaces with sized objects"* (`arXiv:1901.11453`).

## Main definitions

* `Papers.arxiv_1901_11453.lengthPreorder`: The canonical length total preorder on finite
  sequences (`S ⊑ T ↔ |S| ≤ |T|`, `main.tex:267`).
* `Papers.arxiv_1901_11453.subseq`: Contiguous subsequence `T_j^ℓ := (T.drop j).take ℓ`
  (`main.tex:212`).
* `Papers.arxiv_1901_11453.l2WindowDist`: Euclidean window distance between `S` and `T_j^{|S|}`
  over an arbitrary metric space `α` (generalizing `ℝ` per `main.tex:278`).
* `Papers.arxiv_1901_11453.l2SubseqDist`: Minimum windowed L2 distance `d₂(S, T)` over all
  valid offsets `j` (`main.tex:270`).

## Main results

* `Papers.arxiv_1901_11453.l2SubseqDist_triangle_eq_length`,
  `Papers.arxiv_1901_11453.l2SubseqDist_subseq_mono`, and
  `Papers.arxiv_1901_11453.l2SubseqDist_le_subseq`: The three intermediate inequalities
  (`eq:l2triangle_1`, `eq:l2triangle_2`, `eq:l2triangle_3`) in the proof of Proposition 4.
* `Papers.arxiv_1901_11453.l2PseudoMetricSubsetSpace`: Repaired Proposition 4
  (`prop:l2metricsubsetspace`, `main.tex:274-277`) showing `(List α, lengthPreorder, d₂)` is a
  `PseudoMetricSubsetSpace` for every metric space `α`.
* `Papers.arxiv_1901_11453.l2SubseqDist_eq_zero_iff` and
  `Papers.arxiv_1901_11453.l2SubseqDist_eq_zero_iff_eq_of_length_eq`: Exact zero-distance
  characterization (contiguous subsequence containment) and same-size separation.
* `Papers.arxiv_1901_11453.l2SubseqDist_counterexample` and
  `Papers.arxiv_1901_11453.not_metricSubsetSpace_l2SubseqDist`: Disproof showing that the
  literal separation axiom `S₂` (`d₂(S, T) = 0 ↔ S = T`) fails on `S = [0], T = [0, 1]`,
  independent of how `d₂` is extended to pairs with `|S| > |T|`.
-/

public section

namespace Papers.arxiv_1901_11453

/-- The canonical length total preorder on finite sequences: `S ⊑ T ↔ |S| ≤ |T|`
(`main.tex:267`). -/
def lengthPreorder (α : Type*) : TotalPreorder (List α) :=
  TotalPreorder.ofMap List.length

/-- Characterization of `lengthPreorder`. -/
@[simp]
theorem lengthPreorder_le {α : Type*} (S T : List α) :
    (lengthPreorder α).le S T ↔ S.length ≤ T.length :=
  TotalPreorder.ofMap_le List.length S T

/-- Contiguous subsequence `T_j^ℓ` of `T` starting at `0`-based index `j` with length `ℓ`
(`main.tex:212`). -/
def subseq {α : Type*} (T : List α) (j ℓ : ℕ) : List α :=
  (T.drop j).take ℓ

/-- Length of a valid contiguous subsequence `T_j^ℓ` when `j + ℓ ≤ |T|`. -/
@[simp]
theorem subseq_length {α : Type*} {T : List α} {j ℓ : ℕ} (h : j + ℓ ≤ T.length) :
    (subseq T j ℓ).length = ℓ := by
  simp only [subseq, List.length_take, List.length_drop]
  omega

/-- Element access into a valid contiguous subsequence `T_j^ℓ`. -/
theorem subseq_getElem {α : Type*} {T : List α} {j ℓ i : ℕ}
    (h : j + ℓ ≤ T.length) (hi : i < (subseq T j ℓ).length) :
    (subseq T j ℓ)[i] = T[j + i]'(by rw [subseq_length h] at hi; omega) := by
  simp only [subseq, List.getElem_take, List.getElem_drop]

/-- Full-length subsequence starting at `0` recovers `T`. -/
@[simp]
theorem subseq_zero_length {α : Type*} (T : List α) :
    subseq T 0 T.length = T := by
  simp [subseq]

/-- Zero-length subsequence is always empty. -/
@[simp]
theorem subseq_zero {α : Type*} (T : List α) (j : ℕ) :
    subseq T j 0 = [] := by
  simp [subseq]

/-- Length-1 subsequence starting at index `0` of `a :: T` is `[a]`. -/
@[simp]
theorem subseq_cons_zero_one {α : Type*} (a : α) (T : List α) :
    subseq (a :: T) 0 1 = [a] := by
  simp [subseq]

/-- Decomposition of a sequence around a contiguous subsequence `T_j^ℓ`. -/
theorem subseq_decomp {α : Type*} (T : List α) (j ℓ : ℕ) :
    T = T.take j ++ (subseq T j ℓ ++ T.drop (j + ℓ)) := by
  unfold subseq
  rw [← List.drop_drop (i := ℓ) (j := j), List.take_append_drop, List.take_append_drop]

/-- Extracting the middle factor of a three-part concatenation as a contiguous subsequence. -/
theorem subseq_append_middle {α : Type*} (U₁ U' U₃ : List α) :
    subseq (U₁ ++ U' ++ U₃) U₁.length U'.length = U' := by
  unfold subseq
  rw [List.append_assoc, List.drop_left, List.take_left]

/-- Subsequence of a subsequence shifts the starting offset additively. -/
theorem subseq_subseq {α : Type*} (T : List α) (t s ℓ : ℕ) {L : ℕ} (hs : s + ℓ ≤ L) :
    subseq (subseq T t L) s ℓ = subseq T (t + s) ℓ := by
  simp only [subseq, List.drop_take, List.drop_drop, List.take_take]
  congr 1
  omega

/-- Windowed L2 distance between `S` and the length-`|S|` window of `T` starting at offset `j`,
for elements of an arbitrary metric space `α` (`main.tex:270, 278`). -/
noncomputable def l2WindowDist {α : Type*} [MetricSpace α]
    (S T : List α) (j : ℕ) (hj : j + S.length ≤ T.length) : ℝ :=
  Real.sqrt (∑ i : Fin S.length, dist (S[i.1]'i.2) (T[j + i.1]'(by omega)) ^ 2)

/-- Nonnegativity of `l2WindowDist`. -/
theorem l2WindowDist_nonneg {α : Type*} [MetricSpace α]
    (S T : List α) (j : ℕ) (hj : j + S.length ≤ T.length) :
    0 ≤ l2WindowDist S T j hj :=
  Real.sqrt_nonneg _

/-- On real-valued sequences, `l2WindowDist` matches `√(∑_i (S_i - T_{i+j})^2)` verbatim
(`main.tex:270`). -/
theorem l2WindowDist_real_eq (S T : List ℝ) (j : ℕ) (hj : j + S.length ≤ T.length) :
    l2WindowDist S T j hj =
      Real.sqrt (∑ i : Fin S.length, (S[i.1]'i.2 - T[i.1 + j]'(by omega)) ^ 2) := by
  unfold l2WindowDist
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.dist_eq, sq_abs]
  congr 3
  omega

/-- `l2WindowDist` is invariant under replacing `T` with its length-`|S|` window `T_j^{|S|}`. -/
theorem l2WindowDist_subseq {α : Type*} [MetricSpace α]
    (S T : List α) (j : ℕ) (hj : j + S.length ≤ T.length) :
    l2WindowDist S (subseq T j S.length) 0 (by rw [subseq_length hj]; omega) =
      l2WindowDist S T j hj := by
  unfold l2WindowDist
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : 0 + i.1 < (subseq T j S.length).length := by
    rw [subseq_length hj]; omega
  rw [subseq_getElem hj hi]
  congr 3
  omega

/-- `l2WindowDist S S 0 = 0`. -/
theorem l2WindowDist_self {α : Type*} [MetricSpace α] (S : List α) :
    l2WindowDist S S 0 (by omega) = 0 := by
  unfold l2WindowDist
  have hsum : (∑ i : Fin S.length, dist (S[i.1]'i.2) (S[0 + i.1]'(by omega)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hidx : S[0 + i.1]'(by omega) = S[i.1]'i.2 := by congr 1; omega
    rw [hidx, dist_self]
    ring
  rw [hsum, Real.sqrt_zero]

/-- `l2WindowDist S T j hj = 0` iff the length-`|S|` window `T_j^{|S|}` equals `S`. -/
theorem l2WindowDist_eq_zero_iff {α : Type*} [MetricSpace α]
    (S T : List α) (j : ℕ) (hj : j + S.length ≤ T.length) :
    l2WindowDist S T j hj = 0 ↔ subseq T j S.length = S := by
  unfold l2WindowDist
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin S.length)),
      0 ≤ dist (S[i.1]'i.2) (T[j + i.1]'(by omega)) ^ 2 := fun _ _ ↦ sq_nonneg _
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg hnonneg),
    Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h
    refine List.ext_getElem (subseq_length hj) fun i hi₁ hi₂ ↦ ?_
    rw [subseq_getElem hj hi₁]
    have hi0 := h ⟨i, hi₂⟩ (Finset.mem_univ _)
    have hd : dist (S[i]'hi₂) (T[j + i]'(by omega)) = 0 := sq_eq_zero_iff.mp hi0
    exact (dist_eq_zero.mp hd).symm
  · intro h i _
    have hi₁ : i.1 < (subseq T j S.length).length := by rw [subseq_length hj]; exact i.2
    have heq : T[j + i.1]'(by omega) = S[i.1]'i.2 := by
      rw [← subseq_getElem hj hi₁]
      simp [h]
    rw [heq, dist_self]
    ring

/-- Private Minkowski-type inequality for nonnegative finite tuples via Cauchy–Schwarz. -/
private lemma sqrt_sum_sq_le_add {n : ℕ} {a b c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hle : ∀ i, c i ≤ a i + b i) :
    Real.sqrt (∑ i, c i ^ 2) ≤ Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2) := by
  have hA : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hB : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hC : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hcs : (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i ^ 2) * (∑ i, b i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hcs_sqrt : ∑ i, a i * b i ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le hcs
  have hsum_le : ∑ i, c i ^ 2 ≤ ∑ i, (a i + b i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact pow_le_pow_left₀ (hc i) (hle i) 2
  have hexpand : ∑ i, (a i + b i) ^ 2 =
      (∑ i, a i ^ 2) + 2 * (∑ i, a i * b i) + (∑ i, b i ^ 2) := by
    have hpt : ∀ i : Fin n, (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := fun i ↦ by
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : ∑ i, c i ^ 2 ≤ (Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2)) ^ 2 := by
    have hrhs : (Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2)) ^ 2 =
        (∑ i, a i ^ 2) + 2 * (Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2)) +
          (∑ i, b i ^ 2) := by
      rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
      ring
    linarith
  calc Real.sqrt (∑ i, c i ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2) :=
        Real.sqrt_sq (by positivity)

/-- Windowed L2 subsequence distance `d₂(S, T)` (`main.tex:270`): the minimum of
`l2WindowDist S T j` over all valid window offsets `j ∈ {0, …, |T| - |S|}` when `|S| ≤ |T|`,
totalized to `0` when `|S| > |T|`. -/
noncomputable def l2SubseqDist {α : Type*} [MetricSpace α] (S T : List α) : ℝ :=
  if h : S.length ≤ T.length then
    (Finset.range (T.length - S.length + 1)).inf' (Finset.nonempty_range_iff.mpr (by omega))
      fun j ↦ if hj : j + S.length ≤ T.length then l2WindowDist S T j hj else 0
  else 0

/-- Nonnegativity of `l2SubseqDist`. -/
theorem l2SubseqDist_nonneg {α : Type*} [MetricSpace α] (S T : List α) :
    0 ≤ l2SubseqDist S T := by
  unfold l2SubseqDist
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro j _
    split_ifs with hj
    · exact l2WindowDist_nonneg S T j hj
    · exact le_rfl
  · exact le_rfl

/-- `l2SubseqDist S T` is at most `l2WindowDist S T j hj` for every valid offset `j`. -/
theorem l2SubseqDist_le_window {α : Type*} [MetricSpace α]
    (S T : List α) (j : ℕ) (hj : j + S.length ≤ T.length) :
    l2SubseqDist S T ≤ l2WindowDist S T j hj := by
  have hlen : S.length ≤ T.length := by omega
  unfold l2SubseqDist
  simp only [hlen, ↓reduceDIte]
  have hmem : j ∈ Finset.range (T.length - S.length + 1) := by
    rw [Finset.mem_range]; omega
  calc (Finset.range (T.length - S.length + 1)).inf' _ _
      ≤ (if hj' : j + S.length ≤ T.length then l2WindowDist S T j hj' else 0) :=
        Finset.inf'_le _ hmem
    _ = l2WindowDist S T j hj := by simp only [hj, ↓reduceDIte]

/-- When `|S| = |T|`, `l2SubseqDist S T` equals `l2WindowDist S T 0`. -/
theorem l2SubseqDist_eq_window_of_length_eq {α : Type*} [MetricSpace α]
    {S T : List α} (h : S.length = T.length) :
    l2SubseqDist S T = l2WindowDist S T 0 (by omega) := by
  have hlen : S.length ≤ T.length := by omega
  have h0 : 0 + S.length ≤ T.length := by omega
  unfold l2SubseqDist
  simp only [hlen, ↓reduceDIte]
  have hr : T.length - S.length + 1 = 1 := by omega
  have hset : Finset.range (T.length - S.length + 1) = {0} := by
    rw [hr, Finset.range_one]
  refine le_antisymm ?_ ?_
  · have hmem : 0 ∈ Finset.range (T.length - S.length + 1) := by
      rw [hset]; exact Finset.mem_singleton_self 0
    calc (Finset.range (T.length - S.length + 1)).inf' _ _
        ≤ (if hj : 0 + S.length ≤ T.length then l2WindowDist S T 0 hj else 0) :=
          Finset.inf'_le _ hmem
      _ = l2WindowDist S T 0 h0 := by simp only [h0, ↓reduceDIte]
  · rw [Finset.le_inf'_iff]
    intro j hj
    rw [hset, Finset.mem_singleton] at hj
    subst hj
    simp only [h0, ↓reduceDIte, le_rfl]

/-- For any valid offset `j`, `d₂(S, T_j^{|S|}) = l2WindowDist S T j hj`. -/
theorem l2SubseqDist_subseq_eq_window {α : Type*} [MetricSpace α]
    (S T : List α) (j : ℕ) (hj : j + S.length ≤ T.length) :
    l2SubseqDist S (subseq T j S.length) = l2WindowDist S T j hj := by
  rw [l2SubseqDist_eq_window_of_length_eq (subseq_length hj).symm]
  exact l2WindowDist_subseq S T j hj

/-- Reflexivity: `d₂(S, S) = 0`. -/
theorem l2SubseqDist_self {α : Type*} [MetricSpace α] (S : List α) :
    l2SubseqDist S S = 0 := by
  rw [l2SubseqDist_eq_window_of_length_eq rfl, l2WindowDist_self]

/-- Attainment of the minimum window offset (`main.tex:281-285`): for `|S| ≤ |T|`, there exists
`s` with `s + |S| ≤ |T|` and `d₂(S, T) = d₂(S, T_s^{|S|})`. -/
theorem exists_optimal_l2Window {α : Type*} [MetricSpace α]
    {S T : List α} (h : S.length ≤ T.length) :
    ∃ s : ℕ, ∃ hs : s + S.length ≤ T.length,
      l2SubseqDist S T = l2SubseqDist S (subseq T s S.length) ∧
      l2SubseqDist S T = l2WindowDist S T s hs := by
  have hne : (Finset.range (T.length - S.length + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)
  obtain ⟨s, hs_mem, hs_eq⟩ := Finset.exists_mem_eq_inf' hne
    (fun j ↦ if hj : j + S.length ≤ T.length then l2WindowDist S T j hj else 0)
  have hs : s + S.length ≤ T.length := by
    rw [Finset.mem_range] at hs_mem; omega
  have hval : l2SubseqDist S T = l2WindowDist S T s hs := by
    unfold l2SubseqDist
    simp only [h, ↓reduceDIte]
    rw [hs_eq]
    simp only [hs, ↓reduceDIte]
  refine ⟨s, hs, ?_, hval⟩
  rw [hval, l2SubseqDist_subseq_eq_window S T s hs]

/-- Inequality (1) in the proof of Proposition 4 (`eq:l2triangle_1`, `main.tex:298`):
the L2 triangle inequality on equal-length sequences. -/
theorem l2SubseqDist_triangle_eq_length {α : Type*} [MetricSpace α]
    {A B C : List α} (hAB : A.length = B.length) (hBC : B.length = C.length) :
    l2SubseqDist A C ≤ l2SubseqDist A B + l2SubseqDist B C := by
  have hAC : A.length = C.length := hAB.trans hBC
  rw [l2SubseqDist_eq_window_of_length_eq hAC,
    l2SubseqDist_eq_window_of_length_eq hAB,
    l2SubseqDist_eq_window_of_length_eq hBC]
  unfold l2WindowDist
  let a : Fin A.length → ℝ := fun i ↦ dist (A[i.1]'i.2) (B[i.1]'(by omega))
  let b : Fin A.length → ℝ := fun i ↦ dist (B[i.1]'(by omega)) (C[i.1]'(by omega))
  let c : Fin A.length → ℝ := fun i ↦ dist (A[i.1]'i.2) (C[i.1]'(by omega))
  have hC_eq : (∑ i : Fin A.length, dist (A[i.1]'i.2) (C[0 + i.1]'(by omega)) ^ 2) =
      ∑ i : Fin A.length, c i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [c, zero_add]
  have hA_eq : (∑ i : Fin A.length, dist (A[i.1]'i.2) (B[0 + i.1]'(by omega)) ^ 2) =
      ∑ i : Fin A.length, a i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [a, zero_add]
  have hB_eq : (∑ i : Fin B.length, dist (B[i.1]'i.2) (C[0 + i.1]'(by omega)) ^ 2) =
      ∑ i : Fin A.length, b i ^ 2 := by
    refine Finset.sum_equiv (finCongr hAB.symm) (fun _ ↦ by simp) (fun i _ ↦ ?_)
    simp only [b, finCongr_apply, Fin.val_cast, zero_add]
  rw [hC_eq, hA_eq, hB_eq]
  exact sqrt_sum_sq_le_add (fun _ ↦ dist_nonneg) (fun i ↦ dist_triangle _ _ _)

/-- Inequality (2) in the proof of Proposition 4 (`eq:l2triangle_2`, `main.tex:304-307`):
monotonicity of equal-length L2 distance when restricting to a subwindow `[s, s + ℓ)`. -/
theorem l2SubseqDist_subseq_mono {α : Type*} [MetricSpace α]
    {T U : List α} {s t ℓ : ℕ} (hs : s + ℓ ≤ T.length) (ht : t + T.length ≤ U.length) :
    l2SubseqDist (subseq T s ℓ) (subseq U (t + s) ℓ) ≤ l2SubseqDist T (subseq U t T.length) := by
  have hts : t + s + ℓ ≤ U.length := by omega
  have hlen₁ : (subseq T s ℓ).length = (subseq U (t + s) ℓ).length := by
    rw [subseq_length hs, subseq_length hts]
  have hlen₂ : T.length = (subseq U t T.length).length := (subseq_length ht).symm
  rw [l2SubseqDist_eq_window_of_length_eq hlen₁, l2SubseqDist_eq_window_of_length_eq hlen₂]
  unfold l2WindowDist
  apply Real.sqrt_le_sqrt
  let f : Fin (subseq T s ℓ).length ↪ Fin T.length :=
    ⟨fun i ↦ ⟨s + i.1, by have hi : i.1 < ℓ := lt_of_lt_of_eq i.2 (subseq_length hs); omega⟩,
      fun i j h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; omega)⟩
  calc ∑ i : Fin (subseq T s ℓ).length,
          dist ((subseq T s ℓ)[i.1]'i.2) ((subseq U (t + s) ℓ)[0 + i.1]'(by omega)) ^ 2
      = ∑ i : Fin (subseq T s ℓ).length,
          dist (T[(f i).1]'(f i).2) ((subseq U t T.length)[0 + (f i).1]'(by omega)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_lt : i.1 < ℓ := lt_of_lt_of_eq i.2 (subseq_length hs)
        have hi₁ : i.1 < (subseq T s ℓ).length := i.2
        have hi₂ : 0 + i.1 < (subseq U (t + s) ℓ).length := by
          rw [subseq_length hts]; omega
        have hi₃ : 0 + (f i).1 < (subseq U t T.length).length := by
          rw [subseq_length ht]; exact Nat.zero_add _ ▸ (f i).2
        rw [subseq_getElem hs hi₁, subseq_getElem hts hi₂, subseq_getElem ht hi₃]
        have hidx₁ : s + i.1 = (f i).1 := rfl
        have hidx₂ : t + s + (0 + i.1) = t + (0 + (f i).1) := by
          change t + s + (0 + i.1) = t + (0 + (s + i.1)); omega
        simp only [hidx₁, hidx₂]
    _ = ∑ j ∈ Finset.univ.map f,
          dist (T[j.1]'j.2) ((subseq U t T.length)[0 + j.1]'(by omega)) ^ 2 := by
        rw [Finset.sum_map]
    _ ≤ ∑ j : Fin T.length,
          dist (T[j.1]'j.2) ((subseq U t T.length)[0 + j.1]'(by omega)) ^ 2 := by
        refine Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Inequality (3) in the proof of Proposition 4 (`eq:l2triangle_3`, `main.tex:312`):
`d₂(S, U) ≤ d₂(S, U_j^{|S|})` for every valid offset `j`. -/
theorem l2SubseqDist_le_subseq {α : Type*} [MetricSpace α]
    (S U : List α) (j : ℕ) (hj : j + S.length ≤ U.length) :
    l2SubseqDist S U ≤ l2SubseqDist S (subseq U j S.length) := by
  rw [l2SubseqDist_subseq_eq_window S U j hj]
  exact l2SubseqDist_le_window S U j hj

/-- Transitive-chain triangle inequality (`S₁`) for `l2SubseqDist` (Proposition 4,
`prop:l2metricsubsetspace`, `main.tex:274-322`), valid over any metric space `α`. -/
theorem l2SubseqDist_triangle {α : Type*} [MetricSpace α]
    {S T U : List α} (hST : S.length ≤ T.length) (hTU : T.length ≤ U.length) :
    l2SubseqDist S U ≤ l2SubseqDist S T + l2SubseqDist T U := by
  obtain ⟨s, hs, hs_sub, _⟩ := exists_optimal_l2Window hST
  obtain ⟨t, ht, ht_sub, _⟩ := exists_optimal_l2Window hTU
  have hts : (t + s) + S.length ≤ U.length := by omega
  have hlenST : S.length = (subseq T s S.length).length := (subseq_length hs).symm
  have hlenTU : (subseq T s S.length).length = (subseq U (t + s) S.length).length := by
    rw [subseq_length hs, subseq_length hts]
  calc l2SubseqDist S U
      ≤ l2SubseqDist S (subseq U (t + s) S.length) :=
        l2SubseqDist_le_subseq S U (t + s) hts
    _ ≤ l2SubseqDist S (subseq T s S.length) +
          l2SubseqDist (subseq T s S.length) (subseq U (t + s) S.length) :=
        l2SubseqDist_triangle_eq_length hlenST hlenTU
    _ ≤ l2SubseqDist S (subseq T s S.length) + l2SubseqDist T (subseq U t T.length) := by
        linarith [l2SubseqDist_subseq_mono hs ht]
    _ = l2SubseqDist S T + l2SubseqDist T U := by
        rw [← hs_sub, ← ht_sub]

/-- Repaired Proposition 4 (`prop:l2metricsubsetspace`, `main.tex:274-278`):
`(List α, lengthPreorder α, l2SubseqDist)` is a `PseudoMetricSubsetSpace` for every metric
space `α` (including `α = ℝ` and finite-dimensional Euclidean spaces). -/
noncomputable def l2PseudoMetricSubsetSpace (α : Type*) [MetricSpace α] :
    PseudoMetricSubsetSpace (List α) where
  preorder := lengthPreorder α
  dist := l2SubseqDist
  dist_nonneg := l2SubseqDist_nonneg
  dist_self := l2SubseqDist_self
  dist_triangle h₁ h₂ :=
    l2SubseqDist_triangle ((lengthPreorder_le _ _).mp h₁) ((lengthPreorder_le _ _).mp h₂)

/-- Preorder projection of `l2PseudoMetricSubsetSpace`. -/
@[simp]
theorem l2PseudoMetricSubsetSpace_preorder (α : Type*) [MetricSpace α] :
    (l2PseudoMetricSubsetSpace α).preorder = lengthPreorder α := by
  rfl

/-- Preorder relation of `l2PseudoMetricSubsetSpace`. -/
theorem l2PseudoMetricSubsetSpace_le (α : Type*) [MetricSpace α] (S T : List α) :
    (l2PseudoMetricSubsetSpace α).le S T ↔ S.length ≤ T.length :=
  lengthPreorder_le S T

/-- Distance projection of `l2PseudoMetricSubsetSpace`. -/
@[simp]
theorem l2PseudoMetricSubsetSpace_dist (α : Type*) [MetricSpace α] (S T : List α) :
    (l2PseudoMetricSubsetSpace α).dist S T = l2SubseqDist S T := by
  rfl

/-- Exact zero-distance characterization for `l2SubseqDist`: when `|S| ≤ |T|`, `d₂(S, T) = 0` iff
`S` occurs as a contiguous subsequence of `T`. -/
theorem l2SubseqDist_eq_zero_iff {α : Type*} [MetricSpace α]
    {S T : List α} (h : S.length ≤ T.length) :
    l2SubseqDist S T = 0 ↔ ∃ j, j + S.length ≤ T.length ∧ subseq T j S.length = S := by
  constructor
  · intro h0
    obtain ⟨s, hs, _, hs_win⟩ := exists_optimal_l2Window h
    refine ⟨s, hs, (l2WindowDist_eq_zero_iff S T s hs).mp ?_⟩
    linarith
  · rintro ⟨j, hj, hsub⟩
    refine le_antisymm ?_ (l2SubseqDist_nonneg S T)
    calc l2SubseqDist S T
        ≤ l2WindowDist S T j hj := l2SubseqDist_le_window S T j hj
      _ = 0 := (l2WindowDist_eq_zero_iff S T j hj).mpr hsub

/-- Same-size separation for `l2SubseqDist`: when `|S| = |T|`, `d₂(S, T) = 0 ↔ S = T`. -/
theorem l2SubseqDist_eq_zero_iff_eq_of_length_eq {α : Type*} [MetricSpace α]
    {S T : List α} (h : S.length = T.length) :
    l2SubseqDist S T = 0 ↔ S = T := by
  rw [l2SubseqDist_eq_window_of_length_eq h, l2WindowDist_eq_zero_iff, h, subseq_zero_length,
    eq_comm]

/-- Concrete counterexample to literal axiom `S₂` (`d₂(S, T) = 0 ↔ S = T`) for Proposition 4
(`prop:l2metricsubsetspace`, `main.tex:274-277`): `S = [0]` and `T = [0, 1]` are nonempty real
sequences with `|S| ≤ |T|`, `d₂(S, T) = 0`, and `S ≠ T`. -/
theorem l2SubseqDist_counterexample :
    let S : List ℝ := [0]
    let T : List ℝ := [0, 1]
    S ≠ [] ∧ T ≠ [] ∧ S.length ≤ T.length ∧ l2SubseqDist S T = 0 ∧ S ≠ T := by
  refine ⟨by simp, by simp, by simp, ?_, by simp⟩
  rw [l2SubseqDist_eq_zero_iff (by simp)]
  exact ⟨0, by simp, by simp [subseq]⟩

/-- Disproof of the literal `MetricSubsetSpace` claim in Proposition 4
(`prop:l2metricsubsetspace`, `main.tex:274-277`): no literal `MetricSubsetSpace` on nonempty real
sequences with the length preorder can agree with `l2SubseqDist` on `|S| ≤ |T|`, regardless of how
`d₂` is extended to pairs with `|S| > |T|`. -/
theorem not_metricSubsetSpace_l2SubseqDist :
    ¬ ∃ M : MetricSubsetSpace {S : List ℝ // S ≠ []},
      (∀ S T, M.le S T ↔ S.1.length ≤ T.1.length) ∧
      (∀ S T, S.1.length ≤ T.1.length → M.dist S T = l2SubseqDist S.1 T.1) := by
  rintro ⟨M, _, hdist⟩
  let S : {S : List ℝ // S ≠ []} := ⟨[0], by simp⟩
  let T : {S : List ℝ // S ≠ []} := ⟨[0, 1], by simp⟩
  have hle : S.1.length ≤ T.1.length := by simp [S, T]
  have hzero : l2SubseqDist S.1 T.1 = 0 := l2SubseqDist_counterexample.2.2.2.1
  have hM0 : M.dist S T = 0 := by rw [hdist S T hle, hzero]
  have hST : S = T := M.eq_of_dist_eq_zero hM0
  have hval : S.1 = T.1 := congrArg Subtype.val hST
  exact l2SubseqDist_counterexample.2.2.2.2 hval

end Papers.arxiv_1901_11453
