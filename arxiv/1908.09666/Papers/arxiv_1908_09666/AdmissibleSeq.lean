module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "From Kontsevich Graphs to
   Feynman graphs, a Viewpoint from the Star Products of Scalar Fields", arXiv:1908.09666 (v4),
   https://arxiv.org/abs/1908.09666. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Young.SemistandardTableau
public import Papers.arxiv_1908_09666.Adjacency
public import TauCeti.Combinatorics.Young.Kostka

import Mathlib.Tactic.Linarith

/-!
# Admissible Integer Sequences and Two-Row Semistandard Young Tableaux

This module formalizes the combinatorial characterization of admissible degree sequences in
Section 4 of `arXiv:1908.09666v4` under standard Lean axioms:
- Admissible nonnegative integer sequences `IsAdmissibleSeq n`, defined by the existence of a
  symmetric zero-diagonal adjacency matrix `M : AdjacencyMatrix d` whose row sums equal `n`.
- Necessary and sufficient parity and dominance conditions
  `Even (∑ i, n i) ∧ ∀ i, 2 * n i ≤ ∑ j, n j` (`isAdmissibleSeq_iff_even_sum_and_two_mul_le` and
  its positive-entry specialization `isAdmissibleSeq_iff_of_pos`), proved by strong induction on
  `∑ i, n i` decrementing two distinct maximal indices.
- The combinatorial construction of a two-row rectangular semistandard Young tableau
  `twoRowSSYT n hm hle` on `twoRowRect m` whose content equals `n` (`twoRowSSYT_content`) and
  whose columns assemble into an adjacency matrix with row sums `n`
  (`twoRowSSYT_admissibleMatrix`, `isAdmissibleSeq_of_twoRowSSYT`).
- A concrete counterexample `counterexample_thm4_2_induction_step` (`n = ![3, 3, 2]`) to the
  dimension-reduction step in the source proof.

## Main declarations
- `Papers.arxiv_1908_09666.IsAdmissibleSeq`, `isAdmissibleSeq_def`, `isAdmissibleSeq_iff`,
  `IsAdmissibleSeq.even_sum`, `IsAdmissibleSeq.two_mul_le_sum`
- `Papers.arxiv_1908_09666.isAdmissibleSeq_iff_even_sum_and_two_mul_le`,
  `isAdmissibleSeq_iff_of_pos`, `IsAdmissibleSeq.exists_pos_of_pos`
- `Papers.arxiv_1908_09666.twoRowRect`, `prefixSum`, `twoRowFilling`, `twoRowSSYT`,
  `twoRowSSYT_content`, `twoRowAdmissibleMatrix`, `twoRowSSYT_admissibleMatrix`,
  `isAdmissibleSeq_of_twoRowSSYT`
- `Papers.arxiv_1908_09666.counterexample_thm4_2_induction_step`

## Source correspondence
- Section 4 (`main.tex`, lines 1610–1623): Definition 4.3 and Eq. (4.10) (`IsAdmissibleSeq`).
- Section 4 (`main.tex`, lines 1633–1701): Theorem 4.2
  (`isAdmissibleSeq_iff_even_sum_and_two_mul_le`, `isAdmissibleSeq_iff_of_pos`,
  `IsAdmissibleSeq.exists_pos_of_pos`), and proof-step counterexample
  (`counterexample_thm4_2_induction_step`, `main.tex`, lines 1676–1699).
- Section 4 (`main.tex`, lines 1703–1743, Table 2): two-row semistandard Young tableau construction
  (`twoRowRect`, `twoRowSSYT`, `twoRowSSYT_content`, `twoRowSSYT_admissibleMatrix`).
-/

public section

namespace Papers.arxiv_1908_09666

/-! ### Elementary Adjacency-Matrix Row-Sum Helpers -/

private theorem rowSum_sum {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → AdjacencyMatrix d)
    (i : Fin d) :
    (∑ x ∈ s, f x).rowSum i = ∑ x ∈ s, (f x).rowSum i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, AdjacencyMatrix.rowSum_add, ih]

private theorem unit_eq_ofUpper_of_lt {d : ℕ} {i j : Fin d} (hij : i < j) :
    AdjacencyMatrix.unit i j =
      AdjacencyMatrix.ofUpper (fun p ↦ if p = (i, j) then 1 else 0) := by
  let E := AdjacencyMatrix.ofUpper (fun p : Fin d × Fin d ↦ if p = (i, j) then 1 else 0)
  have hE := AdjacencyMatrix.eq_sum_unit E
  rw [Finset.sum_eq_single (i, j)] at hE
  · have hval : E.val i j = 1 := by simp [E, AdjacencyMatrix.ofUpper_val_of_lt _ hij]
    rw [hval, one_smul] at hE
    exact hE.symm
  · intro p hp hne
    have hval : E.val p.1 p.2 = 0 := by
      rw [AdjacencyMatrix.ofUpper_val_of_lt _ (mem_upperPairs.mp hp)]
      exact ite_eq_right_iff.mpr fun h ↦
        (hne (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))).elim
    rw [hval, zero_smul]
  · exact fun hmem ↦ (hmem (mem_upperPairs.mpr hij)).elim

private theorem rowSum_unit_of_lt {d : ℕ} {i j : Fin d} (hij : i < j) (k : Fin d) :
    (AdjacencyMatrix.unit i j).rowSum k = if k = i ∨ k = j then 1 else 0 := by
  rw [unit_eq_ofUpper_of_lt hij, AdjacencyMatrix.rowSum_eq_sum_upper]
  have hproj (π : Fin d × Fin d → Fin d) :
      (∑ p ∈ upperPairs d,
        if π p = k then
          (AdjacencyMatrix.ofUpper (fun q ↦ if q = (i, j) then 1 else 0)).val p.1 p.2
        else 0) = if π (i, j) = k then 1 else 0 := by
    rw [Finset.sum_eq_single (i, j)]
    · simp [AdjacencyMatrix.ofUpper_val_of_lt _ hij]
    · intro p hp hne
      have hne' : (p.1, p.2) ≠ (i, j) := fun h ↦
        hne (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
      simp [AdjacencyMatrix.ofUpper_val_of_lt _ (mem_upperPairs.mp hp), hne']
    · exact fun hmem ↦ (hmem (mem_upperPairs.mpr hij)).elim
  rw [hproj Prod.fst, hproj Prod.snd]
  have hne : i ≠ j := ne_of_lt hij
  by_cases hki : k = i
  · subst hki; simp [hne.symm]
  · by_cases hkj : k = j
    · subst hkj; simp [hne]
    · simp [hki, hkj, Ne.symm hki, Ne.symm hkj]

private theorem rowSum_eq_sum_val {d : ℕ} (M : AdjacencyMatrix d) (i : Fin d) :
    M.rowSum i = ∑ j : Fin d, M.val i j := by
  have hup : upperPairs d = Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2) := by
    ext p; simp
  rw [AdjacencyMatrix.rowSum_eq_sum_upper, hup]
  have h1 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2),
        if p.1 = i then M.val p.1 p.2 else 0) =
      ∑ j : Fin d, if i < j then M.val i j else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp
    · exact fun a _ hai ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hai]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  have h2 :
      (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2),
        if p.2 = i then M.val p.1 p.2 else 0) =
      ∑ j : Fin d, if j < i then M.val i j else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [M.isSymm j i]
    · exact fun b _ hbi ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hbi]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt.mpr (le_of_lt hij)]
  · simp [M.diag_zero]
  · simp [hji, not_lt.mpr (le_of_lt hji)]

private theorem two_mul_rowSum_le_sum_rowSum {d : ℕ} (M : AdjacencyMatrix d) (i : Fin d) :
    2 * M.rowSum i ≤ ∑ a : Fin d, M.rowSum a := by
  have hsum : ∑ a : Fin d, M.rowSum a = 2 * ∑ p ∈ upperPairs d, M.val p.1 p.2 := by
    have hdeg2 : ∑ a : Fin d, M.rowSum a =
        (∑ a : Fin d, ∑ p ∈ upperPairs d, if p.1 = a then M.val p.1 p.2 else 0) +
        (∑ a : Fin d, ∑ p ∈ upperPairs d, if p.2 = a then M.val p.1 p.2 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ M.rowSum_eq_sum_upper a
    have hproj (π : Fin d × Fin d → Fin d) :
        (∑ a : Fin d, ∑ p ∈ upperPairs d, if π p = a then M.val p.1 p.2 else 0) =
          ∑ p ∈ upperPairs d, M.val p.1 p.2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ by simp
    rw [hdeg2, hproj Prod.fst, hproj Prod.snd, two_mul]
  have hle : M.rowSum i ≤ ∑ p ∈ upperPairs d, M.val p.1 p.2 := by
    rw [M.rowSum_eq_sum_upper i, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
    by_cases h1 : p.1 = i
    · subst h1; simp [hne.symm]
    · by_cases h2 : p.2 = i <;> simp [h1, h2]
  omega

/-! ### Admissible Integer Sequences -/

/-- A nonnegative integer sequence `n : Fin d → ℕ` is admissible if there exists a symmetric
zero-diagonal adjacency matrix `M : AdjacencyMatrix d` whose row sums equal `n`. -/
def IsAdmissibleSeq {d : ℕ} (n : Fin d → ℕ) : Prop :=
  ∃ M : AdjacencyMatrix d, ∀ i : Fin d, M.rowSum i = n i

/-- Definitional expansion of `IsAdmissibleSeq`. -/
theorem isAdmissibleSeq_def {d : ℕ} (n : Fin d → ℕ) :
    IsAdmissibleSeq n = (∃ M : AdjacencyMatrix d, ∀ i : Fin d, M.rowSum i = n i) := by rfl

/-- Characterization of `IsAdmissibleSeq` by existence of a realizing adjacency matrix. -/
@[simp]
theorem isAdmissibleSeq_iff {d : ℕ} {n : Fin d → ℕ} :
    IsAdmissibleSeq n ↔ ∃ M : AdjacencyMatrix d, ∀ i : Fin d, M.rowSum i = n i := by rfl

/-- Every admissible integer sequence has even total sum. -/
theorem IsAdmissibleSeq.even_sum {d : ℕ} {n : Fin d → ℕ} (h : IsAdmissibleSeq n) :
    Even (∑ i : Fin d, n i) := by
  rcases h with ⟨M, hM⟩
  have hsum : ∑ i : Fin d, n i = M.deg := by
    rw [M.deg_eq_sum_rowSum]
    exact (Finset.sum_congr rfl fun i _ ↦ hM i).symm
  rw [hsum, M.deg_eq_two_mul_upperSum]
  exact ⟨M.upperSum, by omega⟩

/-- Every entry of an admissible integer sequence is at most half the total sum. -/
theorem IsAdmissibleSeq.two_mul_le_sum {d : ℕ} {n : Fin d → ℕ} (h : IsAdmissibleSeq n)
    (i : Fin d) :
    2 * n i ≤ ∑ j : Fin d, n j := by
  rcases h with ⟨M, hM⟩
  rw [← hM i, (Finset.sum_congr rfl fun j _ ↦ hM j).symm]
  exact two_mul_rowSum_le_sum_rowSum M i

/-! ### Parity and Dominance Characterization of Admissible Sequences -/

private theorem isAdmissibleSeq_of_even_sum_and_two_mul_le_aux (S : ℕ) :
    ∀ (d : ℕ) (n : Fin d → ℕ),
      ∑ i : Fin d, n i = S → Even S → (∀ i : Fin d, 2 * n i ≤ S) → IsAdmissibleSeq n := by
  refine Nat.strong_induction_on S fun S ih d n hS heven hle ↦ ?_
  by_cases hS0 : S = 0
  · subst hS0
    exact ⟨0, fun i ↦ by simp [Finset.sum_eq_zero_iff.mp hS i (Finset.mem_univ i)]⟩
  · have huniv : (Finset.univ : Finset (Fin d)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hS
      exact hS0 hS.symm
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ n huniv
    have hni₀_pos : 0 < n i₀ := by
      by_contra h0
      have : ∑ k : Fin d, n k = 0 := Finset.sum_eq_zero fun k _ ↦ by
        have := hi₀_max k (Finset.mem_univ k); omega
      omega
    let s₁ : Finset (Fin d) := Finset.univ.erase i₀
    have hs₁_sum : n i₀ + ∑ k ∈ s₁, n k = S := by
      rw [← hS]; exact Finset.add_sum_erase Finset.univ n (Finset.mem_univ i₀)
    have hs₁_pos : 0 < ∑ k ∈ s₁, n k := by have := hle i₀; omega
    have hs₁_ne : s₁.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hs₁_pos
      omega
    obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image s₁ n hs₁_ne
    have hji : j₀ ≠ i₀ := (Finset.mem_erase.mp hj₀_mem).1
    have hnj₀_pos : 0 < n j₀ := by
      by_contra h0
      have : ∑ k ∈ s₁, n k = 0 := Finset.sum_eq_zero fun k hk ↦ by
        have := hj₀_max k hk; omega
      omega
    let s₂ : Finset (Fin d) := s₁.erase j₀
    have hs₂_sum : n j₀ + ∑ k ∈ s₂, n k = ∑ k ∈ s₁, n k :=
      Finset.add_sum_erase s₁ n hj₀_mem
    let n' : Fin d → ℕ := fun k ↦ if k = i₀ ∨ k = j₀ then n k - 1 else n k
    have hn'_sum : ∑ k : Fin d, n' k = S - 2 := by
      have h1 : ∑ k : Fin d, n' k = n' i₀ + ∑ k ∈ s₁, n' k :=
        (Finset.add_sum_erase Finset.univ n' (Finset.mem_univ i₀)).symm
      have h2 : ∑ k ∈ s₁, n' k = n' j₀ + ∑ k ∈ s₂, n' k :=
        (Finset.add_sum_erase s₁ n' hj₀_mem).symm
      have h3 : ∑ k ∈ s₂, n' k = ∑ k ∈ s₂, n k := Finset.sum_congr rfl fun k hk ↦ by
        have hkj : k ≠ j₀ := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [n', hki, hkj]
      have hi' : n' i₀ = n i₀ - 1 := by simp [n']
      have hj' : n' j₀ = n j₀ - 1 := by simp [n']
      rw [h1, h2, h3, hi', hj']; omega
    have heven' : Even (S - 2) := by rcases heven with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    have hle' : ∀ k : Fin d, 2 * n' k ≤ S - 2 := by
      intro k
      by_cases hki : k = i₀
      · subst hki; have := hle k; simp only [n', true_or, ↓reduceIte]; omega
      · by_cases hkj : k = j₀
        · subst hkj; have := hle k; simp only [n', or_true, ↓reduceIte]; omega
        · have hnk : n' k = n k := by simp [n', hki, hkj]
          rw [hnk]
          have hk_s₁ : k ∈ s₁ := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
          have hk_s₂ : k ∈ s₂ := Finset.mem_erase.mpr ⟨hkj, hk_s₁⟩
          have hs₃ : n k ≤ ∑ l ∈ s₂, n l := by have := Finset.add_sum_erase s₂ n hk_s₂; omega
          have hki_le := hi₀_max k (Finset.mem_univ k)
          have hkj_le := hj₀_max k hk_s₁
          rcases heven with ⟨r, hr⟩; omega
    obtain ⟨M', hM'⟩ := ih (S - 2) (by omega) d n' hn'_sum heven' hle'
    have hab : min i₀ j₀ < max i₀ j₀ := by
      rcases lt_trichotomy i₀ j₀ with hlt | heq | hgt
      · simpa [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] using hlt
      · exact (hji heq.symm).elim
      · simpa [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] using hgt
    refine ⟨M' + AdjacencyMatrix.unit (min i₀ j₀) (max i₀ j₀), fun k ↦ ?_⟩
    rw [AdjacencyMatrix.rowSum_add, hM' k, rowSum_unit_of_lt hab k]
    have hmin_max : (k = min i₀ j₀ ∨ k = max i₀ j₀) ↔ (k = i₀ ∨ k = j₀) := by
      rcases le_total i₀ j₀ with h | h
      · simp [min_eq_left h, max_eq_right h]
      · simp [min_eq_right h, max_eq_left h, or_comm]
    by_cases hk : k = i₀ ∨ k = j₀
    · have hk' : k = min i₀ j₀ ∨ k = max i₀ j₀ := hmin_max.mpr hk
      have hpos_k : 0 < n k := by rcases hk with rfl | rfl <;> assumption
      simp only [n', hk, hk', ↓reduceIte]; omega
    · have hk' : ¬ (k = min i₀ j₀ ∨ k = max i₀ j₀) := fun h ↦ hk (hmin_max.mp h)
      simp [n', hk, hk']

/-- A nonnegative integer sequence `n : Fin d → ℕ` is admissible if and only if its sum is even
and every entry satisfies `2 * n i ≤ ∑ j, n j`. -/
theorem isAdmissibleSeq_iff_even_sum_and_two_mul_le {d : ℕ} (n : Fin d → ℕ) :
    IsAdmissibleSeq n ↔ Even (∑ i : Fin d, n i) ∧ ∀ i : Fin d, 2 * n i ≤ ∑ j : Fin d, n j :=
  ⟨fun h ↦ ⟨h.even_sum, h.two_mul_le_sum⟩,
    fun ⟨heven, hle⟩ ↦
      isAdmissibleSeq_of_even_sum_and_two_mul_le_aux (∑ i : Fin d, n i) d n rfl heven hle⟩

/-- Positive-entry specialization of the admissibility criterion: a strictly positive integer
sequence `n : Fin d → ℕ` is admissible if and only if its sum is even and
`∀ i, 2 * n i ≤ ∑ j, n j`. -/
theorem isAdmissibleSeq_iff_of_pos {d : ℕ} (n : Fin d → ℕ) (hpos : ∀ i : Fin d, 0 < n i) :
    IsAdmissibleSeq n ↔ Even (∑ i : Fin d, n i) ∧ ∀ i : Fin d, 2 * n i ≤ ∑ j : Fin d, n j := by
  cases d with
  | zero => exact isAdmissibleSeq_iff_even_sum_and_two_mul_le n
  | succ d =>
    cases d with
    | zero =>
      have h0 : 0 < n 0 := hpos 0
      refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun ⟨_, hle⟩ ↦ ?_⟩
      · have hM0 := hM 0
        have hrow : M.rowSum 0 = 0 := by rw [rowSum_eq_sum_val, Fin.sum_univ_one, M.diag_zero]
        omega
      · have hle0 := hle 0; rw [Fin.sum_univ_one] at hle0; omega
    | succ d => exact isAdmissibleSeq_iff_even_sum_and_two_mul_le n

/-- When a strictly positive sequence `n : Fin d → ℕ` is admissible, any realizing adjacency
matrix has at least one strictly positive entry in every row and in every column. -/
theorem IsAdmissibleSeq.exists_pos_of_pos {d : ℕ} {n : Fin d → ℕ}
    (hadm : IsAdmissibleSeq n) (hpos : ∀ i : Fin d, 0 < n i) :
    ∃ M : AdjacencyMatrix d, (∀ i : Fin d, M.rowSum i = n i) ∧
      (∀ i : Fin d, ∃ j : Fin d, 0 < M.val i j) ∧
      (∀ j : Fin d, ∃ i : Fin d, 0 < M.val i j) := by
  rcases hadm with ⟨M, hM⟩
  refine ⟨M, hM, fun i ↦ ?_, fun j ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hzero : M.rowSum i = 0 := by
      rw [rowSum_eq_sum_val]
      exact Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hno j)
    have := hM i; have := hpos i; omega
  · by_contra hno; push Not at hno
    have hzero : M.rowSum j = 0 := by
      rw [rowSum_eq_sum_val]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [M.isSymm j i]; exact Nat.eq_zero_of_le_zero (hno i)
    have := hM j; have := hpos j; omega

/-! ### Two-Row Semistandard Young Tableau Combinatorial Construction -/

/-- The two-row rectangular Young diagram of width `m`, consisting of cells `(r, c)` with
`r < 2` and `c < m`. -/
def twoRowRect (m : ℕ) : YoungDiagram where
  cells := Finset.range 2 ×ˢ Finset.range m
  isLowerSet := by
    intro a b hle ha
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Prod.le_def] at ha hle ⊢
    exact ⟨lt_of_le_of_lt hle.1 ha.1, lt_of_le_of_lt hle.2 ha.2⟩

/-- Explicit cell set of `twoRowRect m`. -/
theorem twoRowRect_cells (m : ℕ) :
    (twoRowRect m).cells = Finset.range 2 ×ˢ Finset.range m := by rfl

/-- Membership in `twoRowRect m` holds precisely when `r < 2` and `c < m`. -/
@[simp]
theorem mem_twoRowRect {m r c : ℕ} :
    (r, c) ∈ twoRowRect m ↔ r < 2 ∧ c < m := by
  rw [← YoungDiagram.mem_cells, twoRowRect_cells, Finset.mem_product, Finset.mem_range,
    Finset.mem_range]

/-- Prefix sum `∑_{i < k} n_i` of the first `k` entries of `n : Fin d → ℕ`. -/
def prefixSum {d : ℕ} (n : Fin d → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin d, if i.1 < k then n i else 0

/-- Definitional formula for `prefixSum`. -/
theorem prefixSum_def {d : ℕ} (n : Fin d → ℕ) (k : ℕ) :
    prefixSum n k = ∑ i : Fin d, if i.1 < k then n i else 0 := by rfl

/-- Empty prefix sum at `0`. -/
@[simp]
theorem prefixSum_zero {d : ℕ} (n : Fin d → ℕ) : prefixSum n 0 = 0 := by
  simp [prefixSum]

/-- Full prefix sum at `d` equals `∑ i, n i`. -/
@[simp]
theorem prefixSum_all {d : ℕ} (n : Fin d → ℕ) :
    prefixSum n d = ∑ i : Fin d, n i := by
  rw [prefixSum_def]
  exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ (h i.2).elim

/-- Step identity `prefixSum n (v.1 + 1) = prefixSum n v.1 + n v` for `v : Fin d`. -/
theorem prefixSum_succ {d : ℕ} (n : Fin d → ℕ) (v : Fin d) :
    prefixSum n (v.1 + 1) = prefixSum n v.1 + n v := by
  have hsplit : ∀ i : Fin d,
      (if i.1 < v.1 + 1 then n i else 0) =
        (if i.1 < v.1 then n i else 0) + (if i = v then n i else 0) := by
    intro i
    by_cases hlt : i.1 < v.1
    · have hne : i ≠ v := fun h ↦ by subst h; exact lt_irrefl _ hlt
      have hlt' : i.1 < v.1 + 1 := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : i = v
      · subst heq; simp
      · have hne_val : i.1 ≠ v.1 := fun h ↦ heq (Fin.ext h)
        have hlt' : ¬ i.1 < v.1 + 1 := by omega
        simp [hlt, hlt', heq]
  rw [prefixSum_def, prefixSum_def]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

private theorem prefixSum_mono {d : ℕ} (n : Fin d → ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    prefixSum n k₁ ≤ prefixSum n k₂ := by
  rw [prefixSum_def, prefixSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h1 : i.1 < k₁
  · simp [h1, lt_of_lt_of_le h1 hk]
  · simp [h1]

private theorem exists_block_of_lt_prefixSum {d : ℕ} (n : Fin d → ℕ) :
    ∀ {k : ℕ}, k ≤ d → ∀ {p : ℕ}, p < prefixSum n k →
      ∃ v : Fin d, v.1 < k ∧ prefixSum n v.1 ≤ p ∧ p < prefixSum n (v.1 + 1) := by
  intro k
  induction k with
  | zero => intro _ p hp; rw [prefixSum_zero] at hp; omega
  | succ k ih =>
    intro hk p hp
    by_cases hpk : p < prefixSum n k
    · obtain ⟨v, hvk, hlo, hhi⟩ := ih (Nat.le_of_succ_le hk) hpk
      exact ⟨v, Nat.lt_succ_of_lt hvk, hlo, hhi⟩
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, Nat.le_of_not_lt hpk, hp⟩

private theorem block_le_of_lt {d : ℕ} {n : Fin d → ℕ} {p₁ p₂ : ℕ} {v₁ v₂ : Fin d}
    (hp : p₁ ≤ p₂)
    (hv₁ : prefixSum n v₁.1 ≤ p₁ ∧ p₁ < prefixSum n (v₁.1 + 1))
    (hv₂ : prefixSum n v₂.1 ≤ p₂ ∧ p₂ < prefixSum n (v₂.1 + 1)) :
    v₁.1 ≤ v₂.1 := by
  by_contra hlt
  have hmono := prefixSum_mono n (show v₂.1 + 1 ≤ v₁.1 by omega)
  omega

private theorem block_unique {d : ℕ} {n : Fin d → ℕ} {p : ℕ} {v₁ v₂ : Fin d}
    (hv₁ : prefixSum n v₁.1 ≤ p ∧ p < prefixSum n (v₁.1 + 1))
    (hv₂ : prefixSum n v₂.1 ≤ p ∧ p < prefixSum n (v₂.1 + 1)) :
    v₁ = v₂ :=
  Fin.ext (le_antisymm (block_le_of_lt le_rfl hv₁ hv₂) (block_le_of_lt le_rfl hv₂ hv₁))

private noncomputable def blockOfPos {d : ℕ} (n : Fin d → ℕ) (p : ℕ)
    (hp : p < ∑ i : Fin d, n i) : Fin d :=
  Classical.choose (exists_block_of_lt_prefixSum n le_rfl (by rwa [prefixSum_all]))

private theorem blockOfPos_spec {d : ℕ} (n : Fin d → ℕ) (p : ℕ)
    (hp : p < ∑ i : Fin d, n i) :
    prefixSum n (blockOfPos n p hp).1 ≤ p ∧ p < prefixSum n ((blockOfPos n p hp).1 + 1) :=
  (Classical.choose_spec (exists_block_of_lt_prefixSum n le_rfl (by rwa [prefixSum_all]))).2

private theorem linPos_lt {d m : ℕ} {n : Fin d → ℕ} (hm : ∑ i : Fin d, n i = 2 * m)
    {r c : ℕ} (hr : r < 2) (hc : c < m) :
    r * m + c < ∑ i : Fin d, n i := by
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hr' with rfl | rfl <;> omega

/-- Row-major prefix-sum filling of `twoRowRect m` associated to `n : Fin d → ℕ` with
`∑ i, n i = 2 * m`: cell `(r, c)` inside `twoRowRect m` receives the index `v.1 < d` of the
unique block containing linear position `r * m + c`, and cells outside `twoRowRect m` receive `0`.
-/
noncomputable def twoRowFilling {d m : ℕ} (n : Fin d → ℕ) (hm : ∑ i : Fin d, n i = 2 * m)
    (r c : ℕ) : ℕ :=
  if h : r < 2 ∧ c < m then (blockOfPos n (r * m + c) (linPos_lt hm h.1 h.2)).1 else 0

private theorem twoRowFilling_of_lt {d m : ℕ} (n : Fin d → ℕ) (hm : ∑ i : Fin d, n i = 2 * m)
    {r c : ℕ} (hr : r < 2) (hc : c < m) :
    twoRowFilling n hm r c = (blockOfPos n (r * m + c) (linPos_lt hm hr hc)).1 := by
  dsimp only [twoRowFilling]
  split_ifs with h
  · rfl
  · exact (h ⟨hr, hc⟩).elim

private theorem twoRowFilling_of_not_mem {d m : ℕ} (n : Fin d → ℕ)
    (hm : ∑ i : Fin d, n i = 2 * m) {r c : ℕ} (hnot : ¬ (r < 2 ∧ c < m)) :
    twoRowFilling n hm r c = 0 := by
  dsimp only [twoRowFilling]; split_ifs; rfl

/-- Prefix-sum interval characterization of `twoRowFilling` at cells `(r, c)` inside
`twoRowRect m`. -/
theorem twoRowFilling_eq_iff {d m : ℕ} (n : Fin d → ℕ) (hm : ∑ i : Fin d, n i = 2 * m)
    {r c : ℕ} (hr : r < 2) (hc : c < m) (v : Fin d) :
    twoRowFilling n hm r c = v.1 ↔
      prefixSum n v.1 ≤ r * m + c ∧ r * m + c < prefixSum n (v.1 + 1) := by
  rw [twoRowFilling_of_lt n hm hr hc]
  have hspec := blockOfPos_spec n (r * m + c) (linPos_lt hm hr hc)
  refine ⟨fun heq ↦ ?_, fun hv ↦ congrArg Fin.val (block_unique hspec hv)⟩
  have hv : blockOfPos n (r * m + c) (linPos_lt hm hr hc) = v := Fin.ext heq
  rwa [← hv]

/-- Two-row rectangular semistandard Young tableau of shape `twoRowRect m` constructed by filling
row `0` and then row `1` sequentially with `n v` copies of each entry `v.1` (`v : Fin d`). -/
noncomputable def twoRowSSYT {d m : ℕ} (n : Fin d → ℕ) (hm : ∑ i : Fin d, n i = 2 * m)
    (hle : ∀ i : Fin d, 2 * n i ≤ 2 * m) :
    SemistandardYoungTableau (twoRowRect m) where
  entry := twoRowFilling n hm
  row_weak' := by
    intro r c₁ c₂ hc hmem
    obtain ⟨hr, hc₂⟩ := mem_twoRowRect.mp hmem
    have hc₁ : c₁ < m := lt_trans hc hc₂
    rw [twoRowFilling_of_lt n hm hr hc₁, twoRowFilling_of_lt n hm hr hc₂]
    exact block_le_of_lt (by omega)
      (blockOfPos_spec n (r * m + c₁) (linPos_lt hm hr hc₁))
      (blockOfPos_spec n (r * m + c₂) (linPos_lt hm hr hc₂))
  col_strict' := by
    intro r₁ r₂ c hr hmem
    obtain ⟨hr₂, hc⟩ := mem_twoRowRect.mp hmem
    have hr₁₀ : r₁ = 0 := by omega
    have hr₂₁ : r₂ = 1 := by omega
    subst hr₁₀ hr₂₁
    have h0lt : 0 < 2 := by omega
    have h1lt : 1 < 2 := by omega
    rw [twoRowFilling_of_lt n hm h0lt hc, twoRowFilling_of_lt n hm h1lt hc]
    have hspec0 := blockOfPos_spec n (0 * m + c) (linPos_lt hm h0lt hc)
    have hspec1 := blockOfPos_spec n (1 * m + c) (linPos_lt hm h1lt hc)
    refine lt_of_le_of_ne (block_le_of_lt (by omega) hspec0 hspec1) fun heq ↦ ?_
    let v := blockOfPos n (0 * m + c) (linPos_lt hm h0lt hc)
    have hv : blockOfPos n (1 * m + c) (linPos_lt hm h1lt hc) = v := Fin.ext heq.symm
    have hlo : prefixSum n v.1 ≤ c := by simpa [v] using hspec0.1
    have hhi : m + c < prefixSum n v.1 + n v := by
      have hhi' := hspec1.2
      rw [hv, prefixSum_succ] at hhi'
      simpa using hhi'
    have hnv := hle v
    omega
  zeros' := by
    intro r c hnot
    rw [mem_twoRowRect] at hnot
    exact twoRowFilling_of_not_mem n hm hnot

/-- Evaluation of `twoRowSSYT` agrees with `twoRowFilling`. -/
@[simp]
theorem twoRowSSYT_apply {d m : ℕ} (n : Fin d → ℕ) (hm : ∑ i : Fin d, n i = 2 * m)
    (hle : ∀ i : Fin d, 2 * n i ≤ 2 * m) (r c : ℕ) :
    twoRowSSYT n hm hle r c = twoRowFilling n hm r c := by rfl

/-- Every cell inside `twoRowRect m` carries an entry strictly less than `d` in `twoRowSSYT`. -/
theorem twoRowSSYT_lt {d m : ℕ} (n : Fin d → ℕ) (hm : ∑ i : Fin d, n i = 2 * m)
    (hle : ∀ i : Fin d, 2 * n i ≤ 2 * m) {r c : ℕ} (hr : r < 2) (hc : c < m) :
    twoRowSSYT n hm hle r c < d := by
  rw [twoRowSSYT_apply, twoRowFilling_of_lt n hm hr hc]
  exact (blockOfPos n (r * m + c) (linPos_lt hm hr hc)).2

/-- The content of `twoRowSSYT n hm hle` at each `v.1` (`v : Fin d`) equals `n v`. -/
theorem twoRowSSYT_content {d m : ℕ} (n : Fin d → ℕ) (hm : ∑ i : Fin d, n i = 2 * m)
    (hle : ∀ i : Fin d, 2 * n i ≤ 2 * m) (v : Fin d) :
    (twoRowSSYT n hm hle).content v.1 = n v := by
  rw [SemistandardYoungTableau.content_apply]
  have hbij :
      ((twoRowRect m).cells.filter fun c ↦ twoRowSSYT n hm hle c.1 c.2 = v.1).card =
        (Finset.Ico (prefixSum n v.1) (prefixSum n (v.1 + 1))).card := by
    refine Finset.card_nbij (fun c : ℕ × ℕ ↦ c.1 * m + c.2) ?_ ?_ ?_
    · rintro ⟨r, c⟩ hc
      simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells, mem_twoRowRect,
        twoRowSSYT_apply] at hc
      exact Finset.mem_Ico.mpr ((twoRowFilling_eq_iff n hm hc.1.1 hc.1.2 v).mp hc.2)
    · rintro ⟨r₁, c₁⟩ ha ⟨r₂, c₂⟩ hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells,
        mem_twoRowRect] at ha hb
      obtain ⟨⟨hr₁, hc₁⟩, _⟩ := ha
      obtain ⟨⟨hr₂, hc₂⟩, _⟩ := hb
      dsimp only at hab
      have hr₁' : r₁ = 0 ∨ r₁ = 1 := by omega
      have hr₂' : r₂ = 0 ∨ r₂ = 1 := by omega
      rcases hr₁' with rfl | rfl <;> rcases hr₂' with rfl | rfl <;>
        (ext <;> dsimp only <;> omega)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_Ico] at hp
      have hp_lt_sum : p < ∑ i : Fin d, n i := by
        have htop : prefixSum n (v.1 + 1) ≤ prefixSum n d := prefixSum_mono n v.2
        rw [prefixSum_all] at htop; omega
      have hp_lt_2m : p < 2 * m := by omega
      by_cases hpm : p < m
      · refine ⟨(0, p), ?_, by simp⟩
        simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells, mem_twoRowRect,
          twoRowSSYT_apply]
        have hr0 : 0 < 2 := by omega
        exact ⟨⟨hr0, hpm⟩, (twoRowFilling_eq_iff n hm hr0 hpm v).mpr (by simpa using hp)⟩
      · refine ⟨(1, p - m), ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells, mem_twoRowRect,
          twoRowSSYT_apply]
        have hr1 : 1 < 2 := by omega
        have hpm' : p - m < m := by omega
        have heq_p : 1 * m + (p - m) = p := by omega
        exact ⟨⟨hr1, hpm'⟩, (twoRowFilling_eq_iff n hm hr1 hpm' v).mpr (by rwa [heq_p])⟩
  rw [hbij, Nat.card_Ico, prefixSum_succ]
  omega

/-- The adjacency matrix read off from the columns of `twoRowSSYT n hm hle`, summing the elementary
symmetric matrices linking the top and bottom entries `(T 0 c, T 1 c)` across all `c : Fin m`. -/
noncomputable def twoRowAdmissibleMatrix {d m : ℕ} (n : Fin d → ℕ)
    (hm : ∑ i : Fin d, n i = 2 * m) (hle : ∀ i : Fin d, 2 * n i ≤ 2 * m) :
    AdjacencyMatrix d :=
  ∑ c : Fin m,
    AdjacencyMatrix.unit
      ⟨twoRowSSYT n hm hle 0 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩
      ⟨twoRowSSYT n hm hle 1 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩

/-- Summing elementary adjacency matrices over the columns of `twoRowSSYT n hm hle` yields an
adjacency matrix whose `v`-th row sum equals `n v`. -/
theorem twoRowSSYT_admissibleMatrix {d m : ℕ} (n : Fin d → ℕ)
    (hm : ∑ i : Fin d, n i = 2 * m) (hle : ∀ i : Fin d, 2 * n i ≤ 2 * m) (v : Fin d) :
    (∑ c : Fin m,
      AdjacencyMatrix.unit
        ⟨twoRowSSYT n hm hle 0 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩
        ⟨twoRowSSYT n hm hle 1 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩).rowSum v = n v := by
  let T := twoRowSSYT n hm hle
  rw [rowSum_sum]
  have hcol : ∀ c : Fin m,
      (AdjacencyMatrix.unit
        ⟨T 0 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩
        ⟨T 1 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩).rowSum v =
        (if T 0 c.1 = v.1 then 1 else 0) + (if T 1 c.1 = v.1 then 1 else 0) := by
    intro c
    have hmem1 : (1, c.1) ∈ twoRowRect m := mem_twoRowRect.mpr ⟨by omega, c.2⟩
    have hstrict : T 0 c.1 < T 1 c.1 := T.col_strict zero_lt_one hmem1
    have hfin_lt :
        (⟨T 0 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩ : Fin d) <
          ⟨T 1 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩ := hstrict
    rw [rowSum_unit_of_lt hfin_lt v]
    have h0 : (v = ⟨T 0 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩) ↔ T 0 c.1 = v.1 :=
      ⟨fun h ↦ (congrArg Fin.val h).symm, fun h ↦ Fin.ext h.symm⟩
    have h1 : (v = ⟨T 1 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩) ↔ T 1 c.1 = v.1 :=
      ⟨fun h ↦ (congrArg Fin.val h).symm, fun h ↦ Fin.ext h.symm⟩
    by_cases hv0 : T 0 c.1 = v.1
    · have hv1 : T 1 c.1 ≠ v.1 := by omega
      have hor : v = ⟨T 0 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩ ∨
          v = ⟨T 1 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩ := Or.inl (h0.mpr hv0)
      rw [ite_eq_left_iff.mpr fun h ↦ (h hor).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hv0).elim,
        ite_eq_right_iff.mpr fun h ↦ (hv1 h).elim]
    · by_cases hv1 : T 1 c.1 = v.1
      · have hor : v = ⟨T 0 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩ ∨
            v = ⟨T 1 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩ := Or.inr (h1.mpr hv1)
        rw [ite_eq_left_iff.mpr fun h ↦ (h hor).elim,
          ite_eq_right_iff.mpr fun h ↦ (hv0 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hv1).elim]
      · have hnor : ¬ (v = ⟨T 0 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩ ∨
            v = ⟨T 1 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩) := by
          rintro (h | h)
          · exact hv0 (h0.mp h)
          · exact hv1 (h1.mp h)
        rw [ite_eq_right_iff.mpr fun h ↦ (hnor h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hv0 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hv1 h).elim]
  have hsum_col :
      (∑ c : Fin m,
        (AdjacencyMatrix.unit
          ⟨T 0 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩
          ⟨T 1 c.1, twoRowSSYT_lt n hm hle (by omega) c.2⟩).rowSum v) =
      ∑ c : Fin m, ((if T 0 c.1 = v.1 then 1 else 0) + (if T 1 c.1 = v.1 then 1 else 0)) :=
    Finset.sum_congr rfl fun c _ ↦ hcol c
  rw [hsum_col, Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun k ↦ if T 0 k = v.1 then 1 else 0),
    Fin.sum_univ_eq_sum_range (fun k ↦ if T 1 k = v.1 then 1 else 0)]
  have hcard :
      (∑ c ∈ Finset.range m, if T 0 c = v.1 then 1 else 0) +
        (∑ c ∈ Finset.range m, if T 1 c = v.1 then 1 else 0) =
        ((twoRowRect m).cells.filter fun p ↦ T p.1 p.2 = v.1).card := by
    rw [Finset.card_filter, twoRowRect_cells, Finset.sum_product, Finset.sum_range_succ,
      Finset.sum_range_one]
  rw [hcard, ← SemistandardYoungTableau.content_apply]
  exact twoRowSSYT_content n hm hle v

/-- Row-sum formula for `twoRowAdmissibleMatrix`. -/
@[simp]
theorem twoRowAdmissibleMatrix_rowSum {d m : ℕ} (n : Fin d → ℕ)
    (hm : ∑ i : Fin d, n i = 2 * m) (hle : ∀ i : Fin d, 2 * n i ≤ 2 * m) (v : Fin d) :
    (twoRowAdmissibleMatrix n hm hle).rowSum v = n v :=
  twoRowSSYT_admissibleMatrix n hm hle v

/-- Combinatorial proof of sufficiency via two-row semistandard Young tableaux: any sequence
`n : Fin d → ℕ` with even sum and `∀ i, 2 * n i ≤ ∑ j, n j` is realized by
`twoRowAdmissibleMatrix`. -/
theorem isAdmissibleSeq_of_twoRowSSYT {d : ℕ} {n : Fin d → ℕ}
    (heven : Even (∑ i : Fin d, n i)) (hle : ∀ i : Fin d, 2 * n i ≤ ∑ j : Fin d, n j) :
    IsAdmissibleSeq n := by
  rcases heven with ⟨m, hm⟩
  have hm' : ∑ i : Fin d, n i = 2 * m := by omega
  have hle' : ∀ i : Fin d, 2 * n i ≤ 2 * m := fun i ↦ by have := hle i; omega
  exact ⟨twoRowAdmissibleMatrix n hm' hle', twoRowAdmissibleMatrix_rowSum n hm' hle'⟩

/-! ### Counterexample to the Dimension-Reduction Induction Step -/

/-- Counterexample to the dimension-reduction induction step for admissible sequences: the sorted
strictly positive sequence `n = ![3, 3, 2]` has `n 0 ≥ n 1 ≥ n 2 > 0`, `n 0 > n 2`, even sum `8`,
and `∀ i, 2 * n i ≤ 8` (hence is admissible), yet the reduced two-term sequence
`n' = ![n 0 - n 2, n 1] = ![1, 3]` violates `2 * n' 1 ≤ n' 0 + n' 1` and is not admissible. -/
theorem counterexample_thm4_2_induction_step :
    let n : Fin 3 → ℕ := ![3, 3, 2]
    let n' : Fin 2 → ℕ := ![n 0 - n 2, n 1]
    (∀ i : Fin 3, 0 < n i) ∧
      n 0 ≥ n 1 ∧ n 1 ≥ n 2 ∧ n 0 > n 2 ∧
      Even (∑ i : Fin 3, n i) ∧
      (∀ i : Fin 3, 2 * n i ≤ ∑ j : Fin 3, n j) ∧
      IsAdmissibleSeq n ∧
      ¬ (2 * n' 1 ≤ n' 0 + n' 1) ∧
      ¬ IsAdmissibleSeq n' := by
  set n : Fin 3 → ℕ := ![3, 3, 2]
  set n' : Fin 2 → ℕ := ![n 0 - n 2, n 1]
  have hsum : ∑ i : Fin 3, n i = 8 := by decide
  have heven : Even (∑ i : Fin 3, n i) := ⟨4, by omega⟩
  have hle : ∀ i : Fin 3, 2 * n i ≤ ∑ j : Fin 3, n j := by decide
  have hadm : IsAdmissibleSeq n :=
    (isAdmissibleSeq_iff_even_sum_and_two_mul_le n).mpr ⟨heven, hle⟩
  have hnot_le : ¬ (2 * n' 1 ≤ n' 0 + n' 1) := by decide
  have hnot_adm : ¬ IsAdmissibleSeq n' := by
    rw [isAdmissibleSeq_iff_even_sum_and_two_mul_le]
    intro h
    have h1 := h.2 1
    rw [Fin.sum_univ_two] at h1
    exact hnot_le h1
  exact ⟨by decide, by decide, by decide, by decide, heven, hle, hadm, hnot_le, hnot_adm⟩

end Papers.arxiv_1908_09666
