module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen R. Davtyan, Gevorg M. Minasyan,
   Petros A. Petrosyan, "On the deficiency of complete multipartite graphs", arXiv:1912.01546v1,
   https://arxiv.org/abs/1912.01546v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IntervalEdgeColoring.Deficiency
public import Papers.arxiv_1912_01546.Defs

/-!
# General Upper Bound on the Deficiency of Complete Multipartite Graphs

This module formalizes Section 3 (Theorem 3.1 and Corollary 3.2) of Davtyan--Minasyan--Petrosyan
(*On the deficiency of complete multipartite graphs*, `arXiv:1912.01546v1`), proving the quadratic
upper bound on the deficiency of any complete `r`-partite graph (`r ≥ 3`) and its specialization
to complete tripartite graphs `K_{l, m, n}`, using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_1912_01546.theorem_3_1`: Theorem 3.1 (`\label{general_bound}`), generalizing the
  paper's ordering `n_1 ≥ n_r ≥ n_2 ≥ ... ≥ n_{r-1}` (unused in the shifted sum-of-indices
  coloring `α(v_i v_j) = 1 + i + j - s`) to arbitrary positive part sizes `n : Fin r → ℕ` (`r ≥ 3`).
- `Papers.arxiv_1912_01546.corollary_3_2`: Corollary 3.2 (`\label{tripartite}`),
  `def(K_{l, m, n}) ≤ min {l^2, m^2, n^2}` for all `l, m, n > 0`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_1912_01546

/-! ### Prefix sums and 1-based global vertex indexing -/

section SumIndexColoring

/-- Cumulative part-size prefix sum `σ(k) = ∑_{j < k} n_j`. -/
private def partPrefixSum {r : ℕ} (n : Fin r → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 < k), n j

/-- The empty prefix sum `σ(0)` equals `0`. -/
private theorem partPrefixSum_zero {r : ℕ} (n : Fin r → ℕ) :
    partPrefixSum n 0 = 0 := by
  simp [partPrefixSum]

/-- Recurrence `σ(k + 1) = σ(k) + n_k` for `k < r`. -/
private theorem partPrefixSum_succ {r : ℕ} (n : Fin r → ℕ) {k : ℕ} (hk : k < r) :
    partPrefixSum n (k + 1) = partPrefixSum n k + n ⟨k, hk⟩ := by
  unfold partPrefixSum
  have hfilter :
      Finset.univ.filter (fun j : Fin r ↦ j.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin r ↦ j.1 < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin r) ∉ Finset.univ.filter (fun j : Fin r ↦ j.1 < k) := by
    simp
  rw [hfilter, Finset.sum_insert hnotmem, add_comm]

/-- Recurrence `σ(i + 1) = σ(i) + n i` for `i : Fin r`. -/
private theorem partPrefixSum_succ_fin {r : ℕ} (n : Fin r → ℕ) (i : Fin r) :
    partPrefixSum n (i.1 + 1) = partPrefixSum n i.1 + n i := by
  simpa using partPrefixSum_succ n i.2

/-- Monotonicity of the prefix sum `σ`. -/
private theorem partPrefixSum_mono {r : ℕ} (n : Fin r → ℕ) {a b : ℕ} (hab : a ≤ b) :
    partPrefixSum n a ≤ partPrefixSum n b := by
  unfold partPrefixSum
  refine Finset.sum_le_sum_of_subset ?_
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

/-- The first prefix sum `σ(1)` equals `n_0`. -/
private theorem partPrefixSum_one {r : ℕ} (hr : 0 < r) (n : Fin r → ℕ) :
    partPrefixSum n 1 = n ⟨0, hr⟩ := by
  rw [partPrefixSum_succ n hr, partPrefixSum_zero, zero_add]

/-- 1-based global vertex index `i ∈ {1, ..., σ(r)}` assigning part `l` to
`{σ(l) + 1, ..., σ(l + 1)}`. -/
private def vertexIdx {r : ℕ} (n : Fin r → ℕ) (u : Σ i : Fin r, Fin (n i)) : ℕ :=
  partPrefixSum n u.1.1 + u.2.1 + 1

/-- Lower bound for `vertexIdx` within its part. -/
private theorem partPrefixSum_add_one_le_vertexIdx {r : ℕ} (n : Fin r → ℕ)
    (u : Σ i : Fin r, Fin (n i)) :
    partPrefixSum n u.1.1 + 1 ≤ vertexIdx n u := by
  unfold vertexIdx
  omega

/-- Upper bound for `vertexIdx` within its part. -/
private theorem vertexIdx_le_partPrefixSum_succ {r : ℕ} (n : Fin r → ℕ)
    (u : Σ i : Fin r, Fin (n i)) :
    vertexIdx n u ≤ partPrefixSum n (u.1.1 + 1) := by
  unfold vertexIdx
  rw [partPrefixSum_succ_fin n u.1]
  have hx : u.2.1 < n u.1 := u.2.2
  omega

/-- Global lower bound `1 ≤ vertexIdx n u`. -/
private theorem one_le_vertexIdx {r : ℕ} (n : Fin r → ℕ) (u : Σ i : Fin r, Fin (n i)) :
    1 ≤ vertexIdx n u := by
  unfold vertexIdx
  omega

/-- Global upper bound `vertexIdx n u ≤ σ(r)`. -/
private theorem vertexIdx_le_partPrefixSum_self {r : ℕ} (n : Fin r → ℕ)
    (u : Σ i : Fin r, Fin (n i)) :
    vertexIdx n u ≤ partPrefixSum n r := by
  exact le_trans (vertexIdx_le_partPrefixSum_succ n u)
    (partPrefixSum_mono n (show u.1.1 + 1 ≤ r by omega))

/-- The global 1-based vertex indexing `vertexIdx n` is injective. -/
private theorem vertexIdx_injective {r : ℕ} (n : Fin r → ℕ) :
    Function.Injective (vertexIdx n) := by
  intro u v huv
  have hpart : u.1 = v.1 := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := vertexIdx_le_partPrefixSum_succ n u
      have h2 := partPrefixSum_mono n (show u.1.1 + 1 ≤ v.1.1 by omega)
      have h3 := partPrefixSum_add_one_le_vertexIdx n v
      omega
    · have h1 := vertexIdx_le_partPrefixSum_succ n v
      have h2 := partPrefixSum_mono n (show v.1.1 + 1 ≤ u.1.1 by omega)
      have h3 := partPrefixSum_add_one_le_vertexIdx n u
      omega
  rcases u with ⟨i, x⟩
  rcases v with ⟨j, y⟩
  dsimp only at hpart
  subst hpart
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  change partPrefixSum n i.1 + x.1 + 1 = partPrefixSum n i.1 + y.1 + 1 at huv
  change x.1 = y.1
  omega

/-- Every integer in `[σ(i) + 1, σ(i + 1)]` is realized as `vertexIdx n ⟨i, x⟩`. -/
private theorem exists_vertexIdx_eq_in_part {r : ℕ} (n : Fin r → ℕ) (i : Fin r) {m : ℕ}
    (hm1 : partPrefixSum n i.1 + 1 ≤ m) (hm2 : m ≤ partPrefixSum n (i.1 + 1)) :
    ∃ x : Fin (n i), vertexIdx n ⟨i, x⟩ = m := by
  rw [partPrefixSum_succ_fin n i] at hm2
  refine ⟨⟨m - partPrefixSum n i.1 - 1, by omega⟩, ?_⟩
  dsimp only [vertexIdx]
  omega

/-- Every integer in `[σ(a) + 1, σ(b)]` (with `a ≤ b ≤ r`) is realized by a vertex in a part `i`
satisfying `a ≤ i < b`. -/
private theorem exists_vertexIdx_eq_in_range {r : ℕ} (n : Fin r → ℕ) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ r → ∀ {m : ℕ},
      partPrefixSum n a + 1 ≤ m → m ≤ partPrefixSum n b →
      ∃ v : Σ i : Fin r, Fin (n i), a ≤ v.1.1 ∧ v.1.1 < b ∧ vertexIdx n v = m := by
  intro a b
  induction b with
  | zero =>
    intro hab _ m hm1 hm2
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    omega
  | succ k ih =>
    intro hab hkr m hm1 hm2
    rcases eq_or_lt_of_le hab with rfl | hak
    · omega
    · have hak' : a ≤ k := Nat.le_of_lt_succ hak
      rcases le_or_gt m (partPrefixSum n k) with hle | hgt
      · obtain ⟨v, hv1, hv2, hvm⟩ := ih hak' (Nat.le_of_succ_le hkr) hm1 hle
        exact ⟨v, hv1, Nat.lt_succ_of_lt hv2, hvm⟩
      · have hkr' : k < r := Nat.lt_of_succ_le hkr
        obtain ⟨x, hx⟩ :=
          exists_vertexIdx_eq_in_part n ⟨k, hkr'⟩ (m := m)
            (by dsimp only; omega) (by dsimp only; exact hm2)
        exact ⟨⟨⟨k, hkr'⟩, x⟩, hak', Nat.lt_succ_self k, hx⟩

/-- Minimum endpoint index sum `s = 1 + (n_0 + 1)` over all edges of `K_{n_1, ..., n_r}`. -/
private def minEdgeSum {r : ℕ} (hr : 0 < r) (n : Fin r → ℕ) : ℕ :=
  1 + (n ⟨0, hr⟩ + 1)

/-- Any vertex outside part `0` has global index at least `n_0 + 1`. -/
private theorem partPrefixSum_one_add_one_le_vertexIdx {r : ℕ} (hr : 0 < r) (n : Fin r → ℕ)
    {u : Σ i : Fin r, Fin (n i)} (hu : 0 < u.1.1) :
    n ⟨0, hr⟩ + 1 ≤ vertexIdx n u := by
  have h1 := partPrefixSum_mono n (show 1 ≤ u.1.1 by omega)
  have h2 := partPrefixSum_add_one_le_vertexIdx n u
  rw [partPrefixSum_one hr n] at h1
  omega

/-- Every edge `{u, v}` satisfies `minEdgeSum hr n ≤ vertexIdx n u + vertexIdx n v`. -/
private theorem minEdgeSum_le_add_of_adj {r : ℕ} (hr : 0 < r) (n : Fin r → ℕ)
    {u v : Σ i : Fin r, Fin (n i)} (h : (completeMultipartiteGraphFin n).Adj u v) :
    minEdgeSum hr n ≤ vertexIdx n u + vertexIdx n v := by
  have hne : u.1 ≠ v.1 := h
  have hu1 := one_le_vertexIdx n u
  have hv1 := one_le_vertexIdx n v
  unfold minEdgeSum
  by_cases hu0 : u.1.1 = 0
  · have hv0 : 0 < v.1.1 := by
      by_contra hvz
      exact hne (Fin.ext (by omega))
    have hv := partPrefixSum_one_add_one_le_vertexIdx hr n hv0
    omega
  · have hu := partPrefixSum_one_add_one_le_vertexIdx hr n (Nat.pos_of_ne_zero hu0)
    omega

/-- The shifted sum-of-indices edge coloring `α(v_i v_j) = 1 + i + j - s`. -/
private def sumIndexColoring {r : ℕ} (hr : 0 < r) (n : Fin r → ℕ) :
    (completeMultipartiteGraphFin n).EdgeLabeling ℕ :=
  EdgeLabeling.mk
    (fun u v _ ↦ 1 + vertexIdx n u + vertexIdx n v - minEdgeSum hr n)
    (fun u v _ ↦ by omega)

/-- Evaluation of `sumIndexColoring` on an adjacent pair. -/
private theorem sumIndexColoring_get {r : ℕ} (hr : 0 < r) (n : Fin r → ℕ)
    {u v : Σ i : Fin r, Fin (n i)} (h : (completeMultipartiteGraphFin n).Adj u v) :
    (sumIndexColoring hr n).get u v h =
      1 + vertexIdx n u + vertexIdx n v - minEdgeSum hr n := rfl

/-- The coloring `sumIndexColoring` is a proper edge coloring of `K_{n_1, ..., n_r}`. -/
private theorem isProperEdgeColoring_sumIndexColoring {r : ℕ} (hr : 0 < r) (n : Fin r → ℕ) :
    (completeMultipartiteGraphFin n).IsProperEdgeColoring (sumIndexColoring hr n) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro u v₁ v₂ h₁ h₂ heq
  have hval : 1 + vertexIdx n u + vertexIdx n v₁ - minEdgeSum hr n =
      1 + vertexIdx n u + vertexIdx n v₂ - minEdgeSum hr n := heq
  have hs₁ := minEdgeSum_le_add_of_adj hr n h₁
  have hs₂ := minEdgeSum_le_add_of_adj hr n h₂
  exact vertexIdx_injective n (by omega)

/-- For every vertex `u` in part `0`, its incident color set is a single closed interval, so its
vertex deficiency is `0`. -/
private theorem vertexDeficiency_sumIndexColoring_zero {r : ℕ} (hr : 0 < r) (n : Fin r → ℕ)
    {u : Σ i : Fin r, Fin (n i)} (hu : u.1.1 = 0) :
    (sumIndexColoring hr n).vertexDeficiency u = 0 := by
  have hinc : (sumIndexColoring hr n).incidentColorSet u =
      Set.Icc (1 + vertexIdx n u + (partPrefixSum n 1 + 1) - minEdgeSum hr n)
        (1 + vertexIdx n u + partPrefixSum n r - minEdgeSum hr n) := by
    ext c
    rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨v, hadj, rfl⟩
      rw [sumIndexColoring_get]
      have hv_pos : 0 < v.1.1 := by
        have hne : u.1 ≠ v.1 := hadj
        by_contra hvz
        exact hne (Fin.ext (by omega))
      have hv_lo : partPrefixSum n 1 + 1 ≤ vertexIdx n v := by
        have h1 := partPrefixSum_mono n (show 1 ≤ v.1.1 by omega)
        have h2 := partPrefixSum_add_one_le_vertexIdx n v
        omega
      have hv_hi := vertexIdx_le_partPrefixSum_self n v
      omega
    · rintro ⟨hc1, hc2⟩
      have hu1 := one_le_vertexIdx n u
      have hs_le : minEdgeSum hr n ≤ vertexIdx n u + (partPrefixSum n 1 + 1) := by
        unfold minEdgeSum
        rw [partPrefixSum_one hr n]
        omega
      set m := c + minEdgeSum hr n - 1 - vertexIdx n u
      have hm1 : partPrefixSum n 1 + 1 ≤ m := by omega
      have hm2 : m ≤ partPrefixSum n r := by omega
      obtain ⟨v, hv1, _, hvm⟩ :=
        exists_vertexIdx_eq_in_range n (Nat.succ_le_of_lt hr) le_rfl hm1 hm2
      have hadj : (completeMultipartiteGraphFin n).Adj u v := by
        intro heq
        have : u.1.1 = v.1.1 := congrArg Fin.val heq
        omega
      refine ⟨v, hadj, ?_⟩
      rw [sumIndexColoring_get, hvm]
      omega
  rw [EdgeLabeling.vertexDeficiency_def, hinc, setDeficiency_Icc]

/-- For every vertex `u` in the last part `r - 1` (`r ≥ 2`), its incident color set is a single
closed interval, so its vertex deficiency is `0`. -/
private theorem vertexDeficiency_sumIndexColoring_last {r : ℕ} (hr : 2 ≤ r) (n : Fin r → ℕ)
    {u : Σ i : Fin r, Fin (n i)} (hu : u.1.1 = r - 1) :
    (sumIndexColoring (by omega : 0 < r) n).vertexDeficiency u = 0 := by
  have hr0 : 0 < r := by omega
  have hu_pos : 0 < u.1.1 := by omega
  have hu_lo : minEdgeSum hr0 n ≤ vertexIdx n u + 1 := by
    have h := partPrefixSum_one_add_one_le_vertexIdx hr0 n hu_pos
    unfold minEdgeSum
    omega
  have hinc : (sumIndexColoring hr0 n).incidentColorSet u =
      Set.Icc (1 + vertexIdx n u + 1 - minEdgeSum hr0 n)
        (1 + vertexIdx n u + partPrefixSum n (r - 1) - minEdgeSum hr0 n) := by
    ext c
    rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨v, hadj, rfl⟩
      rw [sumIndexColoring_get]
      have hv_lt : v.1.1 < r - 1 := by
        have hne : u.1 ≠ v.1 := hadj
        have hv_r : v.1.1 < r := v.1.2
        by_contra hge
        exact hne (Fin.ext (by omega))
      have hv_lo := one_le_vertexIdx n v
      have hv_hi : vertexIdx n v ≤ partPrefixSum n (r - 1) :=
        le_trans (vertexIdx_le_partPrefixSum_succ n v)
          (partPrefixSum_mono n (Nat.succ_le_of_lt hv_lt))
      omega
    · rintro ⟨hc1, hc2⟩
      set m := c + minEdgeSum hr0 n - 1 - vertexIdx n u
      have hm1 : partPrefixSum n 0 + 1 ≤ m := by
        rw [partPrefixSum_zero]
        omega
      have hm2 : m ≤ partPrefixSum n (r - 1) := by omega
      obtain ⟨v, _, hv2, hvm⟩ :=
        exists_vertexIdx_eq_in_range n (Nat.zero_le (r - 1)) (Nat.sub_le r 1) hm1 hm2
      have hadj : (completeMultipartiteGraphFin n).Adj u v := by
        intro heq
        have : u.1.1 = v.1.1 := congrArg Fin.val heq
        omega
      refine ⟨v, hadj, ?_⟩
      rw [sumIndexColoring_get, hvm]
      omega
  rw [EdgeLabeling.vertexDeficiency_def, hinc, setDeficiency_Icc]

/-- For every vertex `u` in an interior part `0 < u.1 < r - 1`, its incident color set is the
union of two nonempty intervals separated by a gap of length `n u.1`, so its vertex deficiency
equals `n u.1`. -/
private theorem vertexDeficiency_sumIndexColoring_mid {r : ℕ} (hr : 3 ≤ r) (n : Fin r → ℕ)
    (hpos : ∀ i : Fin r, 0 < n i) {u : Σ i : Fin r, Fin (n i)}
    (hu_lo : 0 < u.1.1) (hu_hi : u.1.1 < r - 1) :
    (sumIndexColoring (by omega : 0 < r) n).vertexDeficiency u = n u.1 := by
  have hr0 : 0 < r := by omega
  have hs_le : minEdgeSum hr0 n ≤ vertexIdx n u + 1 := by
    have h := partPrefixSum_one_add_one_le_vertexIdx hr0 n hu_lo
    unfold minEdgeSum
    omega
  set a := 1 + vertexIdx n u + 1 - minEdgeSum hr0 n
  set b := 1 + vertexIdx n u + partPrefixSum n u.1.1 - minEdgeSum hr0 n
  set c := 1 + vertexIdx n u + (partPrefixSum n (u.1.1 + 1) + 1) - minEdgeSum hr0 n
  set d := 1 + vertexIdx n u + partPrefixSum n r - minEdgeSum hr0 n
  have hinc : (sumIndexColoring hr0 n).incidentColorSet u = Set.Icc a b ∪ Set.Icc c d := by
    ext col
    rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_union, Set.mem_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨v, hadj, rfl⟩
      rw [sumIndexColoring_get]
      have hne : u.1.1 ≠ v.1.1 := fun h ↦ hadj (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right
        have hv_lo : partPrefixSum n (u.1.1 + 1) + 1 ≤ vertexIdx n v := by
          have h1 := partPrefixSum_mono n (show u.1.1 + 1 ≤ v.1.1 by omega)
          have h2 := partPrefixSum_add_one_le_vertexIdx n v
          omega
        have hv_hi := vertexIdx_le_partPrefixSum_self n v
        omega
      · left
        have hv_lo := one_le_vertexIdx n v
        have hv_hi : vertexIdx n v ≤ partPrefixSum n u.1.1 :=
          le_trans (vertexIdx_le_partPrefixSum_succ n v)
            (partPrefixSum_mono n (show v.1.1 + 1 ≤ u.1.1 by omega))
        omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · set m := col + minEdgeSum hr0 n - 1 - vertexIdx n u
        have hm1 : partPrefixSum n 0 + 1 ≤ m := by
          rw [partPrefixSum_zero]
          omega
        have hm2 : m ≤ partPrefixSum n u.1.1 := by omega
        obtain ⟨v, _, hv2, hvm⟩ :=
          exists_vertexIdx_eq_in_range n (Nat.zero_le u.1.1) (Nat.le_of_lt u.1.2) hm1 hm2
        have hadj : (completeMultipartiteGraphFin n).Adj u v := by
          intro heq
          have : u.1.1 = v.1.1 := congrArg Fin.val heq
          omega
        refine ⟨v, hadj, ?_⟩
        rw [sumIndexColoring_get, hvm]
        omega
      · set m := col + minEdgeSum hr0 n - 1 - vertexIdx n u
        have hm1 : partPrefixSum n (u.1.1 + 1) + 1 ≤ m := by omega
        have hm2 : m ≤ partPrefixSum n r := by omega
        obtain ⟨v, hv1, _, hvm⟩ :=
          exists_vertexIdx_eq_in_range n (show u.1.1 + 1 ≤ r by omega) le_rfl hm1 hm2
        have hadj : (completeMultipartiteGraphFin n).Adj u v := by
          intro heq
          have : u.1.1 = v.1.1 := congrArg Fin.val heq
          omega
        refine ⟨v, hadj, ?_⟩
        rw [sumIndexColoring_get, hvm]
        omega
  have h1_le_sig : 1 ≤ partPrefixSum n u.1.1 := by
    have h1 := partPrefixSum_mono n (show 1 ≤ u.1.1 by omega)
    rw [partPrefixSum_one hr0 n] at h1
    have h0 := hpos ⟨0, hr0⟩
    omega
  have hsig_lt_r : partPrefixSum n (u.1.1 + 1) + 1 ≤ partPrefixSum n r := by
    have hle := partPrefixSum_mono n (show u.1.1 + 1 ≤ r - 1 by omega)
    have hr_succ : partPrefixSum n r = partPrefixSum n (r - 1) + n ⟨r - 1, by omega⟩ := by
      have h := partPrefixSum_succ n (k := r - 1) (by omega)
      have hrr : r - 1 + 1 = r := by omega
      rwa [hrr] at h
    have hlast := hpos ⟨r - 1, by omega⟩
    omega
  have hsucc : partPrefixSum n (u.1.1 + 1) = partPrefixSum n u.1.1 + n u.1 :=
    partPrefixSum_succ_fin n u.1
  have hab : a ≤ b := by omega
  have hcd : c ≤ d := by omega
  have hbc : b < c := by omega
  rw [EdgeLabeling.vertexDeficiency_def, hinc, setDeficiency_Icc_union_Icc hab hcd hbc]
  omega

/-- The total coloring deficiency of `sumIndexColoring` equals `∑_{0 < i < r - 1} (n i) ^ 2`. -/
private theorem coloringDeficiency_sumIndexColoring {r : ℕ} (hr : 3 ≤ r) (n : Fin r → ℕ)
    (hpos : ∀ i : Fin r, 0 < n i) :
    (sumIndexColoring (by omega : 0 < r) n).coloringDeficiency =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.1 ∧ i.1 < r - 1), (n i) ^ 2 := by
  have hr0 : 0 < r := by omega
  have hr2 : 2 ≤ r := by omega
  rw [EdgeLabeling.coloringDeficiency_def, Fintype.sum_sigma]
  have hpart : ∀ i : Fin r,
      ∑ x : Fin (n i), (sumIndexColoring hr0 n).vertexDeficiency ⟨i, x⟩ =
        if 0 < i.1 ∧ i.1 < r - 1 then (n i) ^ 2 else 0 := by
    intro i
    by_cases hmid : 0 < i.1 ∧ i.1 < r - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmid h)]
      calc
        ∑ x : Fin (n i), (sumIndexColoring hr0 n).vertexDeficiency ⟨i, x⟩
          = ∑ _x : Fin (n i), n i :=
              Finset.sum_congr rfl fun x _ ↦
                vertexDeficiency_sumIndexColoring_mid hr n hpos hmid.1 hmid.2
        _ = n i * n i := by simp
        _ = (n i) ^ 2 := by ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmid)]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hi : i.1 = 0 ∨ i.1 = r - 1 := by
        have := i.2
        omega
      rcases hi with h0 | hlast
      · exact vertexDeficiency_sumIndexColoring_zero hr0 n h0
      · exact vertexDeficiency_sumIndexColoring_last hr2 n hlast
  calc
    ∑ i : Fin r, ∑ x : Fin (n i), (sumIndexColoring hr0 n).vertexDeficiency ⟨i, x⟩
      = ∑ i : Fin r, (if 0 < i.1 ∧ i.1 < r - 1 then (n i) ^ 2 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hpart i
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.1 ∧ i.1 < r - 1), (n i) ^ 2 := by
          rw [Finset.sum_filter]

end SumIndexColoring

/-! ### General upper bound and tripartite corollary -/

section MainTheorems

/-- General upper bound on the deficiency of a complete `r`-partite graph (`r ≥ 3`) with positive
part sizes `n : Fin r → ℕ`: the deficiency is at most the sum of squares of the interior part
sizes `n_i` for `0 < i < r - 1`. -/
theorem theorem_3_1 {r : ℕ} (hr : 3 ≤ r) (n : Fin r → ℕ) (hpos : ∀ i : Fin r, 0 < n i) :
    (completeMultipartiteGraphFin n).deficiency ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.1 ∧ i.1 < r - 1), (n i) ^ 2 := by
  have hr0 : 0 < r := by omega
  calc
    (completeMultipartiteGraphFin n).deficiency
      ≤ (sumIndexColoring hr0 n).coloringDeficiency :=
          deficiency_le_coloringDeficiency (isProperEdgeColoring_sumIndexColoring hr0 n)
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.1 ∧ i.1 < r - 1), (n i) ^ 2 :=
          coloringDeficiency_sumIndexColoring hr n hpos

/-- For any positive `a, b, c`, the deficiency of `K_{a, b, c}` is at most `b ^ 2`. -/
private theorem deficiency_tripartite_le_middle_sq (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (completeMultipartiteGraphFin (tripartiteSizes a b c)).deficiency ≤ b ^ 2 := by
  have hpos : ∀ i : Fin 3, 0 < tripartiteSizes a b c i := by
    intro i
    fin_cases i <;> simp [tripartiteSizes_def, ha, hb, hc]
  have hbound := theorem_3_1 (r := 3) (by omega) (tripartiteSizes a b c) hpos
  have hfilter :
      Finset.univ.filter (fun i : Fin 3 ↦ 0 < i.1 ∧ i.1 < 3 - 1) = {(1 : Fin 3)} := by
    decide
  rw [hfilter, Finset.sum_singleton] at hbound
  calc
    (completeMultipartiteGraphFin (tripartiteSizes a b c)).deficiency
      ≤ (tripartiteSizes a b c 1) ^ 2 := hbound
    _ = b ^ 2 := by rw [tripartiteSizes_def]; rfl

/-- For any positive integers `l, m, n`, the deficiency of the complete tripartite graph
`K_{l, m, n}` is at most `min (l ^ 2) (min (m ^ 2) (n ^ 2))`. -/
theorem corollary_3_2 (l m n : ℕ) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    (completeMultipartiteGraphFin (tripartiteSizes l m n)).deficiency ≤
      min (l ^ 2) (min (m ^ 2) (n ^ 2)) := by
  refine le_min ?_ (le_min ?_ ?_)
  · have hcomp : tripartiteSizes l m n ∘ Equiv.swap (0 : Fin 3) 1 = tripartiteSizes m l n := by
      ext i
      fin_cases i <;> simp [tripartiteSizes_def, Equiv.swap_apply_def]
    rw [← deficiency_completeMultipartiteGraphFin_perm (tripartiteSizes l m n) (Equiv.swap 0 1),
      hcomp]
    exact deficiency_tripartite_le_middle_sq m l n hm hl hn
  · exact deficiency_tripartite_le_middle_sq l m n hl hm hn
  · have hcomp : tripartiteSizes l m n ∘ Equiv.swap (1 : Fin 3) 2 = tripartiteSizes l n m := by
      ext i
      fin_cases i <;> simp [tripartiteSizes_def, Equiv.swap_apply_def]
    rw [← deficiency_completeMultipartiteGraphFin_perm (tripartiteSizes l m n) (Equiv.swap 1 2),
      hcomp]
    exact deficiency_tripartite_le_middle_sq l n m hl hn hm

end MainTheorems

end Papers.arxiv_1912_01546
