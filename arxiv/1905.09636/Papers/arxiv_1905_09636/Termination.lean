module

public import Papers.arxiv_1905_09636.Algorithm

/-!
# Finite Termination of Grothmann's Phase-I Simplex Rule

This module formalizes Theorem 1 of R. Grothmann,
*A Simple Rule to find a Basic Feasible Solution* (`arXiv:1905.09636v1`):

- **Cycle impossibility (`no_periodic_step_cycle`)**: a non-terminating periodic sequence of
  column bases $C_0 \to C_1 \to \dots \to C_k = C_0$ under Grothmann's pivot rule cannot exist.
  Considering the maximal column index $j_u$ that enters and leaves along the cycle, the tableau
  row at the insertion basis $C_a$ and the basic solution at the removal basis $C_b$ contradict
  $\tilde{A}^{(a)} x^{(b)} = \tilde{b}^{(a)}$.
- **Main Theorem (`grothmann_phase1_terminates`)**: starting from any column base $J_0$, the
  algorithm terminates in at most `Fintype.card (ColumnBase A)` pivot steps either with a basic
  feasible solution (`IsPrimalFeasible A b x`) or with a failure of Step 2 that
  certifies primal infeasibility (`¬ ∃ x, IsPrimalFeasible A b x`).
- **Full-rank corollary (`grothmann_phase1_of_rank_eq`)**: whenever $\mathrm{rank}(A) = m$,
  there exists an initial column base from which the algorithm terminates with a basic feasible
  solution or an infeasibility certificate.

## Main declarations

- `Papers.arxiv_1905_09636.no_periodic_step_cycle`: non-existence of non-trivial periodic pivot
  cycles.
- `Papers.arxiv_1905_09636.grothmann_phase1_terminates`: Theorem 1 of `arXiv:1905.09636v1`.
- `Papers.arxiv_1905_09636.grothmann_phase1_of_rank_eq`: Theorem 1 combined with
  `rank(A) = m`.

## Source correspondence

Source `main.tex` (`arXiv:1905.09636v1`):
- Section 2, Theorem 1 and Proof (lines 129–195).
-/

public section

open scoped Matrix

namespace Papers.arxiv_1905_09636

section CycleHelpers

variable {m n : ℕ} {K : Type*} [CommRing K]

/-- In any sorted column base `J`, the number of basis columns strictly smaller than `J.toEmb r`
is equal to `r.val`. -/
private lemma card_support_lt_apply {A : Matrix (Fin m) (Fin n) K} (J : ColumnBase A) (r : Fin m) :
    (J.support.filter (fun c ↦ c < J.toEmb r)).card = r.val := by
  have hfilter : J.support.filter (fun c ↦ c < J.toEmb r) =
      (Finset.univ.filter (fun k : Fin m ↦ k < r)).image J.toEmb := by
    ext c
    simp only [Finset.mem_filter, ColumnBase.mem_support_iff, Set.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k, rfl⟩, hlt⟩
      exact ⟨k, J.toEmb.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨k, hlt, rfl⟩
      exact ⟨⟨k, rfl⟩, J.toEmb.lt_iff_lt.mpr hlt⟩
  rw [hfilter, Finset.card_image_of_injective _ J.toEmb.injective]
  have hbij : (Finset.univ.filter (fun k : Fin m ↦ k < r)).card = (Finset.range r.val).card := by
    refine Finset.card_bij (fun (k : Fin m) _ ↦ k.val) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_range.2 (Finset.mem_filter.1 hk).2
    · intro k₁ _ k₂ _ hval
      exact Fin.ext hval
    · intro v hv
      have hvm : v < m := lt_trans (Finset.mem_range.1 hv) r.isLt
      exact ⟨⟨v, hvm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hv⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- The finset of column indices that appear in some basis of `cyc` and are absent from another. -/
private noncomputable def movedCols {A : Matrix (Fin m) (Fin n) K}
    (cyc : ℕ → ColumnBase A) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j ↦ (∃ r : ℕ, j ∈ (cyc r).support) ∧ (∃ r : ℕ, j ∉ (cyc r).support))

private lemma mem_movedCols_iff {A : Matrix (Fin m) (Fin n) K} {cyc : ℕ → ColumnBase A}
    {j : Fin n} :
    j ∈ movedCols cyc ↔ (∃ r : ℕ, j ∈ (cyc r).support) ∧ (∃ r : ℕ, j ∉ (cyc r).support) := by
  classical
  simp [movedCols]

private lemma exists_insert_step {A : Matrix (Fin m) (Fin n) K} {cyc : ℕ → ColumnBase A}
    {k : ℕ} (hk : 0 < k) (hper : ∀ r : ℕ, cyc (r + k) = cyc r) {j : Fin n}
    (hj_in : ∃ r : ℕ, j ∈ (cyc r).support) (hj_out : ∃ r : ℕ, j ∉ (cyc r).support) :
    ∃ a : ℕ, j ∉ (cyc a).support ∧ j ∈ (cyc (a + 1)).support := by
  obtain ⟨r₁, hr₁⟩ := hj_in
  obtain ⟨r₂, hr₂⟩ := hj_out
  have hper_mul : ∀ d r : ℕ, cyc (r + d * k) = cyc r := by
    intro d
    induction d with
    | zero => intro r; simp
    | succ d ih =>
      intro r
      rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  obtain ⟨d, hd⟩ : ∃ d : ℕ, r₂ ≤ r₁ + d * k := ⟨r₂, by nlinarith⟩
  have h_end : j ∈ (cyc (r₁ + d * k)).support := by rwa [hper_mul]
  suffices H : ∀ diff : ℕ, ∀ t : ℕ, t + diff = r₁ + d * k → j ∉ (cyc t).support →
      ∃ a : ℕ, j ∉ (cyc a).support ∧ j ∈ (cyc (a + 1)).support from
    H (r₁ + d * k - r₂) r₂ (Nat.add_sub_of_le hd) hr₂
  intro diff
  induction diff with
  | zero =>
    intro t ht hnot
    rw [Nat.add_zero] at ht
    subst ht
    exact False.elim (hnot h_end)
  | succ diff ih =>
    intro t ht hnot
    by_cases ht1 : j ∈ (cyc (t + 1)).support
    · exact ⟨t, hnot, ht1⟩
    · exact ih (t + 1) (by omega) ht1

private lemma exists_remove_step {A : Matrix (Fin m) (Fin n) K} {cyc : ℕ → ColumnBase A}
    {k : ℕ} (hk : 0 < k) (hper : ∀ r : ℕ, cyc (r + k) = cyc r) {j : Fin n}
    (hj_in : ∃ r : ℕ, j ∈ (cyc r).support) (hj_out : ∃ r : ℕ, j ∉ (cyc r).support) :
    ∃ b : ℕ, j ∈ (cyc b).support ∧ j ∉ (cyc (b + 1)).support := by
  obtain ⟨r₁, hr₁⟩ := hj_in
  obtain ⟨r₂, hr₂⟩ := hj_out
  have hper_mul : ∀ d r : ℕ, cyc (r + d * k) = cyc r := by
    intro d
    induction d with
    | zero => intro r; simp
    | succ d ih =>
      intro r
      rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  obtain ⟨d, hd⟩ : ∃ d : ℕ, r₁ ≤ r₂ + d * k := ⟨r₁, by nlinarith⟩
  have h_end : j ∉ (cyc (r₂ + d * k)).support := by rwa [hper_mul]
  suffices H : ∀ diff : ℕ, ∀ t : ℕ, t + diff = r₂ + d * k → j ∈ (cyc t).support →
      ∃ b : ℕ, j ∈ (cyc b).support ∧ j ∉ (cyc (b + 1)).support from
    H (r₂ + d * k - r₁) r₁ (Nat.add_sub_of_le hd) hr₁
  intro diff
  induction diff with
  | zero =>
    intro t ht hin
    rw [Nat.add_zero] at ht
    subst ht
    exact False.elim (h_end hin)
  | succ diff ih =>
    intro t ht hin
    by_cases ht1 : j ∉ (cyc (t + 1)).support
    · exact ⟨t, hin, ht1⟩
    · push Not at ht1
      exact ih (t + 1) (by omega) ht1

end CycleHelpers

section CycleAnalysis

variable {m n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Two consecutive bases in a pivot transition are always distinct. -/
private lemma ne_of_step_eq_next {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {J J' : ColumnBase A} (h : step A b J = .next J') :
    J' ≠ J := by
  obtain ⟨hr, hc, rfl⟩ := step_eq_next_iff.mp h
  intro heq
  have hsupp := congrArg ColumnBase.support heq
  have hmem : pivotCol A J (pivotRow A b J hr) hc ∈ J.support := by
    rw [← hsupp, exchangeColumnBase_support]
    exact Finset.mem_insert_self _ _
  rw [ColumnBase.mem_support_iff] at hmem
  exact notMem_range_of_tildeA_neg (pivotCol_tildeA_neg A J (pivotRow A b J hr) hc) hmem

private lemma movedCols_nonempty {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {cyc : ℕ → ColumnBase A} (hstep : ∀ r : ℕ, step A b (cyc r) = .next (cyc (r + 1))) :
    (movedCols cyc).Nonempty := by
  have hne : (cyc 0).support ≠ (cyc 1).support := fun h ↦
    ne_of_step_eq_next (hstep 0) (ColumnBase.support_injective h.symm)
  have hnot_sub : ¬ (cyc 0).support ⊆ (cyc 1).support := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by simp))
  obtain ⟨j, hj0, hj1⟩ := Finset.not_subset.mp hnot_sub
  exact ⟨j, mem_movedCols_iff.2 ⟨⟨0, hj0⟩, ⟨1, hj1⟩⟩⟩

/-- Grothmann's cycle impossibility lemma (`arXiv:1905.09636v1`, lines 137–194): there is no
periodic sequence of column bases `cyc` with period `k > 0` advancing via `step A b (cyc r) =
.next (cyc (r + 1))`. -/
theorem no_periodic_step_cycle {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {cyc : ℕ → ColumnBase A} {k : ℕ} (hk : 0 < k)
    (hper : ∀ r : ℕ, cyc (r + k) = cyc r)
    (hstep : ∀ r : ℕ, step A b (cyc r) = .next (cyc (r + 1))) :
    False := by
  have hmoved : (movedCols cyc).Nonempty := movedCols_nonempty hstep
  let ju : Fin n := (movedCols cyc).max' hmoved
  have hju_mem : ju ∈ movedCols cyc := Finset.max'_mem _ hmoved
  obtain ⟨hju_in, hju_out⟩ := mem_movedCols_iff.1 hju_mem
  have hju_max : ∀ j : Fin n, ju < j → ∀ r : ℕ, j ∈ (cyc r).support ↔ j ∈ (cyc 0).support := by
    intro j hj r
    have hnot_moved : j ∉ movedCols cyc := fun hm ↦
      not_le_of_gt hj (Finset.le_max' _ j hm)
    rw [mem_movedCols_iff] at hnot_moved
    by_cases h0 : j ∈ (cyc 0).support
    · refine ⟨fun _ ↦ h0, fun _ ↦ ?_⟩
      by_contra hr
      exact hnot_moved ⟨⟨0, h0⟩, ⟨r, hr⟩⟩
    · refine ⟨fun hr ↦ False.elim (hnot_moved ⟨⟨r, hr⟩, ⟨0, h0⟩⟩), fun h ↦ False.elim (h0 h)⟩
  obtain ⟨a, hja_out, hja_in⟩ := exists_insert_step hk hper hju_in hju_out
  obtain ⟨b_idx, hjb_in, hjb_out⟩ := exists_remove_step hk hper hju_in hju_out
  let upperTail : Finset (Fin n) := (cyc 0).support.filter (fun j ↦ ju < j)
  have hupper_eq : ∀ r : ℕ, (cyc r).support.filter (fun j ↦ ju < j) = upperTail := by
    intro r
    ext j
    simp only [upperTail, Finset.mem_filter]
    exact ⟨fun ⟨hj, hgt⟩ ↦ ⟨(hju_max j hgt r).1 hj, hgt⟩,
           fun ⟨hj, hgt⟩ ↦ ⟨(hju_max j hgt r).2 hj, hgt⟩⟩
  let lowerB : Finset (Fin n) := (cyc b_idx).support.filter (fun j ↦ j < ju)
  have hb_split : (cyc b_idx).support = insert ju (lowerB ∪ upperTail) := by
    ext j
    rw [← hupper_eq b_idx]
    simp only [lowerB, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      rcases lt_trichotomy j ju with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨hj, hlt⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hj, hgt⟩)
    · rintro (rfl | ⟨hj, _⟩ | ⟨hj, _⟩)
      · exact hjb_in
      · exact hj
      · exact hj
  have hju_not_union : ju ∉ lowerB ∪ upperTail := by
    simp [lowerB, upperTail]
  have hdisj_lu : Disjoint lowerB upperTail := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [lowerB, upperTail, Finset.mem_filter] at hj1 hj2
    exact not_lt_of_gt hj1.2 hj2.2
  have hm_eq : m = lowerB.card + 1 + upperTail.card := by
    have hc := (cyc b_idx).card_support
    rw [hb_split, Finset.card_insert_of_notMem hju_not_union,
      Finset.card_union_of_disjoint hdisj_lu] at hc
    omega
  let u : Fin m := ⟨lowerB.card, by omega⟩
  have hu_val : u.val = lowerB.card := rfl
  have hcb_u : (cyc b_idx).toEmb u = ju := by
    obtain ⟨rb, hrb⟩ : ju ∈ Set.range (cyc b_idx).toEmb :=
      (ColumnBase.mem_support_iff _).1 hjb_in
    have hcard_rb := card_support_lt_apply (cyc b_idx) rb
    rw [hrb] at hcard_rb
    have hrb_eq_u : rb = u := Fin.ext hcard_rb.symm
    rw [← hrb_eq_u, hrb]
  let lowerA : Finset (Fin n) := (cyc a).support.filter (fun j ↦ j < ju)
  have ha_split : (cyc a).support = lowerA ∪ upperTail := by
    ext j
    rw [← hupper_eq a]
    simp only [lowerA, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      rcases lt_trichotomy j ju with hlt | rfl | hgt
      · exact Or.inl ⟨hj, hlt⟩
      · exact False.elim (hja_out hj)
      · exact Or.inr ⟨hj, hgt⟩
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hdisj_au : Disjoint lowerA upperTail := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [lowerA, upperTail, Finset.mem_filter] at hj1 hj2
    exact not_lt_of_gt hj1.2 hj2.2
  have hlowerA_card : lowerA.card = u.val + 1 := by
    have hc := (cyc a).card_support
    rw [ha_split, Finset.card_union_of_disjoint hdisj_au] at hc
    omega
  have hca_le_u_lt : ∀ r : Fin m, r ≤ u → (cyc a).toEmb r < ju := by
    intro r hru
    by_contra hge
    push Not at hge
    have hsub : lowerA ⊆ (cyc a).support.filter (fun c ↦ c < (cyc a).toEmb r) := by
      intro c hc
      simp only [lowerA, Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, lt_of_lt_of_le hc.2 hge⟩
    have hle := Finset.card_le_card hsub
    rw [hlowerA_card, card_support_lt_apply] at hle
    exact not_le_of_gt (Nat.lt_succ_of_le hru) hle
  have hca_gt_u_gt : ∀ r : Fin m, u < r → ju < (cyc a).toEmb r := by
    intro r hur
    by_contra hle
    push Not at hle
    have hlt : (cyc a).toEmb r < ju :=
      lt_of_le_of_ne hle (fun heq ↦ hja_out (heq ▸ (ColumnBase.mem_support_iff _).2 ⟨r, rfl⟩))
    have hsub : insert ((cyc a).toEmb r)
        ((cyc a).support.filter (fun c ↦ c < (cyc a).toEmb r)) ⊆ lowerA := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_filter, lowerA] at hc ⊢
      rcases hc with rfl | ⟨hc1, hc2⟩
      · exact ⟨(ColumnBase.mem_support_iff _).2 ⟨r, rfl⟩, hlt⟩
      · exact ⟨hc1, lt_trans hc2 hlt⟩
    have hnotmem : (cyc a).toEmb r ∉ (cyc a).support.filter (fun c ↦ c < (cyc a).toEmb r) := by
      simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem, card_support_lt_apply, hlowerA_card] at hcard
    have hur_val : u.val < r.val := hur
    omega
  obtain ⟨hr_a, hc_a, hnext_a⟩ := step_eq_next_iff.mp (hstep a)
  let ia : Fin m := pivotRow A b (cyc a) hr_a
  let ja : Fin n := pivotCol A (cyc a) ia hc_a
  have hja_eq : ja = ju := by
    have hmem : ju ∈ (cyc (a + 1)).support := hja_in
    rw [hnext_a, exchangeColumnBase_support, Finset.mem_insert, Finset.mem_erase] at hmem
    rcases hmem with h1 | ⟨_, hmem_a⟩
    · exact h1.symm
    · exact False.elim (hja_out hmem_a)
  have hia_le_u : ia ≤ u := by
    have hleave_in : (cyc a).toEmb ia ∈ (cyc a).support :=
      (ColumnBase.mem_support_iff _).2 ⟨ia, rfl⟩
    have hleave_out : (cyc a).toEmb ia ∉ (cyc (a + 1)).support := by
      rw [hnext_a, exchangeColumnBase_support, Finset.mem_insert, Finset.mem_erase]
      rintro (heq | ⟨hne, _⟩)
      · have hmem_ia :
            pivotCol A (cyc a) (pivotRow A b (cyc a) hr_a) hc_a ∈ Set.range (cyc a).toEmb :=
          ⟨ia, heq⟩
        exact notMem_range_of_tildeA_neg (pivotCol_tildeA_neg A (cyc a) ia hc_a) hmem_ia
      · exact hne rfl
    have hleave_moved : (cyc a).toEmb ia ∈ movedCols cyc :=
      mem_movedCols_iff.2 ⟨⟨a, hleave_in⟩, ⟨a + 1, hleave_out⟩⟩
    have hleave_le : (cyc a).toEmb ia ≤ ju := Finset.le_max' _ _ hleave_moved
    by_contra hgt
    push Not at hgt
    exact not_le_of_gt (hca_gt_u_gt ia hgt) hleave_le
  have hta_upper_zero : ∀ j' ∈ upperTail, tildeA A (cyc a) ia j' = 0 := by
    intro j' hj'
    have hj'_a : j' ∈ (cyc a).support.filter (fun j ↦ ju < j) := (hupper_eq a).symm ▸ hj'
    simp only [Finset.mem_filter, ColumnBase.mem_support_iff, Set.mem_range] at hj'_a
    obtain ⟨⟨r, rfl⟩, hgt⟩ := hj'_a
    have hur : u < r := by
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (le_of_lt (hca_le_u_lt r hle)) hgt
    have hne : ia ≠ r := ne_of_lt (lt_of_le_of_lt hia_le_u hur)
    rw [tildeA_apply_base]
    simp only [hne, ↓reduceIte]
  obtain ⟨hr_b, hc_b, hnext_b⟩ := step_eq_next_iff.mp (hstep b_idx)
  let ib : Fin m := pivotRow A b (cyc b_idx) hr_b
  have hib_eq_u : ib = u := by
    have hnot : ju ∉ (cyc (b_idx + 1)).support := hjb_out
    rw [hnext_b, exchangeColumnBase_support, Finset.mem_insert, Finset.mem_erase] at hnot
    push Not at hnot
    have heq : ju = (cyc b_idx).toEmb ib := by
      by_contra hne
      exact hnot.2 hne hjb_in
    apply (cyc b_idx).toEmb.injective
    rw [hcb_u, heq]
  let xb : Fin n → K := basicSolution A b (cyc b_idx)
  have hmul : (tildeA A (cyc a) *ᵥ xb) ia = tildeB A b (cyc a) ia :=
    congr_fun ((mulVec_eq_iff_tildeA_mulVec_eq A b (cyc a) xb).1
      (mulVec_basicSolution A b (cyc b_idx))) ia
  have hrow_eq : ∑ j' : Fin n, tildeA A (cyc a) ia j' * xb j' = tildeB A b (cyc a) ia := hmul
  have hterm_lt : ∀ j' : Fin n, j' < ju → 0 ≤ tildeA A (cyc a) ia j' * xb j' := by
    intro j' hj'
    have ha_nonneg : 0 ≤ tildeA A (cyc a) ia j' := by
      apply tildeA_nonneg_of_lt_pivotCol hc_a
      change j' < ja
      rw [hja_eq]
      exact hj'
    have hxb_nonneg : 0 ≤ xb j' := by
      dsimp only [xb]
      by_cases hmem : j' ∈ Set.range (cyc b_idx).toEmb
      · obtain ⟨r, rfl⟩ := hmem
        rw [basicSolution_apply_base]
        have hru : r < u := by
          rw [← (cyc b_idx).toEmb.lt_iff_lt, hcb_u]
          exact hj'
        apply tildeB_nonneg_of_lt_pivotRow hr_b
        change r < ib
        rw [hib_eq_u]
        exact hru
      · rw [basicSolution_apply_of_notMem_range A b (cyc b_idx) hmem]
    exact mul_nonneg ha_nonneg hxb_nonneg
  have hterm_ju : 0 < tildeA A (cyc a) ia ju * xb ju := by
    have ha_neg : tildeA A (cyc a) ia ju < 0 := hja_eq ▸ pivotCol_tildeA_neg A (cyc a) ia hc_a
    have hxb_neg : xb ju < 0 := by
      dsimp only [xb]
      rw [← hcb_u, basicSolution_apply_base]
      exact hib_eq_u ▸ pivotRow_tildeB_neg A b (cyc b_idx) hr_b
    exact mul_pos_of_neg_of_neg ha_neg hxb_neg
  have hterm_gt : ∀ j' : Fin n, ju < j' → tildeA A (cyc a) ia j' * xb j' = 0 := by
    intro j' hj'
    by_cases hup : j' ∈ upperTail
    · rw [hta_upper_zero j' hup, zero_mul]
    · have hnot_b : j' ∉ Set.range (cyc b_idx).toEmb := by
        rw [← ColumnBase.mem_support_iff]
        intro hmem
        apply hup
        rw [← hupper_eq b_idx]
        exact Finset.mem_filter.2 ⟨hmem, hj'⟩
      dsimp only [xb]
      rw [basicSolution_apply_of_notMem_range A b (cyc b_idx) hnot_b, mul_zero]
  have hsum_pos : 0 < ∑ j' : Fin n, tildeA A (cyc a) ia j' * xb j' := by
    have hsplit : ∑ j' : Fin n, tildeA A (cyc a) ia j' * xb j' =
        (∑ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ j' < ju),
          tildeA A (cyc a) ia j' * xb j') +
        tildeA A (cyc a) ia ju * xb ju +
        (∑ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ ju < j'),
          tildeA A (cyc a) ia j' * xb j') := by
      have h1 : ∑ j' : Fin n, tildeA A (cyc a) ia j' * xb j' =
          (∑ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ j' ≤ ju),
            tildeA A (cyc a) ia j' * xb j') +
          (∑ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ ju < j'),
            tildeA A (cyc a) ia j' * xb j') := by
        simpa [not_le] using
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j' : Fin n ↦ j' ≤ ju)
            (fun j' ↦ tildeA A (cyc a) ia j' * xb j')).symm
      have h2 : ∑ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ j' ≤ ju),
          tildeA A (cyc a) ia j' * xb j' =
          (∑ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ j' < ju),
            tildeA A (cyc a) ia j' * xb j') +
          tildeA A (cyc a) ia ju * xb ju := by
        have hfeq : Finset.univ.filter (fun j' : Fin n ↦ j' ≤ ju) =
            insert ju (Finset.univ.filter (fun j' : Fin n ↦ j' < ju)) := by
          ext j'
          simp [le_iff_lt_or_eq, or_comm]
        rw [hfeq, Finset.sum_insert (by simp), add_comm]
      rw [h1, h2]
    rw [hsplit]
    have hs1 : 0 ≤ ∑ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ j' < ju),
        tildeA A (cyc a) ia j' * xb j' :=
      Finset.sum_nonneg (fun j' hj' ↦ hterm_lt j' (Finset.mem_filter.1 hj').2)
    have hs3 : ∑ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ ju < j'),
        tildeA A (cyc a) ia j' * xb j' = 0 :=
      Finset.sum_eq_zero (fun j' hj' ↦ hterm_gt j' (Finset.mem_filter.1 hj').2)
    linarith
  have htb_neg : tildeB A b (cyc a) ia < 0 := pivotRow_tildeB_neg A b (cyc a) hr_a
  linarith

end CycleAnalysis

/-! ### Main Termination Theorem (Theorem 1) -/

section MainTheorem

variable {m n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Theorem 1 of Grothmann (`arXiv:1905.09636v1`, lines 129–133): starting from any column base
`J₀`, Grothmann's Phase-I Simplex algorithm terminates in at most `Fintype.card (ColumnBase A)`
steps either with a basic feasible solution (`IsPrimalFeasible A b x`) or with a
failure of Step 2 certifying that no primal feasible solution exists. -/
theorem grothmann_phase1_terminates (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (J₀ : ColumnBase A) :
    ∃ k ≤ Fintype.card (ColumnBase A),
      (∃ x : Fin n → K, runSteps A b J₀ k = .feasible x ∧
        IsPrimalFeasible A b x) ∨
      (runSteps A b J₀ k = .infeasible ∧
        ¬ ∃ x : Fin n → K, IsPrimalFeasible A b x) := by
  by_contra hnot
  push Not at hnot
  have hnext : ∀ k ≤ Fintype.card (ColumnBase A), ∃ J', runSteps A b J₀ k = .next J' := by
    intro k hk
    obtain ⟨h1, h2⟩ := hnot k hk
    cases hres : runSteps A b J₀ k with
    | feasible x =>
      exact False.elim (h1 x hres (runSteps_feasible_isPrimalFeasible hres))
    | infeasible =>
      exact False.elim (runSteps_infeasible_not_exists_isPrimalFeasible hres (h2 hres))
    | next J' => exact ⟨J', rfl⟩
  choose seq_succ hseq_succ using fun k : Fin (Fintype.card (ColumnBase A)) ↦
    hnext k.val (Nat.le_of_lt k.isLt)
  let states : Fin (Fintype.card (ColumnBase A) + 1) → ColumnBase A
    | ⟨0, _⟩ => J₀
    | ⟨t + 1, ht⟩ => seq_succ ⟨t, Nat.lt_of_succ_lt_succ ht⟩
  have hcard_lt :
      Fintype.card (ColumnBase A) < Fintype.card (Fin (Fintype.card (ColumnBase A) + 1)) := by
    simp
  have hnot_inj : ¬ Function.Injective states :=
    Fintype.not_injective_of_card_lt states hcard_lt
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨p, q, hpq_eq, hpq_ne⟩ := hnot_inj
  have hstep_states : ∀ t : ℕ, (ht : t < Fintype.card (ColumnBase A)) →
      step A b (states ⟨t, Nat.lt_succ_of_lt ht⟩) =
        .next (states ⟨t + 1, Nat.succ_lt_succ ht⟩) := by
    intro t ht
    cases t with
    | zero =>
      change step A b J₀ = .next (seq_succ ⟨0, ht⟩)
      have h0 := hseq_succ ⟨0, ht⟩
      simpa [runSteps_zero] using h0
    | succ r =>
      have hr : r + 1 < Fintype.card (ColumnBase A) := ht
      have hr0 : 0 < Fintype.card (ColumnBase A) := by omega
      have h0 : step A b J₀ = .next (seq_succ ⟨0, hr0⟩) := by
        have h0' := hseq_succ ⟨0, hr0⟩
        simpa [runSteps_zero] using h0'
      have hrun_step : ∀ d : ℕ, (hd : d + 1 < Fintype.card (ColumnBase A)) →
          runSteps A b J₀ (d + 1) = runSteps A b (seq_succ ⟨0, hr0⟩) d := by
        intro d _
        simp only [runSteps_succ, h0]
      have hchain : ∀ d : ℕ, (hd : d + 1 < Fintype.card (ColumnBase A)) →
          step A b (seq_succ ⟨d, Nat.lt_of_succ_lt hd⟩) = .next (seq_succ ⟨d + 1, hd⟩) := by
        intro d hd
        induction d with
        | zero =>
          have h1 := hseq_succ ⟨1, hd⟩
          rw [hrun_step 0 hd] at h1
          simpa [runSteps_zero] using h1
        | succ d _ =>
          have hd1 := hseq_succ ⟨d + 1, Nat.lt_of_succ_lt hd⟩
          have hd2 := hseq_succ ⟨d + 2, hd⟩
          rw [hrun_step d (Nat.lt_of_succ_lt hd)] at hd1
          rw [hrun_step (d + 1) hd] at hd2
          suffices H : ∀ s : ℕ, ∀ J : ColumnBase A,
              runSteps A b J s = .next (seq_succ ⟨d + 1, Nat.lt_of_succ_lt hd⟩) →
              runSteps A b J (s + 1) = .next (seq_succ ⟨d + 2, hd⟩) →
              step A b (seq_succ ⟨d + 1, Nat.lt_of_succ_lt hd⟩) = .next (seq_succ ⟨d + 2, hd⟩) from
            H d _ hd1 hd2
          intro s
          induction s with
          | zero =>
            intro J hs1 hs2
            simp only [runSteps_zero, runSteps_succ] at hs1 hs2
            rw [hs1] at hs2
            exact hs2
          | succ s ihs =>
            intro J hs1 hs2
            rw [runSteps_succ] at hs1 hs2
            cases hs : step A b J with
            | feasible x => rw [hs] at hs1; cases hs1
            | infeasible => rw [hs] at hs1; cases hs1
            | next J' =>
              rw [hs] at hs1 hs2
              exact ihs J' hs1 hs2
      exact hchain r hr
  have hlt_or_gt : p.val < q.val ∨ q.val < p.val :=
    Nat.lt_or_gt_of_ne (fun h ↦ hpq_ne (Fin.ext h))
  obtain ⟨t₀, ht₀, t₁, ht₁, ht_lt, hst_eq⟩ :
      ∃ (t₀ : ℕ) (ht₀ : t₀ < Fintype.card (ColumnBase A) + 1)
        (t₁ : ℕ) (ht₁ : t₁ < Fintype.card (ColumnBase A) + 1),
        t₀ < t₁ ∧ states ⟨t₀, ht₀⟩ = states ⟨t₁, ht₁⟩ := by
    rcases hlt_or_gt with hlt | hgt
    · exact ⟨p.val, p.isLt, q.val, q.isLt, hlt, hpq_eq⟩
    · exact ⟨q.val, q.isLt, p.val, p.isLt, hgt, hpq_eq.symm⟩
  let period : ℕ := t₁ - t₀
  have hperiod_pos : 0 < period := Nat.sub_pos_of_lt ht_lt
  have ht₀_add : t₀ + period = t₁ := Nat.add_sub_of_le (le_of_lt ht_lt)
  let cyc : ℕ → ColumnBase A := fun r ↦ states ⟨t₀ + r % period, by
    have hmod : r % period < period := Nat.mod_lt r hperiod_pos
    omega⟩
  have hcyc_per : ∀ r : ℕ, cyc (r + period) = cyc r := by
    intro r
    simp [cyc, Nat.add_mod_right]
  have hcyc_step : ∀ r : ℕ, step A b (cyc r) = .next (cyc (r + 1)) := by
    intro r
    have hmod : r % period < period := Nat.mod_lt r hperiod_pos
    by_cases hwrap : r % period + 1 < period
    · have hmod_succ : (r + 1) % period = r % period + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < period), Nat.mod_eq_of_lt hwrap]
      have hlt_card : t₀ + r % period < Fintype.card (ColumnBase A) := by omega
      have hs := hstep_states (t₀ + r % period) hlt_card
      have hleft : states ⟨t₀ + r % period, Nat.lt_succ_of_lt hlt_card⟩ = cyc r := rfl
      have hright : states ⟨t₀ + r % period + 1, Nat.succ_lt_succ hlt_card⟩ = cyc (r + 1) := by
        simp only [cyc, hmod_succ, Nat.add_assoc]
      rw [← hleft, ← hright]
      exact hs
    · have heq_last : r % period + 1 = period := by omega
      have hmod_succ : (r + 1) % period = 0 := by
        rw [Nat.add_mod, Nat.add_mod_mod, heq_last, Nat.mod_self]
      have hlt_card : t₀ + r % period < Fintype.card (ColumnBase A) := by omega
      have hs := hstep_states (t₀ + r % period) hlt_card
      have hleft : states ⟨t₀ + r % period, Nat.lt_succ_of_lt hlt_card⟩ = cyc r := rfl
      have hright : states ⟨t₀ + r % period + 1, Nat.succ_lt_succ hlt_card⟩ = cyc (r + 1) := by
        have hidx :
            (⟨t₀ + r % period + 1, Nat.succ_lt_succ hlt_card⟩ :
              Fin (Fintype.card (ColumnBase A) + 1)) = ⟨t₁, ht₁⟩ :=
          Fin.ext (by change t₀ + r % period + 1 = t₁; omega)
        have hst1 : states ⟨t₀ + r % period + 1, Nat.succ_lt_succ hlt_card⟩ = states ⟨t₁, ht₁⟩ :=
          congrArg states hidx
        rw [hst1, ← hst_eq]
        simp [cyc, hmod_succ]
      rw [← hleft, ← hright]
      exact hs
  exact no_periodic_step_cycle hperiod_pos hcyc_per hcyc_step

/-- Corollary combining full row rank `A.rank = m` (Section 1) with Theorem 1: whenever
`A.rank = m`, there exists a column base `J₀` and `k ≤ Fintype.card (ColumnBase A)` steps
from which Grothmann's algorithm terminates with a basic feasible solution or an infeasibility
certificate. -/
theorem grothmann_phase1_of_rank_eq (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (hrank : A.rank = m) :
    ∃ (J₀ : ColumnBase A) (k : ℕ), k ≤ Fintype.card (ColumnBase A) ∧
      ((∃ x : Fin n → K, runSteps A b J₀ k = .feasible x ∧
        IsPrimalFeasible A b x) ∨
       (runSteps A b J₀ k = .infeasible ∧
        ¬ ∃ x : Fin n → K, IsPrimalFeasible A b x)) := by
  obtain ⟨J₀⟩ := exists_columnBase_of_rank_eq A hrank
  obtain ⟨k, hk, hres⟩ := grothmann_phase1_terminates A b J₀
  exact ⟨J₀, k, hk, hres⟩

end MainTheorem

end Papers.arxiv_1905_09636
