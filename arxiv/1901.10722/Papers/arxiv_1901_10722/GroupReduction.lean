module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitsuru Funakoshi, Yuto Nakashima, Shunsuke
   Inenaga, Hideo Bannai, Masayuki Takeda, "Computing longest palindromic substring after
   single-character or block-wise edits", arXiv:1901.10722, https://arxiv.org/abs/1901.10722.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_10722.BatchedExtension

/-!
# Group Reduction (Lemma 5), Unnumbered Sub-lemma, and Observation 2

This module formalizes the group-reduction machinery of Section 3.2 of Funakoshi, Nakashima,
Inenaga, Bannai, and Takeda (`arXiv:1901.10722`, `main.tex:505-664`):

- **Type-2 characterization**: `isType2_iff_diff_le_lcp_groupW`, showing group $r$ is of type-2
  iff $d_r \le \lcp(W_r, Z)$ (equivalently $(u_r v_r)^R \preceq Z$).
- **Unnumbered Sub-lemma** (`main.tex:603-605`): `groupBeta_eq_groupAlpha_succ`, proving
  $\beta_r = \alpha_{r+1}$ whenever group $r + 1$ is of type-1 (in particular for all
  $k < r < m - 1$).
- **Lemma 5** (`lem:group_relationship`, `main.tex:531-534`): `group_relationship`, proving that
  at least one maximal palindrome in $G_m \cup G_{m-1} \cup G'_k$ achieves the maximum extension
  length in $T[1..i] Z$ over all maximal palindromes ending at $i$.
- **Observation 2** (`obs:relationship_between_longestLCE_and_G_k`, `main.tex:652-664`):
  `isType2_iff_prefix_and_le_lcp` and `maxType2Idx_eq_of_argmax_groupW`.
-/

public section

namespace Papers.arxiv_1901_10722

open Cslib.Algorithms.Lean.KMP

private theorem getElem_idx_eq'' {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i]'hi = l[j]'(h ▸ hi) := by
  subst h; rfl

private theorem not_mem_between_adj'' {S : List ℕ} (hinc : S.Pairwise (· < ·))
    {j x : ℕ} (hj : j + 1 < S.length) (hx : x ∈ S) :
    ¬ (S[j]'(by omega) < x ∧ x < S[j + 1]'hj) := by
  rintro ⟨h1, h2⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hpw := List.pairwise_iff_getElem.mp hinc
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · have := hpw k j hk (by omega) hkj; omega
  · omega
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with rfl | hj1k
    · have heq : S[j.succ]'hk = S[j + 1]'hj := getElem_idx_eq'' (Nat.succ_eq_add_one j) hk
      omega
    · have := hpw (j + 1) k hj hk hj1k; omega

private theorem palGroups_last_mono {α : Type*} [DecidableEq α] (T : List α) (i : ℕ)
    {a b : ℕ} (hb : b < (palGroups T i).length) (hab : a ≤ b) :
    ((palGroups T i)[a]'(by omega)).last ≤ ((palGroups T i)[b]'hb).last := by
  have hne : palGroups T i ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hadj := (palGroups_head_and_adj T i hne).2.2
  induction b with
  | zero =>
    cases a with
    | zero => exact le_rfl
    | succ _ => omega
  | succ b' ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have h2 := (hadj b' hb).2.1
      have h3 : ((palGroups T i)[b' + 1]'hb).start ≤ ((palGroups T i)[b' + 1]'hb).last := by
        rw [PalGroup.last_eq]; exact Nat.le_add_right _ _
      omega

private theorem palGroups_diff_mono {α : Type*} [DecidableEq α] (T : List α) (i : ℕ)
    {a b : ℕ} (hb : b < (palGroups T i).length) (hab : a ≤ b) :
    ((palGroups T i)[a]'(by omega)).diff ≤ ((palGroups T i)[b]'hb).diff := by
  have hstrict := (palGroups_diff_strict_and_fib T i).1
  induction b with
  | zero =>
    cases a with
    | zero => exact le_rfl
    | succ _ => omega
  | succ b' ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (hstrict b' hb))

/-! ## Prefix structure of $W_r$, Type-2 characterization, and Unnumbered Sub-lemma -/

/-- Exact relation `groupW (T.take i) (palGroups T i) r = w_r ++ (Y.take (i - G_r.start)).reverse`
and `w_r = (u_r ++ v_r).reverse` for every `1 ≤ r < (palGroups T i).length`. -/
private theorem groupW_eq_append_start {α : Type*} [DecidableEq α] (T : List α) (i : ℕ)
    (hi : i ≤ T.length) (r : ℕ) (hr0 : 0 < r) (hr : r < (palGroups T i).length) :
    let Y := T.take i
    let G := (palGroups T i)[r]'hr
    ∃ u v : List α,
      u.Palindrome ∧ v.Palindrome ∧
      (u ++ v).length = G.diff ∧
      0 < G.diff ∧
      G.last ≤ i ∧
      groupW Y (palGroups T i) r = (u ++ v).reverse ++ (Y.take (i - G.start)).reverse ∧
      (2 ≤ G.count → ∃ R : List α, (Y.take (i - G.start)).reverse = (u ++ v).reverse ++ R) := by
  dsimp only
  have hne : palGroups T i ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hG_cnt : 1 ≤ ((palGroups T i)[r]'hr).count :=
    palGroups_count_pos T i _ (List.getElem_mem hr)
  have hd_pos : 0 < ((palGroups T i)[r]'hr).diff := palGroups_diff_pos_of_pos T i r hr0 hr
  have hadj_r : ((palGroups T i)[r]'hr).diff =
      ((palGroups T i)[r]'hr).start - ((palGroups T i)[r - 1]'(by omega)).last ∧
      ((palGroups T i)[r - 1]'(by omega)).last < ((palGroups T i)[r]'hr).start := by
    have h := (palGroups_head_and_adj T i hne).2.2 (r - 1) (by omega)
    have hgr : (palGroups T i)[r - 1 + 1]'(by omega) = (palGroups T i)[r]'hr :=
      getElem_idx_eq'' (by omega) _
    rw [hgr] at h; exact ⟨h.1, h.2.1⟩
  have hfact := palGroup_uv_factorization T i r hr0 hr
  dsimp only at hfact
  obtain ⟨u, v, hu_pal, hv_pal, _, huv_len, hp_cases, _, hGj⟩ := hfact
  have hlast_mem : IsMaxPalEnd T i ((palGroups T i)[r]'hr).last :=
    mem_maxPalEnd_iff.mp (mem_maxPalEnd_of_mem_palGroup hr (PalGroup.last_mem_elems hG_cnt))
  have hstart_le : ((palGroups T i)[r]'hr).start ≤ ((palGroups T i)[r]'hr).last := by
    rw [PalGroup.last_eq]; exact Nat.le_add_right _ _
  have hlast_le_Y : ((palGroups T i)[r]'hr).last ≤ (T.take i).length := by
    rw [List.length_take_of_le hi]; exact hlast_mem.2.1
  have hW_eq : groupW (T.take i) (palGroups T i) r =
      (u ++ v).reverse ++ ((T.take i).take (i - ((palGroups T i)[r]'hr).start)).reverse := by
    rw [groupW_of_pos _ _ hr0, List.length_take_of_le hi]
    have hget : (palGroups T i).getD (r - 1) ⟨0, 0, 0⟩ = (palGroups T i)[r - 1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hget]
    have hLprev_lt : ((palGroups T i)[r - 1]'(by omega)).last < ((palGroups T i)[r]'hr).start :=
      hadj_r.2
    have hstart_le_i : ((palGroups T i)[r]'hr).start ≤ i := le_trans hstart_le hlast_mem.2.1
    have hsplit : (T.take i).take (i - ((palGroups T i)[r - 1]'(by omega)).last) =
        (T.take i).take (i - ((palGroups T i)[r]'hr).start) ++
          T.extract (i - ((palGroups T i)[r]'hr).start)
            (i - ((palGroups T i)[r - 1]'(by omega)).last) := by
      apply List.ext_getElem?
      intro k
      have hlen1 : ((T.take i).take (i - ((palGroups T i)[r]'hr).start)).length =
          i - ((palGroups T i)[r]'hr).start := by
        rw [List.length_take, List.length_take_of_le hi]; omega
      have hlen2 : (T.extract (i - ((palGroups T i)[r]'hr).start)
          (i - ((palGroups T i)[r - 1]'(by omega)).last)).length =
          ((palGroups T i)[r]'hr).diff := by
        simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
      by_cases hk1 : k < i - ((palGroups T i)[r]'hr).start
      · rw [List.getElem?_take_of_lt (by omega), List.getElem?_append_left (by omega),
          List.getElem?_take_of_lt hk1]
      · by_cases hk2 : k < i - ((palGroups T i)[r - 1]'(by omega)).last
        · rw [List.getElem?_take_of_lt hk2, List.getElem?_take_of_lt (by omega),
            List.getElem?_append_right (by omega), hlen1]
          simp only [List.extract_eq_take_drop]
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          congr 1; omega
        · rw [List.getElem?_eq_none (by rw [List.length_take, List.length_take_of_le hi]; omega),
            List.getElem?_eq_none (by rw [List.length_append, hlen1, hlen2]; omega)]
    have hextr : T.extract (i - ((palGroups T i)[r]'hr).start)
        (i - ((palGroups T i)[r - 1]'(by omega)).last) = u ++ v := by
      have h1 : T.extract (i - ((palGroups T i)[r]'hr).start)
          (i - ((palGroups T i)[r - 1]'(by omega)).last) =
          (T.extract (i - ((palGroups T i)[r]'hr).start) i).take ((palGroups T i)[r]'hr).diff := by
        simp only [List.extract_eq_take_drop, List.take_take]
        congr 1; omega
      rw [h1]
      have hG0 := (hGj 0 (by omega)).2
      rw [PalGroup.elem_zero, Nat.add_zero] at hG0
      rw [hG0]
      have hp1 : 1 ≤ (((palGroups T i)[r]'hr).start - 1) / ((palGroups T i)[r]'hr).diff := by omega
      have hrep_split : ∀ p, 1 ≤ p →
          ((List.replicate p (u ++ v)).flatten ++ u).take ((palGroups T i)[r]'hr).diff =
            u ++ v := by
        intro p hp
        cases p with
        | zero => omega
        | succ p' =>
          rw [List.replicate_succ, List.flatten_cons, List.append_assoc, List.take_left' huv_len]
      exact hrep_split _ hp1
    rw [hsplit, hextr, List.reverse_append]
  refine ⟨u, v, hu_pal, hv_pal, huv_len, hd_pos, hlast_mem.2.1, hW_eq, ?_⟩
  intro h2
  have hrep_last : (T.take i).extract ((T.take i).length - ((palGroups T i)[r]'hr).last)
      (T.take i).length =
      (List.replicate (((((palGroups T i)[r]'hr).start - 1) / ((palGroups T i)[r]'hr).diff) +
        ((palGroups T i)[r]'hr).count - 1) (u ++ v)).flatten ++ u := by
    rw [extract_take_end_eq T hi]
    have hL := (hGj (((palGroups T i)[r]'hr).count - 1) (by omega)).2
    rw [PalGroup.elem_last] at hL
    rw [hL, show (((palGroups T i)[r]'hr).start - 1) / ((palGroups T i)[r]'hr).diff +
      (((palGroups T i)[r]'hr).count - 1) =
      (((palGroups T i)[r]'hr).start - 1) / ((palGroups T i)[r]'hr).diff +
        ((palGroups T i)[r]'hr).count - 1 by omega]
  have h0 := take_reverse_eq_replicate_append hG_cnt huv_len hlast_le_Y hrep_last
    (j := 0) (by omega)
  rw [PalGroup.elem_zero, Nat.sub_zero, List.length_take_of_le hi] at h0
  rw [show ((palGroups T i)[r]'hr).count - 1 = (((palGroups T i)[r]'hr).count - 2) + 1 by omega,
    List.replicate_succ, List.flatten_cons, List.append_assoc] at h0
  exact ⟨(List.replicate (((palGroups T i)[r]'hr).count - 2) (u ++ v).reverse).flatten ++
    ((T.take i).take (i - ((palGroups T i)[r]'hr).last)).reverse, h0⟩

/-- Type-2 characterization: for every group `r < (palGroups T i).length`, group `r` is of type-2
iff `d_r ≤ lcp(W_r, Z)` (equivalently `(u_r ++ v_r).reverse <+: Z` for `r ≥ 1`). -/
theorem isType2_iff_diff_le_lcp_groupW {α : Type*} [DecidableEq α] (T : List α) (i : ℕ)
    (hi : i ≤ T.length) (Z : List α) (r : ℕ) (hr : r < (palGroups T i).length) :
    IsType2 (T.take i) Z (palGroups T i) r ↔
      ((palGroups T i)[r]'hr).diff ≤ List.lcpLen (groupW (T.take i) (palGroups T i) r) Z := by
  have hget : (palGroups T i).getD r ⟨0, 0, 0⟩ = (palGroups T i)[r]'hr := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  by_cases hr0 : r = 0
  · subst hr0
    have hne : palGroups T i ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨h0d, _, _⟩ := palGroups_head_and_adj T i hne
    have hd0 : ((palGroups T i)[0]'hr).diff = 0 := by rwa [← List.head_eq_getElem_zero]
    change ((palGroups T i).getD 0 ⟨0, 0, 0⟩).diff ≤ groupAlpha (T.take i) Z (palGroups T i) 0 ↔ _
    rw [hget, hd0]; simp
  · obtain ⟨u, v, _, _, huv_len, _, _, hW_eq, hStart2⟩ :=
      groupW_eq_append_start T i hi r (by omega) hr
    have hpref_iff : ∀ (R : List α),
        ((palGroups T i)[r]'hr).diff ≤ List.lcpLen ((u ++ v).reverse ++ R) Z ↔
          (u ++ v).reverse <+: Z := by
      intro R
      rw [← huv_len, ← List.length_reverse (as := u ++ v), List.length_le_lcpLen_append_iff]
    change ((palGroups T i).getD r ⟨0, 0, 0⟩).diff ≤ groupAlpha (T.take i) Z (palGroups T i) r ↔ _
    rw [hget]
    by_cases h2 : 2 ≤ ((palGroups T i)[r]'hr).count
    · rw [groupAlpha_of_ge_two (T.take i) Z (palGroups T i) (by rw [hget]; exact h2), hget,
        extLcp_eq, List.length_take_of_le hi]
      obtain ⟨R, hR⟩ := hStart2 h2
      rw [hR, hW_eq, hpref_iff, hpref_iff]
    · rw [groupAlpha_of_lt_two (T.take i) Z (palGroups T i) (by rw [hget]; omega)]

/-- **Unnumbered Sub-lemma** (`main.tex:603-605`): whenever group `r + 1` is of type-1
(in particular for all `k < r` with `r + 1 < m`), we have $\beta_r = \alpha_{r+1}$. -/
theorem groupBeta_eq_groupAlpha_succ {α : Type*} [DecidableEq α] (T : List α) (i : ℕ)
    (hi : i ≤ T.length) (Z : List α) (r : ℕ) (hr : r + 1 < (palGroups T i).length)
    (ht1 : IsType1 (T.take i) Z (palGroups T i) (r + 1)) :
    groupBeta (T.take i) Z (palGroups T i) r = groupAlpha (T.take i) Z (palGroups T i) (r + 1) := by
  have hget1 : (palGroups T i).getD (r + 1) ⟨0, 0, 0⟩ = (palGroups T i)[r + 1]'hr := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  have hβ_eq : groupBeta (T.take i) Z (palGroups T i) r =
      List.lcpLen (groupW (T.take i) (palGroups T i) (r + 1)) Z := by
    rw [groupBeta_eq, extLcp_eq, groupW_of_pos (T.take i) (palGroups T i) (by omega),
      Nat.add_sub_cancel]
  by_cases h2 : 2 ≤ ((palGroups T i)[r + 1]'hr).count
  · rw [hβ_eq, groupAlpha_of_ge_two (T.take i) Z (palGroups T i) (by rw [hget1]; exact h2), hget1,
      extLcp_eq, List.length_take_of_le hi]
    obtain ⟨u, v, _, _, huv_len, hd_pos, _, hW_eq, hStart2⟩ :=
      groupW_eq_append_start T i hi (r + 1) (by omega) hr
    obtain ⟨R, hR⟩ := hStart2 h2
    set w := (u ++ v).reverse
    have hw_len : w.length = ((palGroups T i)[r + 1]'hr).diff := by
      dsimp only [w]; rw [List.length_reverse, huv_len]
    have hw_pos : 0 < w.length := by omega
    have hpZ_lt : lcpPer w Z < w.length := by
      by_contra hge
      obtain ⟨hlZ, hmZ, _⟩ := lcpPer_spec w Z
      have hpref : w <+: Z := by
        rw [List.prefix_iff_eq_take]
        apply List.ext_getElem?
        intro t
        by_cases ht : t < w.length
        · rw [List.getElem?_take_of_lt ht, hmZ t (by omega), Nat.mod_eq_of_lt ht]
        · rw [List.getElem?_eq_none (by omega),
            List.getElem?_eq_none (by rw [List.length_take]; omega)]
      have ht2 : IsType2 (T.take i) Z (palGroups T i) (r + 1) := by
        rw [isType2_iff_diff_le_lcp_groupW T i hi Z (r + 1) hr, hW_eq, ← hw_len]
        exact List.length_le_lcpLen_append_iff.mpr hpref
      change groupAlpha (T.take i) Z (palGroups T i) (r + 1) <
        ((palGroups T i).getD (r + 1) ⟨0, 0, 0⟩).diff at ht1
      change ((palGroups T i).getD (r + 1) ⟨0, 0, 0⟩).diff ≤
        groupAlpha (T.take i) Z (palGroups T i) (r + 1) at ht2
      omega
    have hper1 : w.length ≤ lcpPer w (w ++ R) := by
      have h1 := lcpPer_replicate_append (w := w) (R := R) hw_pos 1
      simp only [List.replicate_one, List.flatten_singleton, Nat.one_mul] at h1
      omega
    have hper2 : w.length ≤ lcpPer w (w ++ (w ++ R)) := by
      have h1 := lcpPer_replicate_append (w := w) (R := w ++ R) hw_pos 1
      simp only [List.replicate_one, List.flatten_singleton, Nat.one_mul] at h1
      omega
    rw [hW_eq, hR]
    have hL1 := (lcpLen_ultrametric (w := w) (A := w ++ (w ++ R)) (Z := Z)).2 (by omega)
    have hL2 := (lcpLen_ultrametric (w := w) (A := w ++ R) (Z := Z)).2 (by omega)
    rw [hL1, hL2]; omega
  · rw [hβ_eq, groupAlpha_of_lt_two (T.take i) Z (palGroups T i) (by rw [hget1]; omega)]

/-! ## Lemma 5 (`lem:group_relationship`, `main.tex:531-534`) -/

/-- Claim 1 of Lemma 5: for every group `r < k` (`k = maxType2Idx`), every palindrome `s ∈ G_r`
has `extLen Y Z s ≤ extLen Y Z s'` for some `s' ∈ (extendedGroup G_k).elems`. -/
private theorem claim1_le_extendedGroup {α : Type*} [DecidableEq α] (T : List α) (i : ℕ)
    (hi : i ≤ T.length) (Z : List α) {k : ℕ} (hk : k < (palGroups T i).length)
    (hk2 : IsType2 (T.take i) Z (palGroups T i) k) {r : ℕ} (hrk : r < k)
    {s : ℕ} (hs : s ∈ ((palGroups T i)[r]'(by omega)).elems) :
    ∃ s' ∈ (extendedGroup ((palGroups T i)[k]'hk)).elems,
      extLen (T.take i) Z s ≤ extLen (T.take i) Z s' := by
  have hinc := pairwise_lt_maxPalEnd T i
  have hne : palGroups T i ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hadj := (palGroups_head_and_adj T i hne).2.2
  by_cases hmem_ext : s ∈ (extendedGroup ((palGroups T i)[k]'hk)).elems
  · exact ⟨s, hmem_ext, le_rfl⟩
  have hk_pos : 0 < k := by omega
  obtain ⟨u, v, _, _, huv_len, hd_pos, _, hW_eq, _⟩ :=
    groupW_eq_append_start T i hi k hk_pos hk
  have hfact := palGroup_uv_factorization T i k hk_pos hk
  dsimp only at hfact
  have hGk_cnt : 1 ≤ ((palGroups T i)[k]'hk).count :=
    palGroups_count_pos T i _ (List.getElem_mem hk)
  have hLprev_eq : ((palGroups T i)[k - 1]'(by omega)).last + ((palGroups T i)[k]'hk).diff =
      ((palGroups T i)[k]'hk).start := by
    have h := hadj (k - 1) (by omega)
    have hgr : (palGroups T i)[k - 1 + 1]'(by omega) = (palGroups T i)[k]'hk :=
      getElem_idx_eq'' (by omega) _
    rw [hgr] at h; omega
  have hs_mem : IsMaxPalEnd T i s :=
    mem_maxPalEnd_iff.mp (mem_maxPalEnd_of_mem_palGroup (by omega) hs)
  have hs_le_Lprev : s ≤ ((palGroups T i)[k - 1]'(by omega)).last := by
    obtain ⟨j, hj, rfl⟩ := (PalGroup.mem_elems_iff _ s).mp hs
    have hle_r : ((palGroups T i)[r]'(by omega)).elem j ≤ ((palGroups T i)[r]'(by omega)).last := by
      rw [PalGroup.elem_eq, PalGroup.last_eq]
      have := Nat.mul_le_mul_right ((palGroups T i)[r]'(by omega)).diff
        (show j ≤ ((palGroups T i)[r]'(by omega)).count - 1 by omega)
      omega
    exact hle_r.trans (palGroups_last_mono T i (by omega) (by omega))
  have hcnt_prev : 1 ≤ ((palGroups T i)[k - 1]'(by omega)).count :=
    palGroups_count_pos T i _ (List.getElem_mem (by omega))
  have hLprev_in_S : ((palGroups T i)[k - 1]'(by omega)).last ∈ maxPalEnd T i :=
    mem_maxPalEnd_of_mem_palGroup (by omega) (PalGroup.last_mem_elems hcnt_prev)
  have hLprev_in_ext : ((palGroups T i)[k - 1]'(by omega)).last ∈
      (extendedGroup ((palGroups T i)[k]'hk)).elems := by
    rw [extendedGroup_of_diff_pos hd_pos, PalGroup.mem_elems_iff]
    have hdiv := Nat.div_add_mod (((palGroups T i)[k]'hk).start - 1) ((palGroups T i)[k]'hk).diff
    have hmod_lt := Nat.mod_lt (((palGroups T i)[k]'hk).start - 1) hd_pos
    have hLprev_pos : 1 ≤ ((palGroups T i)[k - 1]'(by omega)).last :=
      (mem_maxPalEnd_iff.mp hLprev_in_S).1
    have hp1 : 1 ≤ (((palGroups T i)[k]'hk).start - 1) / ((palGroups T i)[k]'hk).diff := by
      by_contra h0
      have hp0 : (((palGroups T i)[k]'hk).start - 1) / ((palGroups T i)[k]'hk).diff = 0 :=
        Nat.lt_one_iff.mp (Nat.not_le.mp h0)
      rw [hp0, Nat.mul_zero, Nat.zero_add] at hdiv; omega
    refine ⟨(((palGroups T i)[k]'hk).start - 1) / ((palGroups T i)[k]'hk).diff - 1,
      by dsimp only; omega, ?_⟩
    rw [PalGroup.elem_eq]; dsimp only
    have hmul1 : ((palGroups T i)[k]'hk).diff ≤
        (((palGroups T i)[k]'hk).start - 1) / ((palGroups T i)[k]'hk).diff *
          ((palGroups T i)[k]'hk).diff :=
      calc ((palGroups T i)[k]'hk).diff = 1 * ((palGroups T i)[k]'hk).diff := (Nat.one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hp1
    rw [Nat.sub_mul, Nat.one_mul]
    rw [Nat.mul_comm] at hdiv
    omega
  have hs_lt_Lprev : s < ((palGroups T i)[k - 1]'(by omega)).last := by
    rcases eq_or_lt_of_le hs_le_Lprev with rfl | hlt
    · exact absurd hLprev_in_ext hmem_ext
    · exact hlt
  have hstart_mem : IsMaxPalEnd T i ((palGroups T i)[k]'hk).start :=
    mem_maxPalEnd_iff.mp (mem_maxPalEnd_of_mem_palGroup hk (PalGroup.start_mem_elems hGk_cnt))
  have he_lt_dk : extLcp (T.take i) Z s < ((palGroups T i)[k]'hk).diff := by
    by_contra hge
    have hdk_le_e : ((palGroups T i)[k]'hk).diff ≤ extLcp (T.take i) Z s := by omega
    have hw_pref_Z : (u ++ v).reverse <+: Z := by
      have h2 := (isType2_iff_diff_le_lcp_groupW T i hi Z k hk).mp hk2
      rw [hW_eq, ← huv_len, ← List.length_reverse (as := u ++ v),
        List.length_le_lcpLen_append_iff] at h2
      exact h2
    have htake_Y : (((T.take i).take ((T.take i).length - s)).reverse).take
        ((palGroups T i)[k]'hk).diff = (u ++ v).reverse := by
      rw [extLcp_eq] at hdk_le_e
      have h1 := (List.le_lcpLen_iff.mp hdk_le_e).2.2
      rw [h1]
      have h2 := List.prefix_iff_eq_take.mp hw_pref_Z
      rw [List.length_reverse, huv_len] at h2
      exact h2.symm
    set Sk := T.extract (i - ((palGroups T i)[k]'hk).start) i
    have hSk_len : Sk.length = ((palGroups T i)[k]'hk).start := by
      have := hstart_mem.2.1; have := hstart_mem.2.2.1
      simp only [Sk, List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
    have hSk_per : IsPeriod Sk ((palGroups T i)[k]'hk).diff :=
      palGroup_isPeriod T i k hk hd_pos (PalGroup.start_mem_elems hGk_cnt)
    have hSk_take_d : Sk.take ((palGroups T i)[k]'hk).diff = u ++ v := by
      have hW_take : (groupW (T.take i) (palGroups T i) k).take ((palGroups T i)[k]'hk).diff =
          (u ++ v).reverse := by
        rw [hW_eq, List.take_left' (by rw [List.length_reverse, huv_len])]
      have hW_take2 : (groupW (T.take i) (palGroups T i) k).take ((palGroups T i)[k]'hk).diff =
          (Sk.take ((palGroups T i)[k]'hk).diff).reverse := by
        rw [groupW_of_pos _ _ hk_pos, List.length_take_of_le hi]
        have hget : (palGroups T i).getD (k - 1) ⟨0, 0, 0⟩ = (palGroups T i)[k - 1]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hget]
        apply List.ext_getElem?
        intro t
        have hsi := hstart_mem.2.1
        by_cases ht : t < ((palGroups T i)[k]'hk).diff
        · rw [List.getElem?_take_of_lt ht,
            List.getElem?_reverse (by rw [List.length_take, List.length_take_of_le hi]; omega),
            List.length_take_of_le (by rw [List.length_take_of_le hi]; omega),
            List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
            List.getElem?_reverse (by rw [List.length_take_of_le (by omega)]; exact ht),
            List.length_take_of_le (by omega), List.getElem?_take_of_lt (by omega)]
          simp only [Sk, List.extract_eq_take_drop]
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          congr 1; omega
        · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
            List.getElem?_eq_none (by rw [List.length_reverse, List.length_take]; omega)]
      have hrev_eq : (u ++ v).reverse = (Sk.take ((palGroups T i)[k]'hk).diff).reverse :=
        hW_take.symm.trans hW_take2
      exact (List.reverse_injective hrev_eq).symm
    set d := ((palGroups T i)[k]'hk).diff
    set o := ((palGroups T i)[k]'hk).start - (s + d)
    have ho_pos : 0 < o := by dsimp only [o, d]; omega
    have ho_match : ∀ t (ht : t < d), Sk[o + t]'(by dsimp only [o, d]; omega) =
        Sk[t]'(by omega) := by
      intro t ht
      have hcomp := congrArg (fun l => l[d - 1 - t]?) htake_Y
      have hsi := hstart_mem.2.1
      rw [List.length_take_of_le hi] at hcomp
      rw [List.getElem?_take_of_lt (by omega),
        List.getElem?_reverse (by rw [List.length_take, List.length_take_of_le hi]; omega),
        List.length_take_of_le (by rw [List.length_take_of_le hi]; omega),
        List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
        List.getElem?_reverse (by rw [huv_len]; omega), huv_len] at hcomp
      have hSk_t : (u ++ v)[t]? = Sk[t]? := by
        rw [← hSk_take_d, List.getElem?_take_of_lt ht]
      rw [show d - 1 - (d - 1 - t) = t by omega, hSk_t] at hcomp
      have hSk_ot : Sk[o + t]? = T[i - s - 1 - (d - 1 - t)]? := by
        simp only [Sk, List.extract_eq_take_drop]
        rw [List.getElem?_take_of_lt (by dsimp only [o, d]; omega), List.getElem?_drop]
        congr 1; dsimp only [o, d]; omega
      rw [← hSk_ot, List.getElem?_eq_getElem (by dsimp only [o, d]; omega),
        List.getElem?_eq_getElem (by omega)] at hcomp
      exact Option.some.inj hcomp
    set r0 := o % d
    have hr0_lt : r0 < d := Nat.mod_lt o hd_pos
    have hr0_pos : 0 < r0 := by
      by_contra h0
      have hr0_eq : o % d = 0 := by dsimp only [r0] at h0; omega
      apply hmem_ext
      rw [extendedGroup_of_diff_pos hd_pos, PalGroup.mem_elems_iff]
      have hdiv1 := Nat.div_add_mod (((palGroups T i)[k]'hk).start - 1) d
      have hmod1 := Nat.mod_lt (((palGroups T i)[k]'hk).start - 1) hd_pos
      have hdiv2 := Nat.div_add_mod o d
      rw [hr0_eq, Nat.add_zero] at hdiv2
      have hp1 : 1 ≤ (((palGroups T i)[k]'hk).start - 1) / d := by
        obtain ⟨_, _, _, _, _, _, hp_c, _, _⟩ := hfact; omega
      have hq_le : o / d ≤ (((palGroups T i)[k]'hk).start - 1) / d - 1 := by
        by_contra hgt
        have hmul := Nat.mul_le_mul_right d
          (show (((palGroups T i)[k]'hk).start - 1) / d ≤ o / d by omega)
        have hdiv1' : (((palGroups T i)[k]'hk).start - 1) / d * d +
            (((palGroups T i)[k]'hk).start - 1) % d = ((palGroups T i)[k]'hk).start - 1 := by
          rw [Nat.mul_comm]; exact hdiv1
        have hdiv2' : o / d * d = o := by rw [Nat.mul_comm]; exact hdiv2
        have hmod1' : (((palGroups T i)[k]'hk).start - 1) % d < d := hmod1
        have hs_pos : 1 ≤ s := hs_mem.1
        have ho_lt : o + d < ((palGroups T i)[k]'hk).start := by dsimp only [o]; omega
        omega
      refine ⟨(((palGroups T i)[k]'hk).start - 1) / d - 1 - o / d, ?_, ?_⟩
      · dsimp only
        have hlt_sub : (((palGroups T i)[k]'hk).start - 1) / d - 1 - o / d <
            (((palGroups T i)[k]'hk).start - 1) / d := by
          rw [Nat.sub_sub]
          exact Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hp1)
            (Nat.add_pos_left Nat.zero_lt_one (o / d))
        exact Nat.lt_of_lt_of_le hlt_sub (Nat.le_add_left _ _)
      rw [PalGroup.elem_eq]; dsimp only [d]
      rw [Nat.mul_comm] at hdiv1 hdiv2
      rw [Nat.sub_mul ((((palGroups T i)[k]'hk).start - 1) / d - 1) (o / d) d,
        Nat.sub_mul ((((palGroups T i)[k]'hk).start - 1) / d) 1 d, Nat.one_mul]
      have hmul1 : d ≤ (((palGroups T i)[k]'hk).start - 1) / d * d :=
        calc d = 1 * d := (Nat.one_mul d).symm
          _ ≤ _ := Nat.mul_le_mul_right d hp1
      have hmul2 : o / d * d ≤ (((palGroups T i)[k]'hk).start - 1) / d * d - d := by
        have := Nat.mul_le_mul_right d hq_le
        rw [Nat.sub_mul, Nat.one_mul] at this; exact this
      dsimp only [o, d] at hdiv1 hdiv2 hmul1 hmul2 ⊢; omega
    have hSk_mod : ∀ m (hm : m < Sk.length), Sk[m]'hm = Sk[m % d]'(
        Nat.lt_of_le_of_lt (Nat.mod_le m d) hm) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        by_cases hmd : m < d
        · exact getElem_idx_eq'' (Nat.mod_eq_of_lt hmd).symm hm
        · have hstep := hSk_per (m - d) (by omega)
          have h1 : Sk[m]'hm = Sk[m - d + d]'(by omega) := getElem_idx_eq'' (by omega) hm
          rw [h1, ← hstep, ih (m - d) (by omega) (by omega)]
          exact getElem_idx_eq'' (Nat.mod_eq_sub_mod (by omega)).symm _
    have hSk_per_r0 : IsPeriod Sk r0 := by
      intro x hx
      have hx_lt : x < Sk.length := by omega
      have h1 := hSk_mod x hx_lt
      have h2 := ho_match (x % d) (Nat.mod_lt x hd_pos)
      have hxm : x % d < d := Nat.mod_lt x hd_pos
      have ho_add_lt : o + x % d < Sk.length := by
        have : o + d ≤ ((palGroups T i)[k]'hk).start := by dsimp only [o]; omega
        omega
      have h3 := hSk_mod (o + x % d) ho_add_lt
      have h4 := hSk_mod (x + r0) hx
      have hmod_eq : (o + x % d) % d = (x + r0) % d := by
        calc (o + x % d) % d = (o % d + x % d % d) % d := Nat.add_mod o (x % d) d
          _ = (r0 + x % d) % d := by rw [Nat.mod_mod]
          _ = (x % d + r0 % d) % d := by rw [Nat.add_comm, Nat.mod_eq_of_lt hr0_lt]
          _ = (x + r0) % d := (Nat.add_mod x r0 d).symm
      exact h1.trans (h2.symm.trans (h3.trans ((getElem_idx_eq'' hmod_eq _).trans h4.symm)))
    set y := ((palGroups T i)[k]'hk).start - r0
    have hy_pal : (T.extract (i - y) i).Palindrome := by
      rw [← extract_suffix_eq T (b := y) (c := ((palGroups T i)[k]'hk).start)
        (by dsimp only [y]; omega) hstart_mem.2.1 hstart_mem.2.2.1,
        show ((palGroups T i)[k]'hk).start - y = r0 by dsimp only [y]; omega]
      exact palindrome_drop_of_isPeriod hstart_mem.2.2.2.1 hr0_pos (by rw [hSk_len]; omega)
        hSk_per_r0
    have hy_max : IsMaxPalEnd T i y := by
      refine ⟨by dsimp only [y]; omega, by have := hstart_mem.2.1; dsimp only [y]; omega,
        hi, hy_pal, ?_⟩
      by_cases hiT : i = T.length
      · exact Or.inr (Or.inl hiT)
      refine Or.inr (Or.inr ?_)
      have hmax_s : T[i - s - 1]? ≠ T[i]? := by
        rcases hs_mem.2.2.2.2 with h1 | h2 | h3
        · have := hstart_mem.2.1; omega
        · exact absurd h2 hiT
        · exact h3
      have hchar_eq : T[i - y - 1]? = T[i - s - 1]? := by
        have hsi := hstart_mem.2.1
        have h1 : T[i - y - 1]? = Sk[r0 - 1]? := by
          simp only [Sk, List.extract_eq_take_drop]
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          congr 1; dsimp only [y]; omega
        have h2 : T[i - s - 1]? = Sk[o + d - 1]? := by
          simp only [Sk, List.extract_eq_take_drop]
          rw [List.getElem?_take_of_lt (by dsimp only [o, d]; omega), List.getElem?_drop]
          congr 1; dsimp only [o, d]; omega
        rw [h1, h2, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by dsimp only [o, d]; omega)]
        congr 1
        rw [hSk_mod (r0 - 1) (by omega),
          hSk_mod (o + d - 1) (by dsimp only [o, d]; omega)]
        apply getElem_idx_eq''
        have hdiv_o := Nat.div_add_mod o d
        have hEq_o : o + d - 1 = (r0 - 1) + d * (o / d + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; dsimp only [r0]; omega
        rw [hEq_o, Nat.add_mul_mod_self_left]
      rwa [hchar_eq]
    obtain ⟨idxL, hltL, hSL⟩ := List.getElem_of_mem hLprev_in_S
    obtain ⟨idxS, hltS, hSS⟩ := List.getElem_of_mem (mem_maxPalEnd_iff.mpr hstart_mem)
    have hpw := List.pairwise_iff_getElem.mp hinc
    have hlt_idx : idxL < idxS := by
      by_contra hge
      rcases eq_or_lt_of_le (show idxS ≤ idxL by omega) with rfl | hgt
      · omega
      · have := hpw idxS idxL hltS hltL hgt; omega
    have hnext_eq : idxL + 1 = idxS := by
      by_contra hne_idx
      have hmid_in : (maxPalEnd T i)[idxL + 1]'(by omega) ∈
          (palGroups T i).flatMap PalGroup.elems := by
        rw [palGroups_flatMap_elems T i]; exact List.getElem_mem _
      rw [List.mem_flatMap] at hmid_in
      obtain ⟨Gmid, hGmid_mem, hmid_el⟩ := hmid_in
      obtain ⟨rm, hrm, rfl⟩ := List.getElem_of_mem hGmid_mem
      have hmid_gt : ((palGroups T i)[k - 1]'(by omega)).last <
          (maxPalEnd T i)[idxL + 1]'(by omega) := by
        rw [← hSL]; exact hpw idxL (idxL + 1) hltL (by omega) (by omega)
      have hmid_lt : (maxPalEnd T i)[idxL + 1]'(by omega) < ((palGroups T i)[k]'hk).start := by
        rw [← hSS]; exact hpw (idxL + 1) idxS (by omega) hltS (by omega)
      obtain ⟨jm, hjm, hjm_eq⟩ := (PalGroup.mem_elems_iff _ _).mp hmid_el
      have hle_rm : ((palGroups T i)[rm]'hrm).start ≤ ((palGroups T i)[rm]'hrm).elem jm ∧
          ((palGroups T i)[rm]'hrm).elem jm ≤ ((palGroups T i)[rm]'hrm).last := by
        rw [PalGroup.elem_eq, PalGroup.last_eq]
        have := Nat.mul_le_mul_right ((palGroups T i)[rm]'hrm).diff
          (show jm ≤ ((palGroups T i)[rm]'hrm).count - 1 by omega)
        omega
      by_cases hrm_le : rm ≤ k - 1
      · have := palGroups_last_mono T i (by omega) hrm_le; omega
      · by_cases hrm_eq : rm = k
        · subst hrm_eq; omega
        · have h1 := palGroups_last_mono T i (a := k) (b := rm - 1) (by omega) (by omega)
          have h2 : ((palGroups T i)[rm - 1]'(by omega)).last <
              ((palGroups T i)[rm]'hrm).start := by
            have h := (hadj (rm - 1) (by omega)).2.1
            have hgr : (palGroups T i)[rm - 1 + 1]'(by omega) = (palGroups T i)[rm]'hrm :=
              getElem_idx_eq'' (by omega) _
            rwa [hgr] at h
          have h3 : ((palGroups T i)[k]'hk).start ≤ ((palGroups T i)[k]'hk).last := by
            rw [PalGroup.last_eq]; exact Nat.le_add_right _ _
          omega
    have hbet := not_mem_between_adj'' hinc (j := idxL) (by omega) (mem_maxPalEnd_iff.mpr hy_max)
    have hnext_val : (maxPalEnd T i)[idxL + 1]'(by omega) = ((palGroups T i)[k]'hk).start := by
      have := getElem_idx_eq'' (l := maxPalEnd T i) hnext_eq (by omega)
      rw [this, hSS]
    rw [hSL, hnext_val] at hbet
    exact hbet ⟨by dsimp only [y, d]; omega, by dsimp only [y, d]; omega⟩
  have hget_k : (palGroups T i).getD k ⟨0, 0, 0⟩ = (palGroups T i)[k]'hk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  change ((palGroups T i).getD k ⟨0, 0, 0⟩).diff ≤ groupAlpha (T.take i) Z (palGroups T i) k at hk2
  rw [hget_k] at hk2
  by_cases h2 : 2 ≤ ((palGroups T i)[k]'hk).count
  · rw [groupAlpha_of_ge_two (T.take i) Z (palGroups T i) (by rw [hget_k]; exact h2), hget_k] at hk2
    have hstart_in_ext : ((palGroups T i)[k]'hk).start ∈
        (extendedGroup ((palGroups T i)[k]'hk)).elems := by
      obtain ⟨_, _, _, _, _, _, _, _, hGj⟩ := hfact
      have h0 := (hGj 0 (by omega)).1
      rw [PalGroup.elem_zero] at h0
      rw [h0]
      exact (PalGroup.mem_elems_iff _ _).mpr
        ⟨(((palGroups T i)[k]'hk).start - 1) / ((palGroups T i)[k]'hk).diff + 0,
         by rw [extendedGroup_of_diff_pos hd_pos]; dsimp only; omega, rfl⟩
    refine ⟨((palGroups T i)[k]'hk).start, hstart_in_ext, ?_⟩
    rw [extLen_eq, extLen_eq]
    omega
  · rw [groupAlpha_of_lt_two (T.take i) Z (palGroups T i) (by rw [hget_k]; omega),
      groupW_of_pos (T.take i) (palGroups T i) hk_pos] at hk2
    have hget_prev : (palGroups T i).getD (k - 1) ⟨0, 0, 0⟩ =
        (palGroups T i)[k - 1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hget_prev, ← extLcp_eq] at hk2
    refine ⟨((palGroups T i)[k - 1]'(by omega)).last, hLprev_in_ext, ?_⟩
    rw [extLen_eq, extLen_eq]
    omega

/-- Claim 2 of Lemma 5: for every type-1 group `r` with `k < r` and `r + 2 < m`, every palindrome
`s ∈ G_r` has `extLen Y Z s ≤ extLen Y Z G_{m-1}.start`. -/
private theorem claim2_type1_le_last {α : Type*} [DecidableEq α] (T : List α) (i : ℕ)
    (hi : i ≤ T.length) (Z : List α) {k : ℕ}
    (hk_max : ∀ q < (palGroups T i).length, IsType2 (T.take i) Z (palGroups T i) q → q ≤ k)
    {r : ℕ} (hkr : k < r) (hr : r + 2 < (palGroups T i).length)
    {s : ℕ} (hs : s ∈ ((palGroups T i)[r]'(by omega)).elems) :
    extLen (T.take i) Z s ≤ extLen (T.take i) Z
      ((palGroups T i)[(palGroups T i).length - 1]'(by omega)).start := by
  have hne : palGroups T i ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hadj := (palGroups_head_and_adj T i hne).2.2
  have hstrict := (palGroups_diff_strict_and_fib T i).1
  have ht1_of_gt : ∀ q (hq : q < (palGroups T i).length), k < q →
      IsType1 (T.take i) Z (palGroups T i) q := by
    intro q hq hkq
    change groupAlpha (T.take i) Z (palGroups T i) q < ((palGroups T i).getD q ⟨0, 0, 0⟩).diff
    by_contra hge
    have ht2 : IsType2 (T.take i) Z (palGroups T i) q := Nat.not_lt.mp hge
    have := hk_max q hq ht2
    omega
  have ht1_r := ht1_of_gt r (by omega) hkr
  have ht1_r1 := ht1_of_gt (r + 1) (by omega) (by omega)
  have hget_r : (palGroups T i).getD r ⟨0, 0, 0⟩ = (palGroups T i)[r]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hget_r1 : (palGroups T i).getD (r + 1) ⟨0, 0, 0⟩ = (palGroups T i)[r + 1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hβr_lt : groupBeta (T.take i) Z (palGroups T i) r <
      ((palGroups T i)[r + 1]'(by omega)).diff := by
    rw [groupBeta_eq_groupAlpha_succ T i hi Z r (by omega) ht1_r1]
    change groupAlpha (T.take i) Z (palGroups T i) (r + 1) <
      ((palGroups T i).getD (r + 1) ⟨0, 0, 0⟩).diff at ht1_r1
    rwa [hget_r1] at ht1_r1
  have he_lt_dr1 : extLcp (T.take i) Z s < ((palGroups T i)[r + 1]'(by omega)).diff := by
    obtain ⟨j, hj, rfl⟩ := (PalGroup.mem_elems_iff _ s).mp hs
    by_cases hjL : j = ((palGroups T i)[r]'(by omega)).count - 1
    · rw [hjL, PalGroup.elem_last]
      have : extLcp (T.take i) Z ((palGroups T i)[r]'(by omega)).last =
          groupBeta (T.take i) Z (palGroups T i) r := by
        rw [groupBeta_eq, hget_r]
      omega
    · have h2 : 2 ≤ ((palGroups T i)[r]'(by omega)).count := by omega
      have hα_lt_dr : extLcp (T.take i) Z ((palGroups T i)[r]'(by omega)).start <
          ((palGroups T i)[r]'(by omega)).diff := by
        change groupAlpha (T.take i) Z (palGroups T i) r <
          ((palGroups T i).getD r ⟨0, 0, 0⟩).diff at ht1_r
        rw [groupAlpha_of_ge_two (T.take i) Z (palGroups T i) (by rw [hget_r]; exact h2),
          hget_r] at ht1_r
        exact ht1_r
      have hdr_lt : ((palGroups T i)[r]'(by omega)).diff <
          ((palGroups T i)[r + 1]'(by omega)).diff := hstrict r (by omega)
      have hfact := palGroup_uv_factorization T i r (by omega) (by omega)
      dsimp only at hfact
      obtain ⟨u, v, _, _, _, huv_len, _, _, hGj⟩ := hfact
      have hG_cnt : 1 ≤ ((palGroups T i)[r]'(by omega)).count := by omega
      have hlast_mem : IsMaxPalEnd T i ((palGroups T i)[r]'(by omega)).last :=
        mem_maxPalEnd_iff.mp (mem_maxPalEnd_of_mem_palGroup (by omega)
          (PalGroup.last_mem_elems hG_cnt))
      have hlast_le_Y : ((palGroups T i)[r]'(by omega)).last ≤ (T.take i).length := by
        rw [List.length_take_of_le hi]; exact hlast_mem.2.1
      have hrep_last : (T.take i).extract
          ((T.take i).length - ((palGroups T i)[r]'(by omega)).last) (T.take i).length =
          (List.replicate (((((palGroups T i)[r]'(by omega)).start - 1) /
            ((palGroups T i)[r]'(by omega)).diff) +
            ((palGroups T i)[r]'(by omega)).count - 1) (u ++ v)).flatten ++ u := by
        rw [extract_take_end_eq T hi]
        have hL := (hGj (((palGroups T i)[r]'(by omega)).count - 1) (by omega)).2
        rw [PalGroup.elem_last] at hL
        rw [hL, show (((palGroups T i)[r]'(by omega)).start - 1) /
          ((palGroups T i)[r]'(by omega)).diff + (((palGroups T i)[r]'(by omega)).count - 1) =
          (((palGroups T i)[r]'(by omega)).start - 1) / ((palGroups T i)[r]'(by omega)).diff +
            ((palGroups T i)[r]'(by omega)).count - 1 by omega]
      set w := (u ++ v).reverse
      have hw_len : w.length = ((palGroups T i)[r]'(by omega)).diff := by
        dsimp only [w]; rw [List.length_reverse, huv_len]
      have hd_pos : 0 < ((palGroups T i)[r]'(by omega)).diff := by omega
      have h0 := take_reverse_eq_replicate_append hG_cnt huv_len hlast_le_Y hrep_last
        (j := 0) (by omega)
      have hj_rev := take_reverse_eq_replicate_append hG_cnt huv_len hlast_le_Y hrep_last hj
      rw [PalGroup.elem_zero, Nat.sub_zero] at h0
      have hp0_ge : w.length ≤ lcpPer w
          ((List.replicate (((palGroups T i)[r]'(by omega)).count - 1) w).flatten ++
            ((T.take i).take ((T.take i).length -
              ((palGroups T i)[r]'(by omega)).last)).reverse) := by
        rw [lcpPer_replicate_append (by omega)]
        have : 1 * w.length ≤ (((palGroups T i)[r]'(by omega)).count - 1) * w.length :=
          Nat.mul_le_mul_right w.length (by omega)
        omega
      have hpj_ge : w.length ≤ lcpPer w
          ((List.replicate (((palGroups T i)[r]'(by omega)).count - 1 - j) w).flatten ++
            ((T.take i).take ((T.take i).length -
              ((palGroups T i)[r]'(by omega)).last)).reverse) := by
        rw [lcpPer_replicate_append (by omega)]
        have : 1 * w.length ≤ (((palGroups T i)[r]'(by omega)).count - 1 - j) * w.length :=
          Nat.mul_le_mul_right w.length (by omega)
        omega
      have hpZ_lt : lcpPer w Z < w.length := by
        by_contra hge
        have h := (lcpLen_ultrametric (w := w)
          (A := (List.replicate (((palGroups T i)[r]'(by omega)).count - 1) w).flatten ++
            ((T.take i).take ((T.take i).length -
              ((palGroups T i)[r]'(by omega)).last)).reverse) (Z := Z)).1
        rw [extLcp_eq, h0] at hα_lt_dr
        dsimp only [w] at h hp0_ge hge hw_len
        omega
      have hej_eq : extLcp (T.take i) Z (((palGroups T i)[r]'(by omega)).elem j) = lcpPer w Z := by
        rw [extLcp_eq, hj_rev]
        have h := (lcpLen_ultrametric (w := w)
          (A := (List.replicate (((palGroups T i)[r]'(by omega)).count - 1 - j) w).flatten ++
            ((T.take i).take ((T.take i).length -
              ((palGroups T i)[r]'(by omega)).last)).reverse) (Z := Z)).2 (by omega)
        rw [h]; omega
      omega
  have hs_le_m3 : s ≤ ((palGroups T i)[(palGroups T i).length - 3]'(by omega)).last := by
    obtain ⟨j, hj, rfl⟩ := (PalGroup.mem_elems_iff _ s).mp hs
    have h1 : ((palGroups T i)[r]'(by omega)).elem j ≤ ((palGroups T i)[r]'(by omega)).last := by
      rw [PalGroup.elem_eq, PalGroup.last_eq]
      have := Nat.mul_le_mul_right ((palGroups T i)[r]'(by omega)).diff
        (show j ≤ ((palGroups T i)[r]'(by omega)).count - 1 by omega)
      omega
    exact h1.trans (palGroups_last_mono T i (by omega) (by omega))
  have hdr1_le_m2 : ((palGroups T i)[r + 1]'(by omega)).diff ≤
      ((palGroups T i)[(palGroups T i).length - 2]'(by omega)).diff :=
    palGroups_diff_mono T i (by omega) (by omega)
  have hm2_lt_m1 : ((palGroups T i)[(palGroups T i).length - 2]'(by omega)).diff <
      ((palGroups T i)[(palGroups T i).length - 1]'(by omega)).diff := by
    have h := hstrict ((palGroups T i).length - 2) (by omega)
    have hgr : (palGroups T i)[(palGroups T i).length - 2 + 1]'(by omega) =
        (palGroups T i)[(palGroups T i).length - 1]'(by omega) := getElem_idx_eq'' (by omega) _
    rwa [hgr] at h
  have hadj_m2 : ((palGroups T i)[(palGroups T i).length - 2]'(by omega)).diff =
      ((palGroups T i)[(palGroups T i).length - 2]'(by omega)).start -
        ((palGroups T i)[(palGroups T i).length - 3]'(by omega)).last ∧
      ((palGroups T i)[(palGroups T i).length - 3]'(by omega)).last <
        ((palGroups T i)[(palGroups T i).length - 2]'(by omega)).start := by
    have h := hadj ((palGroups T i).length - 3) (by omega)
    have hgr : (palGroups T i)[(palGroups T i).length - 3 + 1]'(by omega) =
        (palGroups T i)[(palGroups T i).length - 2]'(by omega) := getElem_idx_eq'' (by omega) _
    rw [hgr] at h; exact ⟨h.1, h.2.1⟩
  have hadj_m1 : ((palGroups T i)[(palGroups T i).length - 1]'(by omega)).diff =
      ((palGroups T i)[(palGroups T i).length - 1]'(by omega)).start -
        ((palGroups T i)[(palGroups T i).length - 2]'(by omega)).last ∧
      ((palGroups T i)[(palGroups T i).length - 2]'(by omega)).last <
        ((palGroups T i)[(palGroups T i).length - 1]'(by omega)).start := by
    have h := hadj ((palGroups T i).length - 2) (by omega)
    have hgr : (palGroups T i)[(palGroups T i).length - 2 + 1]'(by omega) =
        (palGroups T i)[(palGroups T i).length - 1]'(by omega) := getElem_idx_eq'' (by omega) _
    rw [hgr] at h; exact ⟨h.1, h.2.1⟩
  have hm2_sl : ((palGroups T i)[(palGroups T i).length - 2]'(by omega)).start ≤
      ((palGroups T i)[(palGroups T i).length - 2]'(by omega)).last := by
    rw [PalGroup.last_eq]; exact Nat.le_add_right _ _
  rw [extLen_eq, extLen_eq]
  omega

/-- **Lemma 5** (`lem:group_relationship`, `main.tex:531-534`):
at least one maximal palindrome in $G_m \cup G_{m-1} \cup G'_k$ achieves the maximum extension
length in $T[1..i] Z$ over all maximal palindromes ending at $i$ (`maxPalEnd T i`). -/
theorem group_relationship {α : Type*} [DecidableEq α] (T : List α) (i : ℕ)
    (hi : i ≤ T.length) (Z : List α) {s : ℕ} (hs : s ∈ maxPalEnd T i) :
    let Y := T.take i
    let gs := palGroups T i
    let k := maxType2Idx Y Z gs
    ∃ s' ∈ maxPalEnd T i,
      (s' ∈ (gs.getD (gs.length - 1) ⟨0, 0, 0⟩).elems ∨
       (2 ≤ gs.length ∧ s' ∈ (gs.getD (gs.length - 2) ⟨0, 0, 0⟩).elems) ∨
       s' ∈ (extendedGroup (gs.getD k ⟨0, 0, 0⟩)).elems) ∧
      extLen Y Z s ≤ extLen Y Z s' := by
  dsimp only
  have hS_ne : maxPalEnd T i ≠ [] := List.ne_nil_of_mem hs
  have hgs_ne : palGroups T i ≠ [] := by
    rw [palGroups_eq]; exact palGroupsOfList_ne_nil_iff.mpr hS_ne
  obtain ⟨hgs_0d, _, _⟩ := palGroups_head_and_adj T i hgs_ne
  obtain ⟨hk_lt, hk_t2, hk_max⟩ := maxType2Idx_spec (Y := T.take i) (Z := Z) hgs_ne hgs_0d
  have hs_flat := hs
  rw [← palGroups_flatMap_elems T i, List.mem_flatMap] at hs_flat
  obtain ⟨G, hG_mem, hs_G⟩ := hs_flat
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hG_mem
  have hget_last : (palGroups T i).getD ((palGroups T i).length - 1) ⟨0, 0, 0⟩ =
      (palGroups T i)[(palGroups T i).length - 1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hget_k : (palGroups T i).getD (maxType2Idx (T.take i) Z (palGroups T i)) ⟨0, 0, 0⟩ =
      (palGroups T i)[maxType2Idx (T.take i) Z (palGroups T i)]'hk_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
  by_cases hrm1 : r = (palGroups T i).length - 1
  · subst hrm1
    exact ⟨s, hs, Or.inl (by rwa [hget_last]), le_rfl⟩
  · by_cases hrm2 : 2 ≤ (palGroups T i).length ∧ r = (palGroups T i).length - 2
    · obtain ⟨h2, rfl⟩ := hrm2
      have hget2 : (palGroups T i).getD ((palGroups T i).length - 2) ⟨0, 0, 0⟩ =
          (palGroups T i)[(palGroups T i).length - 2]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact ⟨s, hs, Or.inr (Or.inl ⟨h2, by rwa [hget2]⟩), le_rfl⟩
    · rcases lt_trichotomy r (maxType2Idx (T.take i) Z (palGroups T i)) with hrk | hrk_eq | hkr
      · obtain ⟨s', hs'_ext, hle⟩ := claim1_le_extendedGroup T i hi Z hk_lt hk_t2 hrk hs_G
        have hs'_mem : s' ∈ maxPalEnd T i := by
          by_cases hk0 : maxType2Idx (T.take i) Z (palGroups T i) = 0
          · have hd0 : ((palGroups T i)[maxType2Idx (T.take i) Z (palGroups T i)]'hk_lt).diff =
                0 := by
              have hgr : (palGroups T i)[maxType2Idx (T.take i) Z (palGroups T i)]'hk_lt =
                  (palGroups T i)[0]'(by omega) := getElem_idx_eq'' hk0 _
              rw [hgr, ← List.head_eq_getElem_zero]; exact hgs_0d
            rw [extendedGroup_of_diff_zero hd0] at hs'_ext
            exact mem_maxPalEnd_of_mem_palGroup hk_lt hs'_ext
          · have hfact := palGroup_uv_factorization T i
              (maxType2Idx (T.take i) Z (palGroups T i)) (by omega) hk_lt
            dsimp only at hfact
            obtain ⟨_, _, _, _, _, _, _, hEq, _⟩ := hfact
            obtain ⟨q, hq, rfl⟩ := (PalGroup.mem_elems_iff _ s').mp hs'_ext
            exact (hEq q hq).1
        exact ⟨s', hs'_mem, Or.inr (Or.inr (by rwa [hget_k])), hle⟩
      · have hs_ext : s ∈ (extendedGroup ((palGroups T i)[r]'hr)).elems := by
          by_cases hr0 : r = 0
          · subst hr0
            have hd0 : ((palGroups T i)[0]'hr).diff = 0 := by
              rw [← List.head_eq_getElem_zero]; exact hgs_0d
            rwa [extendedGroup_of_diff_zero hd0]
          · have hfact := palGroup_uv_factorization T i r (by omega) hr
            dsimp only at hfact
            obtain ⟨_, _, _, _, _, _, _, _, hGj⟩ := hfact
            obtain ⟨j, hj, rfl⟩ := (PalGroup.mem_elems_iff _ s).mp hs_G
            rw [(hGj j hj).1]
            have hd_pos := palGroups_diff_pos_of_pos T i r (by omega) hr
            rw [extendedGroup_of_diff_pos hd_pos, PalGroup.mem_elems_iff]
            exact ⟨(((palGroups T i)[r]'hr).start - 1) / ((palGroups T i)[r]'hr).diff + j,
              by dsimp only; omega, rfl⟩
        have hgr : (palGroups T i)[r]'hr =
            (palGroups T i)[maxType2Idx (T.take i) Z (palGroups T i)]'hk_lt :=
          getElem_idx_eq'' hrk_eq _
        rw [hgr] at hs_ext
        exact ⟨s, hs, Or.inr (Or.inr (by rwa [hget_k])), le_rfl⟩
      · have hr2 : r + 2 < (palGroups T i).length := by omega
        have hle := claim2_type1_le_last T i hi Z hk_max hkr hr2 hs_G
        have hcnt_last : 1 ≤ ((palGroups T i)[(palGroups T i).length - 1]'(by omega)).count :=
          palGroups_count_pos T i _ (List.getElem_mem (by omega))
        have hstart_el := PalGroup.start_mem_elems hcnt_last
        exact ⟨((palGroups T i)[(palGroups T i).length - 1]'(by omega)).start,
          mem_maxPalEnd_of_mem_palGroup (by omega) hstart_el,
          Or.inl (by rwa [hget_last]), hle⟩

/-! ## Observation 2 (`obs:relationship_between_longestLCE_and_G_k`, `main.tex:652-664`) -/

/-- **Observation 2** (`obs:relationship_between_longestLCE_and_G_k`, `main.tex:652-664`):
if `rStar < (palGroups T i).length` maximizes `lcp(W_r, Z)` over all groups `r`, and
`W = groupW (T.take i) (palGroups T i) rStar`, then for every group `x < (palGroups T i).length`:
`IsType2 (T.take i) Z (palGroups T i) x ↔ d_x ≤ lcp(W_x, W) ∧ d_x ≤ lcp(W, Z)`. -/
theorem isType2_iff_prefix_and_le_lcp {α : Type*} [DecidableEq α] (T : List α) (i : ℕ)
    (hi : i ≤ T.length) (Z : List α) {rStar : ℕ}
    (hmax : ∀ r < (palGroups T i).length,
      List.lcpLen (groupW (T.take i) (palGroups T i) r) Z ≤
        List.lcpLen (groupW (T.take i) (palGroups T i) rStar) Z)
    {x : ℕ} (hx : x < (palGroups T i).length) :
    IsType2 (T.take i) Z (palGroups T i) x ↔
      ((palGroups T i)[x]'hx).diff ≤
        List.lcpLen (groupW (T.take i) (palGroups T i) x)
          (groupW (T.take i) (palGroups T i) rStar) ∧
      ((palGroups T i)[x]'hx).diff ≤
        List.lcpLen (groupW (T.take i) (palGroups T i) rStar) Z := by
  rw [isType2_iff_diff_le_lcp_groupW T i hi Z x hx]
  constructor
  · intro hle
    have hle_W : ((palGroups T i)[x]'hx).diff ≤
        List.lcpLen (groupW (T.take i) (palGroups T i) rStar) Z := hle.trans (hmax x hx)
    refine ⟨?_, hle_W⟩
    have h1 := List.le_lcpLen_iff.mp hle
    have h2 := List.le_lcpLen_iff.mp hle_W
    exact List.le_lcpLen_iff.mpr ⟨h1.1, h2.1, h1.2.2.trans h2.2.2.symm⟩
  · rintro ⟨h1, h2⟩
    have hp1 := List.le_lcpLen_iff.mp h1
    have hp2 := List.le_lcpLen_iff.mp h2
    exact List.le_lcpLen_iff.mpr ⟨hp1.1, hp2.2.1, hp1.2.2.trans hp2.2.2⟩

/-- Direct consequence of Observation 2: `maxType2Idx` is the largest `x < (palGroups T i).length`
whose `d_x` satisfies `d_x ≤ min (lcp(W_x, W)) (lcp(W, Z))` for any argmax `W = W_{rStar}`. -/
theorem maxType2Idx_eq_of_argmax_groupW {α : Type*} [DecidableEq α] (T : List α) (i : ℕ)
    (hi : i ≤ T.length) (Z : List α) (hne : palGroups T i ≠ []) {rStar : ℕ}
    (hmax : ∀ r < (palGroups T i).length,
      List.lcpLen (groupW (T.take i) (palGroups T i) r) Z ≤
        List.lcpLen (groupW (T.take i) (palGroups T i) rStar) Z) :
    let Y := T.take i
    let gs := palGroups T i
    let W := groupW Y gs rStar
    let k := maxType2Idx Y Z gs
    ∃ (hk : k < gs.length),
      (gs[k]'hk).diff ≤ List.lcpLen (groupW Y gs k) W ∧
      (gs[k]'hk).diff ≤ List.lcpLen W Z ∧
      ∀ x (hx : x < gs.length),
        (gs[x]'hx).diff ≤ List.lcpLen (groupW Y gs x) W →
        (gs[x]'hx).diff ≤ List.lcpLen W Z → x ≤ k := by
  dsimp only
  obtain ⟨hgs_0d, _, _⟩ := palGroups_head_and_adj T i hne
  obtain ⟨hk, ht2, hmax_k⟩ := maxType2Idx_spec (Y := T.take i) (Z := Z) hne hgs_0d
  have hiff_k := (isType2_iff_prefix_and_le_lcp T i hi Z hmax hk).mp ht2
  refine ⟨hk, hiff_k.1, hiff_k.2, fun x hx h1 h2 => ?_⟩
  exact hmax_k x hx ((isType2_iff_prefix_and_le_lcp T i hi Z hmax hx).mpr ⟨h1, h2⟩)

end Papers.arxiv_1901_10722
