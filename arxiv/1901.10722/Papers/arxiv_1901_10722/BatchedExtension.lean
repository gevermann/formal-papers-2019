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

public import Papers.arxiv_1901_10722.PalGroups

/-!
# Batched Extension of Arithmetic-Progression Palindrome Groups (Lemma 4)

This module formalizes periodic prefix matching, the ultrametric LCP lemma, and **Lemma 4**
(`lem:batched_extension`, `main.tex:449-464`) of Funakoshi, Nakashima, Inenaga, Bannai, and Takeda
(`arXiv:1901.10722`):

- `batched_extension_literal_counterexample`: compiling counterexamples on $T = \mathtt{abbbc}$
  showing that the unguarded formula $\mathrm{Ext}(s_j) = s_j + 2 \min(\alpha, \beta + (t - j) d)$
  fails at the endpoints $j = 1$ and $j = t$ when the period-break match occurs at an endpoint.
- `batched_extension_of_periodic`: sharp general theorem giving the exact interior formula,
  uniqueness and optimality of any interior match $s_h$, and exact group maximum
  `batchedGroupMaxVal G α β γ` from at most three LCE evaluations.
- `batched_extension_palGroup` and `batched_extension_extendedGroup`: specializations to every
  group $G_r$ and extended group $G'_r$.
-/

public section

namespace Papers.arxiv_1901_10722

/-! ## `PalGroup` and `palGroups` convenience helpers -/

theorem PalGroup.elem_last (G : PalGroup) : G.elem (G.count - 1) = G.last := by
  rw [PalGroup.elem_eq, PalGroup.last_eq]

theorem palGroups_count_pos {α : Type*} [DecidableEq α] (T : List α) (i : ℕ) :
    ∀ G ∈ palGroups T i, 1 ≤ G.count := by
  rw [palGroups_eq]
  exact palGroupsOfList_count_pos (pairwise_lt_maxPalEnd T i)

theorem palGroups_flatMap_elems {α : Type*} [DecidableEq α] (T : List α) (i : ℕ) :
    (palGroups T i).flatMap PalGroup.elems = maxPalEnd T i := by
  rw [palGroups_eq]
  exact palGroupsOfList_flatMap_elems (pairwise_lt_maxPalEnd T i)

theorem mem_maxPalEnd_of_mem_palGroup {α : Type*} [DecidableEq α] {T : List α} {i r s : ℕ}
    (hr : r < (palGroups T i).length) (hs : s ∈ ((palGroups T i)[r]'hr).elems) :
    s ∈ maxPalEnd T i := by
  rw [← palGroups_flatMap_elems T i, List.mem_flatMap]
  exact ⟨(palGroups T i)[r]'hr, List.getElem_mem hr, hs⟩

theorem palGroups_head_and_adj {α : Type*} [DecidableEq α] (T : List α) (i : ℕ)
    (hne : palGroups T i ≠ []) :
    ((palGroups T i).head hne).diff = 0 ∧
    ((palGroups T i).head hne).count = 1 ∧
    ∀ r (hr : r + 1 < (palGroups T i).length),
      (palGroups T i)[r + 1].diff = (palGroups T i)[r + 1].start - (palGroups T i)[r].last ∧
      (palGroups T i)[r].last < (palGroups T i)[r + 1].start ∧
      (palGroups T i)[r + 1].diff ≠ (palGroups T i)[r].diff := by
  have hS_ne : maxPalEnd T i ≠ [] := by
    intro h0; rw [palGroups_eq, h0, palGroupsOfList_nil] at hne; exact hne rfl
  obtain ⟨hne', h0d, h0c, _, hadj⟩ := palGroupsOfList_head_and_adj hS_ne (pairwise_lt_maxPalEnd T i)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [palGroups_eq] using h0d
  · simpa only [palGroups_eq] using h0c
  · intro r hr
    have hr' : r + 1 < (palGroupsOfList (maxPalEnd T i)).length := by rwa [palGroups_eq] at hr
    simpa only [palGroups_eq] using hadj r hr'

theorem palGroups_diff_pos_of_pos {α : Type*} [DecidableEq α] (T : List α) (i r : ℕ)
    (hr0 : 0 < r) (hr : r < (palGroups T i).length) :
    0 < ((palGroups T i)[r]'hr).diff := by
  have hne : palGroups T i ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hadj := (palGroups_head_and_adj T i hne).2.2 (r - 1) (by omega)
  have hgr : (palGroups T i)[r - 1 + 1]'(by omega) = (palGroups T i)[r]'hr := by
    congr 1; omega
  rw [hgr] at hadj
  omega

theorem extract_take_end_eq {α : Type*} (T : List α) {i s : ℕ} (hi : i ≤ T.length) :
    (T.take i).extract ((T.take i).length - s) (T.take i).length = T.extract (i - s) i := by
  rw [List.length_take_of_le hi]
  simp only [List.extract_eq_take_drop]
  rw [← List.drop_take, List.take_take, Nat.min_self, List.drop_take]

/-! ## Periodic prefix matching and the ultrametric LCP lemma -/

private def lcpPerAux {α : Type*} [DecidableEq α] (w X : List α) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    if X[j]? = w[j % w.length]? then 1 + lcpPerAux w X (j + 1) fuel else 0

/-- Length of the longest prefix of `X` matching the infinite periodic string `w^∞`. -/
def lcpPer {α : Type*} [DecidableEq α] (w X : List α) : ℕ :=
  lcpPerAux w X 0 X.length

private theorem lcpPerAux_spec {α : Type*} [DecidableEq α] (w X : List α) (j fuel : ℕ)
    (hjf : j + fuel ≤ X.length) :
    let p := lcpPerAux w X j fuel
    p ≤ fuel ∧
    (∀ t < p, X[j + t]? = w[(j + t) % w.length]?) ∧
    (p < fuel → X[j + p]? ≠ w[(j + p) % w.length]?) := by
  induction fuel generalizing j with
  | zero => simp [lcpPerAux]
  | succ fuel ih =>
    unfold lcpPerAux
    split_ifs with h
    · have hsub := ih (j + 1) (by omega)
      dsimp only at hsub ⊢
      refine ⟨by omega, ?_, ?_⟩
      · intro t ht
        cases t with
        | zero => simpa using h
        | succ t' =>
          have h1 := hsub.2.1 t' (by omega)
          rwa [show j + 1 + t' = j + (t' + 1) by omega] at h1
      · intro hlt
        have h1 := hsub.2.2 (by omega)
        rwa [show j + 1 + lcpPerAux w X (j + 1) fuel = j + (1 + lcpPerAux w X (j + 1) fuel)
          by omega] at h1
    · refine ⟨Nat.zero_le _, fun _ ht => by omega, fun _ => by simpa using h⟩

theorem lcpPer_spec {α : Type*} [DecidableEq α] (w X : List α) :
    lcpPer w X ≤ X.length ∧
    (∀ t < lcpPer w X, X[t]? = w[t % w.length]?) ∧
    (lcpPer w X < X.length → X[lcpPer w X]? ≠ w[lcpPer w X % w.length]?) := by
  simpa [lcpPer] using lcpPerAux_spec w X 0 X.length (by omega)

private theorem lcpPer_unique {α : Type*} [DecidableEq α] {w X : List α} {p : ℕ}
    (hle : p ≤ X.length)
    (heq : ∀ t < p, X[t]? = w[t % w.length]?)
    (hne : p < X.length → X[p]? ≠ w[p % w.length]?) :
    lcpPer w X = p := by
  obtain ⟨hl, hm, hfail⟩ := lcpPer_spec w X
  by_contra hne_p
  rcases lt_or_gt_of_ne hne_p with hlt | hgt
  · exact hfail (by omega) (heq _ hlt)
  · exact hne (by omega) (hm _ hgt)

theorem length_flatten_replicate {α : Type*} (k : ℕ) (w : List α) :
    ((List.replicate k w).flatten).length = k * w.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem reverse_flatten_replicate {α : Type*} (k : ℕ) (w : List α) :
    ((List.replicate k w).flatten).reverse = (List.replicate k w.reverse).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.reverse_append, ih]
    have h1 : List.replicate (k + 1) w.reverse = List.replicate k w.reverse ++ [w.reverse] := by
      rw [← List.replicate_one, ← List.replicate_add]
    rw [h1, List.flatten_append, List.flatten_singleton]

theorem lcpPer_replicate_append {α : Type*} [DecidableEq α] {w R : List α}
    (_hw : 0 < w.length) (k : ℕ) :
    lcpPer w ((List.replicate k w).flatten ++ R) = k * w.length + lcpPer w R := by
  obtain ⟨hlR, hmR, hfailR⟩ := lcpPer_spec w R
  have hrep_len := length_flatten_replicate k w
  apply lcpPer_unique
  · rw [List.length_append, hrep_len]; omega
  · intro t ht
    by_cases htk : t < k * w.length
    · rw [List.getElem?_append_left (by omega)]
      exact getElem?_flatten_replicate k t htk
    · rw [List.getElem?_append_right (by omega), hrep_len]
      have h1 := hmR (t - k * w.length) (by omega)
      have hmod : (t - k * w.length) % w.length = t % w.length := by
        have hcomm : k * w.length = w.length * k := Nat.mul_comm k w.length
        have ht_eq : t = (t - k * w.length) + w.length * k := by omega
        conv_rhs => rw [ht_eq]
        rw [Nat.add_mul_mod_self_left]
      rwa [hmod] at h1
  · intro hlt
    rw [List.length_append, hrep_len] at hlt
    rw [List.getElem?_append_right (by omega), hrep_len, Nat.add_sub_cancel_left]
    have hfail := hfailR (by omega)
    have hmod : (k * w.length + lcpPer w R) % w.length = lcpPer w R % w.length := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left]
    rwa [hmod]

private theorem le_lcpLen_of_getElem?_eq {α : Type*} [DecidableEq α] {A B : List α} {m : ℕ}
    (hA : m ≤ A.length) (hB : m ≤ B.length) (h : ∀ t < m, A[t]? = B[t]?) :
    m ≤ List.lcpLen A B := by
  rw [List.le_lcpLen_iff]
  refine ⟨hA, hB, ?_⟩
  apply List.ext_getElem?
  intro t
  by_cases ht : t < m
  · rw [List.getElem?_take_of_lt ht, List.getElem?_take_of_lt ht]
    exact h t ht
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
      List.getElem?_eq_none (by rw [List.length_take]; omega)]

private theorem lcpLen_le_of_getElem?_ne {α : Type*} [DecidableEq α] {A B : List α} {m : ℕ}
    (hne : A[m]? ≠ B[m]?) :
    List.lcpLen A B ≤ m := by
  by_contra hgt
  have htake := (List.le_lcpLen_iff.mp (le_refl (List.lcpLen A B))).2.2
  have hcomp := congrArg (fun l => l[m]?) htake
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at hcomp
  exact hne hcomp

/-- Ultrametric LCP lemma with respect to the periodic reference word `w^∞`:
`lcpLen A Z ≥ min (lcpPer w A) (lcpPer w Z)`, with equality whenever `lcpPer w A ≠ lcpPer w Z`. -/
theorem lcpLen_ultrametric {α : Type*} [DecidableEq α] {w A Z : List α} :
    min (lcpPer w A) (lcpPer w Z) ≤ List.lcpLen A Z ∧
    (lcpPer w A ≠ lcpPer w Z → List.lcpLen A Z = min (lcpPer w A) (lcpPer w Z)) := by
  obtain ⟨hlA, hmA, hfA⟩ := lcpPer_spec w A
  obtain ⟨hlZ, hmZ, hfZ⟩ := lcpPer_spec w Z
  have hge : min (lcpPer w A) (lcpPer w Z) ≤ List.lcpLen A Z :=
    le_lcpLen_of_getElem?_eq (by omega) (by omega) fun t ht => by
      rw [hmA t (by omega), hmZ t (by omega)]
  refine ⟨hge, ?_⟩
  intro hne
  apply Nat.le_antisymm _ hge
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Nat.min_eq_left (Nat.le_of_lt hlt)]
    by_cases hfull : lcpPer w A = A.length
    · rw [hfull]; exact List.lcpLen_le_length_left A Z
    · exact lcpLen_le_of_getElem?_ne (by
        rw [hmZ (lcpPer w A) hlt]
        exact hfA (by omega))
  · rw [Nat.min_eq_right (Nat.le_of_lt hgt)]
    by_cases hfull : lcpPer w Z = Z.length
    · rw [hfull]; exact List.lcpLen_le_length_right A Z
    · exact lcpLen_le_of_getElem?_ne (by
        rw [hmA (lcpPer w Z) hgt]
        exact Ne.symm (hfZ (by omega)))

/-- Prefix representation of `(Y.take (Y.length - G.elem j)).reverse` for a periodic progression
group `G` with `Y.extract (Y.length - G.last) Y.length = (u ++ v)^(p + G.count - 1) ++ u`. -/
theorem take_reverse_eq_replicate_append {α : Type*} {Y u v : List α} {G : PalGroup}
    {p : ℕ} (hcnt : 1 ≤ G.count) (huv_len : (u ++ v).length = G.diff)
    (hlast_le : G.last ≤ Y.length)
    (hrep : Y.extract (Y.length - G.last) Y.length =
      (List.replicate (p + G.count - 1) (u ++ v)).flatten ++ u)
    {j : ℕ} (hj : j < G.count) :
    (Y.take (Y.length - G.elem j)).reverse =
      (List.replicate (G.count - 1 - j) (u ++ v).reverse).flatten ++
        (Y.take (Y.length - G.last)).reverse := by
  have helem_le : G.elem j ≤ G.last := by
    rw [PalGroup.elem_eq, PalGroup.last_eq]
    have := Nat.mul_le_mul_right G.diff (show j ≤ G.count - 1 by omega)
    omega
  have hgap : G.last - G.elem j = (G.count - 1 - j) * G.diff := by
    rw [PalGroup.elem_eq, PalGroup.last_eq, Nat.sub_mul (G.count - 1) j G.diff]
    have := Nat.mul_le_mul_right G.diff (show j ≤ G.count - 1 by omega)
    omega
  have htake_split : Y.take (Y.length - G.elem j) =
      Y.take (Y.length - G.last) ++ Y.extract (Y.length - G.last) (Y.length - G.elem j) := by
    apply List.ext_getElem?
    intro k
    have hlen1 : (Y.take (Y.length - G.last)).length = Y.length - G.last :=
      List.length_take_of_le (by omega)
    have hlen2 : (Y.extract (Y.length - G.last) (Y.length - G.elem j)).length =
        G.last - G.elem j := by
      simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
    by_cases hk1 : k < Y.length - G.last
    · rw [List.getElem?_take_of_lt (by omega), List.getElem?_append_left (by omega),
        List.getElem?_take_of_lt hk1]
    · by_cases hk2 : k < Y.length - G.elem j
      · rw [List.getElem?_take_of_lt hk2, List.getElem?_append_right (by omega), hlen1]
        simp only [List.extract_eq_take_drop]
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
        congr 1; omega
      · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
          List.getElem?_eq_none (by rw [List.length_append, hlen1, hlen2]; omega)]
  have hextr_eq : Y.extract (Y.length - G.last) (Y.length - G.elem j) =
      (List.replicate (G.count - 1 - j) (u ++ v)).flatten := by
    have h1 : Y.extract (Y.length - G.last) (Y.length - G.elem j) =
        (Y.extract (Y.length - G.last) Y.length).take (G.last - G.elem j) := by
      simp only [List.extract_eq_take_drop, List.take_take]
      congr 1; omega
    rw [h1, hrep, hgap]
    have hsplit : List.replicate (p + G.count - 1) (u ++ v) =
        List.replicate (G.count - 1 - j) (u ++ v) ++ List.replicate (p + j) (u ++ v) := by
      rw [← List.replicate_add]; congr 1; omega
    rw [hsplit, List.flatten_append, List.append_assoc, List.take_left']
    rw [length_flatten_replicate, huv_len]
  rw [htake_split, hextr_eq, List.reverse_append, reverse_flatten_replicate]

/-! ## Lemma 4 (`lem:batched_extension`, `main.tex:449-464`) -/

/-- Counterexample for `## Formalization Notes` (Lemma 4 endpoint boundary cases,
`main.tex:457-464`): on $T = \mathtt{abbbc}$, $i = 4$ ($Y = \mathtt{abbb}$), group $r = 1$ is
$G = \langle 2, 1, 2 \rangle$ ($s_1 = 2, s_2 = 3, d = 1, t = 2$).
- With $Z = \mathtt{a}$: $\alpha = 0, \beta = 1$, no $j < 2$ satisfies $s_j + \alpha = s_t + \beta$,
  yet $\mathrm{Ext}(s_2) = 5 \ne 3 = s_2 + 2 \min(\alpha, \beta + 0 \cdot d)$.
- With $Z = \mathtt{ba}$: $\alpha = 2, \beta = 0$, no $j < 2$ has $s_j + \alpha = s_t + \beta$,
  yet $\mathrm{Ext}(s_1) = 6 \ne 4 = s_1 + 2 \min(\alpha, \beta + 1 \cdot d)$. -/
theorem batched_extension_literal_counterexample :
    let T : List Char := ['a', 'b', 'b', 'b', 'c']
    let Y : List Char := T.take 4
    let gs := palGroups T 4
    ∃ (hr : 1 < gs.length),
      let G := gs[1]'hr
      G.count = 2 ∧
      (let Z1 : List Char := ['a']
       let α1 := extLcp Y Z1 G.start
       let β1 := extLcp Y Z1 G.last
       (∀ j < G.count, G.elem j + α1 ≠ G.last + β1) ∧
       extLen Y Z1 (G.elem 1) ≠ G.elem 1 + 2 * min α1 (β1 + (G.count - 1 - 1) * G.diff)) ∧
      (let Z2 : List Char := ['b', 'a']
       let α2 := extLcp Y Z2 G.start
       let β2 := extLcp Y Z2 G.last
       (∀ j < G.count, G.elem j + α2 ≠ G.last + β2) ∧
       extLen Y Z2 (G.elem 0) ≠ G.elem 0 + 2 * min α2 (β2 + (G.count - 1 - 0) * G.diff)) := by
  have hmax : maxPalEnd ['a', 'b', 'b', 'b', 'c'] 4 = [1, 2, 3] := by
    have hmem : ∀ s, s ∈ maxPalEnd ['a', 'b', 'b', 'b', 'c'] 4 ↔ s = 1 ∨ s = 2 ∨ s = 3 := by
      intro s
      rw [mem_maxPalEnd_iff]
      constructor
      · intro h
        have h1 := h.1; have h2 := h.2.1
        have h4 : s ≠ 4 := by
          intro hs; subst hs
          have := List.Palindrome.reverse_eq h.2.2.2.1
          simp at this
        omega
      · rintro (rfl | rfl | rfl) <;> decide
    have hinc := pairwise_lt_maxPalEnd ['a', 'b', 'b', 'b', 'c'] 4
    have hperm : (maxPalEnd ['a', 'b', 'b', 'b', 'c'] 4).Perm [1, 2, 3] :=
      (List.perm_ext_iff_of_nodup (hinc.imp ne_of_lt) (by decide)).mpr (fun x => by simp [hmem x])
    have hlen : (maxPalEnd ['a', 'b', 'b', 'b', 'c'] 4).length = 3 := hperm.length_eq
    match hS : maxPalEnd ['a', 'b', 'b', 'b', 'c'] 4 with
    | [a, b, c] =>
      rw [hS] at hinc hmem
      have h1 := (hmem a).mp (by simp)
      have h2 := (hmem b).mp (by simp)
      have h3 := (hmem c).mp (by simp)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hinc
      obtain ⟨⟨hab, _⟩, hbc, _⟩ := hinc
      have : a = 1 ∧ b = 2 ∧ c = 3 := by omega
      rcases this with ⟨rfl, rfl, rfl⟩; rfl
    | [] => rw [hS] at hlen; simp at hlen
    | [_] => rw [hS] at hlen; simp at hlen
    | [_, _] => rw [hS] at hlen; simp at hlen
    | _ :: _ :: _ :: _ :: _ => rw [hS] at hlen; simp at hlen
  have hgs : palGroups ['a', 'b', 'b', 'b', 'c'] 4 = [⟨1, 0, 1⟩, ⟨2, 1, 2⟩] := by
    have hflat : (palGroups ['a', 'b', 'b', 'b', 'c'] 4).flatMap PalGroup.elems = [1, 2, 3] := by
      rw [palGroups_flatMap_elems, hmax]
    have hne : palGroups ['a', 'b', 'b', 'b', 'c'] 4 ≠ [] := by
      intro h0; rw [h0] at hflat; simp at hflat
    have hcnt := palGroups_count_pos ['a', 'b', 'b', 'b', 'c'] 4
    obtain ⟨h0d, h0c, hadj⟩ := palGroups_head_and_adj ['a', 'b', 'b', 'b', 'c'] 4 hne
    have hsum_len : ((palGroups ['a', 'b', 'b', 'b', 'c'] 4).map PalGroup.count).sum = 3 := by
      have h := congrArg List.length hflat
      rw [List.length_flatMap] at h
      have hmap : ((palGroups ['a', 'b', 'b', 'b', 'c'] 4).map (fun G => G.elems.length)) =
          (palGroups ['a', 'b', 'b', 'b', 'c'] 4).map PalGroup.count :=
        List.map_congr_left (fun G _ => G.length_elems)
      simpa [hmap] using h
    suffices hL : ∀ L : List PalGroup,
        L.flatMap PalGroup.elems = [1, 2, 3] →
        (hne : L ≠ []) →
        (∀ G ∈ L, 1 ≤ G.count) →
        (L.head hne).diff = 0 →
        (L.head hne).count = 1 →
        (∀ r (hr : r + 1 < L.length),
          (L[r + 1]'hr).diff = (L[r + 1]'hr).start - (L[r]'(by omega)).last ∧
          (L[r]'(by omega)).last < (L[r + 1]'hr).start ∧
          (L[r + 1]'hr).diff ≠ (L[r]'(by omega)).diff) →
        (L.map PalGroup.count).sum = 3 →
        L = [⟨1, 0, 1⟩, ⟨2, 1, 2⟩] from
      hL _ hflat hne hcnt h0d h0c hadj hsum_len
    intro L hflat hne hcnt h0d h0c hadj hsum_len
    cases L with
    | nil => exact absurd rfl hne
    | cons g0 rest1 =>
      simp only [List.head_cons] at h0d h0c
      cases rest1 with
      | nil => simp at h0c hsum_len; omega
      | cons g1 rest2 =>
        cases rest2 with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero] at hsum_len
          have hg1c : g1.count = 2 := by omega
          have h01 := hadj 0 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, PalGroup.last_eq, h0c, h0d,
            Nat.sub_self, Nat.zero_mul, Nat.add_zero] at h01
          have hr1 : List.range 1 = [0] := rfl
          have hr2 : List.range 2 = [0, 1] := rfl
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, PalGroup.elems_eq,
            h0c, hg1c, hr1, hr2, List.map_cons, List.map_nil, PalGroup.elem_eq, Nat.zero_mul,
            Nat.add_zero, Nat.one_mul, List.cons_append, List.nil_append, List.cons.injEq,
            and_true] at hflat
          rcases hflat with ⟨hs0, hs1, hlast1⟩
          have hd1 : g1.diff = 1 := by omega
          cases g0; cases g1; simp_all
        | cons g2 rest3 =>
          simp only [List.map_cons, List.sum_cons] at hsum_len
          have hc1 := hcnt g1 (by simp)
          have hc2 := hcnt g2 (by simp)
          have hrest0 : (rest3.map PalGroup.count).sum = 0 := by omega
          have hrest_nil : rest3 = [] := by
            cases rest3 with
            | nil => rfl
            | cons g3 _ =>
              have hc3 := hcnt g3 (by simp)
              simp at hrest0; omega
          subst hrest_nil
          have hc1' : g1.count = 1 := by omega
          have hc2' : g2.count = 1 := by omega
          have h01 := hadj 0 (by simp)
          have h12 := hadj 1 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, PalGroup.last_eq, h0c, hc1',
            Nat.sub_self, Nat.zero_mul, Nat.add_zero] at h01 h12
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, PalGroup.elems_eq,
            h0c, hc1', hc2', List.range_one, List.map_singleton, PalGroup.elem_eq, Nat.zero_mul,
            Nat.add_zero, List.singleton_append, List.cons.injEq, and_true] at hflat
          omega
  refine ⟨by rw [hgs]; simp, ?_, ?_, ?_⟩
  · simp [hgs]
  · have hG : (palGroups ['a', 'b', 'b', 'b', 'c'] 4)[1]'(by rw [hgs]; simp) = ⟨2, 1, 2⟩ := by
      simp [hgs]
    dsimp only
    rw [hG]
    simp only [PalGroup.elem_eq, PalGroup.last_eq, extLen_eq, extLcp_eq]
    constructor
    · intro j hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
        simp [List.lcpLen_cons_cons]
    · simp [List.lcpLen_cons_cons]
  · have hG : (palGroups ['a', 'b', 'b', 'b', 'c'] 4)[1]'(by rw [hgs]; simp) = ⟨2, 1, 2⟩ := by
      simp [hgs]
    dsimp only
    rw [hG]
    simp only [PalGroup.elem_eq, PalGroup.last_eq, extLen_eq, extLcp_eq]
    constructor
    · intro j hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
        simp [List.lcpLen_cons_cons]
    · simp [List.lcpLen_cons_cons]

/-- Exact formula for the maximum extension length over an arithmetic progression group `G`
given `α = extLcp Y Z G.start`, `β = extLcp Y Z G.last`, and
`γ = extLcp Y Z (G.elem (G.count - 1 - (α - β) / G.diff))`. -/
def batchedGroupMaxVal (G : PalGroup) (α β γ : ℕ) : ℕ :=
  if G.count ≤ 1 ∨ G.diff = 0 then G.start + 2 * α
  else if α ≤ β then G.last + 2 * β
  else if (G.count - 1) * G.diff ≤ α - β then G.start + 2 * α
  else
    let q := (α - β) / G.diff
    let jHi := G.count - 1 - q
    if (α - β) % G.diff = 0 then
      G.elem jHi + 2 * γ
    else
      max (G.elem jHi + 2 * (β + q * G.diff)) (G.elem (jHi - 1) + 2 * α)

theorem batchedGroupMaxVal_of_singleton {G : PalGroup} (h : G.count ≤ 1 ∨ G.diff = 0)
    (α β γ : ℕ) :
    batchedGroupMaxVal G α β γ = G.start + 2 * α := by
  simp only [batchedGroupMaxVal, h, ↓reduceIte]

/-- Core engine for **Lemma 4** (`lem:batched_extension`, `main.tex:449-464`) on any periodic
progression group `G` (applies uniformly to both `G_r` and `extendedGroup G_r`):
1. For every strictly interior `j` (`0 < j`, `j + 1 < G.count`) with
   `G.elem j + α ≠ G.last + β`, we have `extLcp Y Z (G.elem j) = min α (β + (t - 1 - j) * d)`.
2. If an interior index `h` (`0 < h`, `h + 1 < G.count`) satisfies `G.elem h + α = G.last + β`,
   then `G.elem h` maximizes `extLen Y Z` over all elements of `G`.
3. `batchedGroupMaxVal G α β γ` equals the exact maximum of `extLen Y Z s` over `s ∈ G.elems`. -/
theorem batched_extension_of_periodic {α : Type*} [DecidableEq α] {Y Z u v : List α}
    {G : PalGroup} {p : ℕ} (hcnt : 1 ≤ G.count) (hd : 0 < G.diff)
    (huv_len : (u ++ v).length = G.diff) (hlast_le : G.last ≤ Y.length)
    (hrep : Y.extract (Y.length - G.last) Y.length =
      (List.replicate (p + G.count - 1) (u ++ v)).flatten ++ u) :
    let α0 := extLcp Y Z G.start
    let β0 := extLcp Y Z G.last
    let γ0 := extLcp Y Z (G.elem (G.count - 1 - (α0 - β0) / G.diff))
    (∀ j, 0 < j → j + 1 < G.count → G.elem j + α0 ≠ G.last + β0 →
      extLcp Y Z (G.elem j) = min α0 (β0 + (G.count - 1 - j) * G.diff) ∧
      extLen Y Z (G.elem j) = G.elem j + 2 * min α0 (β0 + (G.count - 1 - j) * G.diff)) ∧
    (∀ h, 0 < h → h + 1 < G.count → G.elem h + α0 = G.last + β0 →
      ∀ j < G.count, extLen Y Z (G.elem j) ≤ extLen Y Z (G.elem h)) ∧
    (∃ s ∈ G.elems, extLen Y Z s = batchedGroupMaxVal G α0 β0 γ0) ∧
    (∀ s ∈ G.elems, extLen Y Z s ≤ batchedGroupMaxVal G α0 β0 γ0) := by
  dsimp only
  set w := (u ++ v).reverse
  set R := (Y.take (Y.length - G.last)).reverse
  have hw_len : w.length = G.diff := by dsimp only [w]; rw [List.length_reverse, huv_len]
  have hw_pos : 0 < w.length := by omega
  set pR := lcpPer w R
  set pZ := lcpPer w Z
  have hrev_j : ∀ j < G.count,
      extLcp Y Z (G.elem j) = List.lcpLen ((List.replicate (G.count - 1 - j) w).flatten ++ R) Z :=
    fun j hj => by
      rw [extLcp_eq, take_reverse_eq_replicate_append hcnt huv_len hlast_le hrep hj]
  have hp_j : ∀ j < G.count,
      lcpPer w ((List.replicate (G.count - 1 - j) w).flatten ++ R) =
        (G.count - 1 - j) * G.diff + pR := fun j _ => by
    rw [lcpPer_replicate_append hw_pos, hw_len]
  have hultra_ge : ∀ j < G.count,
      min ((G.count - 1 - j) * G.diff + pR) pZ ≤ extLcp Y Z (G.elem j) := fun j hj => by
    rw [hrev_j j hj]
    simpa only [hp_j j hj] using (lcpLen_ultrametric (w := w)
      (A := (List.replicate (G.count - 1 - j) w).flatten ++ R) (Z := Z)).1
  have hultra_eq : ∀ j < G.count, (G.count - 1 - j) * G.diff + pR ≠ pZ →
      extLcp Y Z (G.elem j) = min ((G.count - 1 - j) * G.diff + pR) pZ := fun j hj hne => by
    rw [hrev_j j hj]
    have h := (lcpLen_ultrametric (w := w)
      (A := (List.replicate (G.count - 1 - j) w).flatten ++ R) (Z := Z)).2
    rw [hp_j j hj] at h
    exact h hne
  have hα_def : extLcp Y Z G.start = extLcp Y Z (G.elem 0) := by rw [PalGroup.elem_zero]
  have hβ_def : extLcp Y Z G.last = extLcp Y Z (G.elem (G.count - 1)) := by
    rw [PalGroup.elem_last]
  have hα_ge : min ((G.count - 1) * G.diff + pR) pZ ≤ extLcp Y Z G.start := by
    rw [hα_def]; simpa using hultra_ge 0 (by omega)
  have hβ_ge : min pR pZ ≤ extLcp Y Z G.last := by
    rw [hβ_def]; simpa using hultra_ge (G.count - 1) (by omega)
  have hα_eq_of : (G.count - 1) * G.diff + pR ≠ pZ →
      extLcp Y Z G.start = min ((G.count - 1) * G.diff + pR) pZ := fun hne => by
    rw [hα_def]; simpa using hultra_eq 0 (by omega) (by simpa using hne)
  have hβ_eq_of : pR ≠ pZ → extLcp Y Z G.last = min pR pZ := fun hne => by
    rw [hβ_def]; simpa using hultra_eq (G.count - 1) (by omega) (by simpa using hne)
  have hpart1 : ∀ j, 0 < j → j + 1 < G.count →
      G.elem j + extLcp Y Z G.start ≠ G.last + extLcp Y Z G.last →
      extLcp Y Z (G.elem j) =
        min (extLcp Y Z G.start) (extLcp Y Z G.last + (G.count - 1 - j) * G.diff) := by
    intro j hj0 hj1 hne_sum
    have hmul_lt1 : (G.count - 1 - j) * G.diff < (G.count - 1) * G.diff :=
      Nat.mul_lt_mul_of_pos_right (by omega) hd
    have hmul_pos : 0 < (G.count - 1 - j) * G.diff := Nat.mul_pos (by omega) hd
    have hne_mj : (G.count - 1 - j) * G.diff + pR ≠ pZ := by
      intro heq
      have hαv : extLcp Y Z G.start = pZ := by rw [hα_eq_of (by omega)]; omega
      have hβv : extLcp Y Z G.last = pR := by rw [hβ_eq_of (by omega)]; omega
      apply hne_sum
      rw [hαv, hβv, PalGroup.elem_eq, PalGroup.last_eq, ← heq]
      have : j * G.diff + (G.count - 1 - j) * G.diff = (G.count - 1) * G.diff := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    rw [hultra_eq j (by omega) hne_mj]
    by_cases h0 : (G.count - 1) * G.diff + pR = pZ
    · have hβv : extLcp Y Z G.last = pR := by rw [hβ_eq_of (by omega)]; omega
      rw [hβv]; omega
    · by_cases ht : pR = pZ
      · have hαv : extLcp Y Z G.start = pZ := by rw [hα_eq_of (by omega)]; omega
        rw [hαv]; omega
      · rw [hα_eq_of h0, hβ_eq_of ht]; omega
  have hpart2 : ∀ h, 0 < h → h + 1 < G.count →
      G.elem h + extLcp Y Z G.start = G.last + extLcp Y Z G.last →
      ∀ j < G.count, extLen Y Z (G.elem j) ≤ extLen Y Z (G.elem h) := by
    intro h hh0 hh1 heq_sum j hj
    have hmul_lt1 : (G.count - 1 - h) * G.diff < (G.count - 1) * G.diff :=
      Nat.mul_lt_mul_of_pos_right (by omega) hd
    have hmul_pos : 0 < (G.count - 1 - h) * G.diff := Nat.mul_pos (by omega) hd
    have hgap_h : G.last - G.elem h = (G.count - 1 - h) * G.diff := by
      rw [PalGroup.last_eq, PalGroup.elem_eq, Nat.sub_mul (G.count - 1) h G.diff]
      have := Nat.mul_le_mul_right G.diff (show h ≤ G.count - 1 by omega)
      omega
    have hα_gt_β : extLcp Y Z G.last < extLcp Y Z G.start := by
      have : G.elem h < G.last := by
        rw [PalGroup.elem_eq, PalGroup.last_eq]
        have := Nat.mul_lt_mul_of_pos_right (show h < G.count - 1 by omega) hd
        omega
      omega
    have hnot0 : (G.count - 1) * G.diff + pR ≠ pZ := by
      intro h0
      have hβv : extLcp Y Z G.last = pR := by rw [hβ_eq_of (by omega)]; omega
      omega
    have hnott : pR ≠ pZ := by
      intro ht
      have hαv : extLcp Y Z G.start = pZ := by rw [hα_eq_of (by omega)]; omega
      omega
    have hαv := hα_eq_of hnot0
    have hβv := hβ_eq_of hnott
    have hmh_eq : (G.count - 1 - h) * G.diff + pR = pZ := by omega
    have heh_ge : pZ ≤ extLcp Y Z (G.elem h) := by
      have := hultra_ge h (by omega); omega
    by_cases hjh : j = h
    · subst hjh; exact le_rfl
    · have hmj_ne : (G.count - 1 - j) * G.diff + pR ≠ pZ := by
        intro heq
        have heq_mul : (G.count - 1 - j) * G.diff = (G.count - 1 - h) * G.diff := by omega
        have := Nat.eq_of_mul_eq_mul_right hd heq_mul
        omega
      rw [extLen_eq, extLen_eq, hultra_eq j hj hmj_ne]
      rcases lt_or_gt_of_ne hjh with hlt | hgt
      · have hle_elem : G.elem j ≤ G.elem h := by
          rw [PalGroup.elem_eq, PalGroup.elem_eq]
          have := Nat.mul_le_mul_right G.diff (Nat.le_of_lt hlt)
          omega
        omega
      · have hmul_sub : (G.count - 1 - j) * G.diff < (G.count - 1 - h) * G.diff :=
          Nat.mul_lt_mul_of_pos_right (by omega) hd
        have heq_diff : G.elem j - G.elem h = (j - h) * G.diff := by
          rw [PalGroup.elem_eq, PalGroup.elem_eq, Nat.sub_mul j h G.diff]
          have := Nat.mul_le_mul_right G.diff (Nat.le_of_lt hgt)
          omega
        have heq_m : (G.count - 1 - h) * G.diff - (G.count - 1 - j) * G.diff =
            (j - h) * G.diff := by
          rw [← Nat.sub_mul]; congr 1; omega
        have hle_elem : G.elem h ≤ G.elem j := by
          rw [PalGroup.elem_eq, PalGroup.elem_eq]
          have := Nat.mul_le_mul_right G.diff (Nat.le_of_lt hgt)
          omega
        omega
  have hpart3 : (∃ s ∈ G.elems,
      extLen Y Z s = batchedGroupMaxVal G (extLcp Y Z G.start) (extLcp Y Z G.last)
        (extLcp Y Z (G.elem (G.count - 1 -
          (extLcp Y Z G.start - extLcp Y Z G.last) / G.diff)))) ∧
      (∀ s ∈ G.elems,
        extLen Y Z s ≤ batchedGroupMaxVal G (extLcp Y Z G.start) (extLcp Y Z G.last)
          (extLcp Y Z (G.elem (G.count - 1 -
            (extLcp Y Z G.start - extLcp Y Z G.last) / G.diff)))) := by
    by_cases hsing : G.count ≤ 1
    · rw [batchedGroupMaxVal_of_singleton (Or.inl hsing)]
      refine ⟨⟨G.start, PalGroup.start_mem_elems hcnt, by rw [extLen_eq]⟩, ?_⟩
      intro s hs
      obtain ⟨j, hj, rfl⟩ := (PalGroup.mem_elems_iff G s).mp hs
      have hj0 : j = 0 := by omega
      subst hj0; rw [PalGroup.elem_zero, extLen_eq]
    · have ht2 : 2 ≤ G.count := by omega
      have hmul_full_pos : 0 < (G.count - 1) * G.diff := Nat.mul_pos (by omega) hd
      unfold batchedGroupMaxVal
      simp only [show ¬(G.count ≤ 1 ∨ G.diff = 0) by omega, ↓reduceIte]
      split_ifs with hαβ hbig hdiv
      · refine ⟨⟨G.last, PalGroup.last_mem_elems hcnt, by rw [extLen_eq]⟩, ?_⟩
        intro s hs
        obtain ⟨j, hj, rfl⟩ := (PalGroup.mem_elems_iff G s).mp hs
        by_cases hjL : j = G.count - 1
        · subst hjL; rw [PalGroup.elem_last, extLen_eq]
        · have hne0 : (G.count - 1) * G.diff + pR ≠ pZ := by
            intro h0
            have hβv : extLcp Y Z G.last = pR := by rw [hβ_eq_of (by omega)]; omega
            omega
          have hαv := hα_eq_of hne0
          have hne_j : (G.count - 1 - j) * G.diff + pR ≠ pZ := by
            by_cases hj0 : j = 0
            · subst hj0; simpa using hne0
            · intro heq
              have h1 : 0 < (G.count - 1 - j) * G.diff := Nat.mul_pos (by omega) hd
              have hβv : extLcp Y Z G.last = pR := by rw [hβ_eq_of (by omega)]; omega
              have h2 : (G.count - 1 - j) * G.diff < (G.count - 1) * G.diff :=
                Nat.mul_lt_mul_of_pos_right (by omega) hd
              omega
          rw [extLen_eq, hultra_eq j hj hne_j]
          have hle_elem : G.elem j ≤ G.last := by
            rw [PalGroup.elem_eq, PalGroup.last_eq]
            have := Nat.mul_le_mul_right G.diff (show j ≤ G.count - 1 by omega)
            omega
          have hmul_le : (G.count - 1 - j) * G.diff ≤ (G.count - 1) * G.diff :=
            Nat.mul_le_mul_right G.diff (by omega)
          omega
      · refine ⟨⟨G.start, PalGroup.start_mem_elems hcnt, by rw [extLen_eq]⟩, ?_⟩
        intro s hs
        obtain ⟨j, hj, rfl⟩ := (PalGroup.mem_elems_iff G s).mp hs
        by_cases hj0 : j = 0
        · subst hj0; rw [PalGroup.elem_zero, extLen_eq]
        · have hnet : pR ≠ pZ := by
            intro ht
            have hαv : extLcp Y Z G.start = pZ := by rw [hα_eq_of (by omega)]; omega
            omega
          have hβv := hβ_eq_of hnet
          have hne_j : (G.count - 1 - j) * G.diff + pR ≠ pZ := by
            intro heq
            have h1 : (G.count - 1 - j) * G.diff < (G.count - 1) * G.diff :=
              Nat.mul_lt_mul_of_pos_right (by omega) hd
            have hαv : extLcp Y Z G.start = pZ := by rw [hα_eq_of (by omega)]; omega
            omega
          rw [extLen_eq, hultra_eq j hj hne_j]
          have hmul_sum : j * G.diff + (G.count - 1 - j) * G.diff = (G.count - 1) * G.diff := by
            rw [← Nat.add_mul]; congr 1; omega
          rw [PalGroup.elem_eq]
          omega
      · have hdm : G.diff * ((extLcp Y Z G.start - extLcp Y Z G.last) / G.diff) =
            extLcp Y Z G.start - extLcp Y Z G.last := by
          have h := Nat.div_add_mod (extLcp Y Z G.start - extLcp Y Z G.last) G.diff
          rw [hdiv, Nat.add_zero] at h
          exact h
        have hq_lt : (extLcp Y Z G.start - extLcp Y Z G.last) / G.diff < G.count - 1 := by
          by_contra hge
          have hmul := Nat.mul_le_mul_right G.diff
            (show G.count - 1 ≤ (extLcp Y Z G.start - extLcp Y Z G.last) / G.diff by omega)
          rw [Nat.mul_comm] at hdm
          omega
        have hq_pos : 0 < (extLcp Y Z G.start - extLcp Y Z G.last) / G.diff := by
          by_contra h0
          have hq0 : (extLcp Y Z G.start - extLcp Y Z G.last) / G.diff = 0 :=
            Nat.eq_zero_of_not_pos h0
          rw [hq0, Nat.mul_zero] at hdm
          omega
        set q := (extLcp Y Z G.start - extLcp Y Z G.last) / G.diff
        set jHi := G.count - 1 - q
        have hjHi_mem : G.elem jHi ∈ G.elems :=
          (PalGroup.mem_elems_iff G _).mpr ⟨jHi, by dsimp only [jHi]; omega, rfl⟩
        have heq_sum : G.elem jHi + extLcp Y Z G.start = G.last + extLcp Y Z G.last := by
          have hgap_q : G.last = G.elem jHi + q * G.diff := by
            rw [PalGroup.elem_eq, PalGroup.last_eq]
            have hmul_sum : jHi * G.diff + q * G.diff = (G.count - 1) * G.diff := by
              rw [← Nat.add_mul]; congr 1; dsimp only [jHi]; omega
            omega
          rw [Nat.mul_comm] at hdm
          omega
        refine ⟨⟨G.elem jHi, hjHi_mem, by rw [extLen_eq]⟩, ?_⟩
        intro s hs
        obtain ⟨j, hj, rfl⟩ := (PalGroup.mem_elems_iff G s).mp hs
        rw [← extLen_eq]
        exact hpart2 jHi (by dsimp only [jHi]; omega) (by dsimp only [jHi]; omega) heq_sum j hj
      · have hdm : G.diff * ((extLcp Y Z G.start - extLcp Y Z G.last) / G.diff) +
            (extLcp Y Z G.start - extLcp Y Z G.last) % G.diff =
            extLcp Y Z G.start - extLcp Y Z G.last :=
          Nat.div_add_mod (extLcp Y Z G.start - extLcp Y Z G.last) G.diff
        have hmod_lt : (extLcp Y Z G.start - extLcp Y Z G.last) % G.diff < G.diff :=
          Nat.mod_lt _ hd
        have hq_lt : (extLcp Y Z G.start - extLcp Y Z G.last) / G.diff < G.count - 1 := by
          by_contra hge
          have hmul := Nat.mul_le_mul_right G.diff
            (show G.count - 1 ≤ (extLcp Y Z G.start - extLcp Y Z G.last) / G.diff by omega)
          rw [Nat.mul_comm] at hdm
          omega
        have hne_all : ∀ j < G.count, (G.count - 1 - j) * G.diff + pR ≠ pZ := by
          intro j hj heq
          by_cases hj0 : j = 0
          · subst hj0
            rw [Nat.sub_zero] at heq
            have hβv : extLcp Y Z G.last = pR := by rw [hβ_eq_of (by omega)]; omega
            omega
          · by_cases hjt : j = G.count - 1
            · subst hjt
              rw [Nat.sub_self, Nat.zero_mul, Nat.zero_add] at heq
              have hαv : extLcp Y Z G.start = pZ := by rw [hα_eq_of (by omega)]; omega
              omega
            · have h1 : 0 < (G.count - 1 - j) * G.diff := Nat.mul_pos (by omega) hd
              have h2 : (G.count - 1 - j) * G.diff < (G.count - 1) * G.diff :=
                Nat.mul_lt_mul_of_pos_right (by omega) hd
              have hαv : extLcp Y Z G.start = pZ := by rw [hα_eq_of (by omega)]; omega
              have hβv : extLcp Y Z G.last = pR := by rw [hβ_eq_of (by omega)]; omega
              have hdiv_zero : (extLcp Y Z G.start - extLcp Y Z G.last) % G.diff = 0 := by
                rw [show extLcp Y Z G.start - extLcp Y Z G.last = (G.count - 1 - j) * G.diff
                  by omega, Nat.mul_mod_left]
              exact hdiv hdiv_zero
        have hαv : extLcp Y Z G.start = min ((G.count - 1) * G.diff + pR) pZ :=
          hα_eq_of (by simpa using hne_all 0 (by omega))
        have hβv : extLcp Y Z G.last = min pR pZ :=
          hβ_eq_of (by simpa using hne_all (G.count - 1) (by omega))
        have he_all : ∀ j < G.count,
            extLcp Y Z (G.elem j) =
              min (extLcp Y Z G.start) (extLcp Y Z G.last + (G.count - 1 - j) * G.diff) := by
          intro j hj
          rw [hultra_eq j hj (hne_all j hj), hαv, hβv]
          have hle_m : (G.count - 1 - j) * G.diff ≤ (G.count - 1) * G.diff :=
            Nat.mul_le_mul_right G.diff (by omega)
          omega
        set q := (extLcp Y Z G.start - extLcp Y Z G.last) / G.diff
        set jHi := G.count - 1 - q
        have hjHi_lt : jHi < G.count := by
          dsimp only [jHi]
          rw [Nat.sub_sub]
          exact Nat.sub_lt (by omega) (Nat.add_pos_left Nat.zero_lt_one q)
        have hjLo_lt : jHi - 1 < G.count := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjHi_lt
        have hjHi_val : extLen Y Z (G.elem jHi) =
            G.elem jHi + 2 * (extLcp Y Z G.last + q * G.diff) := by
          rw [extLen_eq, he_all jHi hjHi_lt, show G.count - 1 - jHi = q by dsimp only [jHi]; omega]
          rw [Nat.mul_comm] at hdm
          have : extLcp Y Z G.last + q * G.diff ≤ extLcp Y Z G.start := by omega
          rw [Nat.min_eq_right this]
        have hq_lt' : q < G.count - 1 := hq_lt
        have hjLo_val : extLen Y Z (G.elem (jHi - 1)) =
            G.elem (jHi - 1) + 2 * extLcp Y Z G.start := by
          rw [extLen_eq, he_all (jHi - 1) hjLo_lt,
            show G.count - 1 - (jHi - 1) = q + 1 by dsimp only [jHi]; omega,
            Nat.add_mul, Nat.one_mul]
          rw [Nat.mul_comm] at hdm
          have : extLcp Y Z G.start ≤ extLcp Y Z G.last + (q * G.diff + G.diff) := by omega
          rw [Nat.min_eq_left this]
        constructor
        · rcases le_total (G.elem jHi + 2 * (extLcp Y Z G.last + q * G.diff))
            (G.elem (jHi - 1) + 2 * extLcp Y Z G.start) with hle | hge
          · refine ⟨G.elem (jHi - 1), (PalGroup.mem_elems_iff G _).mpr ⟨jHi - 1, hjLo_lt, rfl⟩, ?_⟩
            rw [hjLo_val, Nat.max_eq_right hle]
          · refine ⟨G.elem jHi, (PalGroup.mem_elems_iff G _).mpr ⟨jHi, hjHi_lt, rfl⟩, ?_⟩
            rw [hjHi_val, Nat.max_eq_left hge]
        · intro s hs
          obtain ⟨j, hj, rfl⟩ := (PalGroup.mem_elems_iff G s).mp hs
          rw [extLen_eq, he_all j hj]
          by_cases hj_le : j ≤ jHi - 1
          · refine le_trans ?_ (Nat.le_max_right
              (G.elem jHi + 2 * (extLcp Y Z G.last + q * G.diff))
              (G.elem (jHi - 1) + 2 * extLcp Y Z G.start))
            have hle_elem : G.elem j ≤ G.elem (jHi - 1) := by
              rw [PalGroup.elem_eq, PalGroup.elem_eq]
              have := Nat.mul_le_mul_right G.diff hj_le
              omega
            omega
          · refine le_trans ?_ (Nat.le_max_left
              (G.elem jHi + 2 * (extLcp Y Z G.last + q * G.diff))
              (G.elem (jHi - 1) + 2 * extLcp Y Z G.start))
            have hj_ge : jHi ≤ j := by dsimp only [jHi] at hj_le ⊢; omega
            have hsub1 : G.elem j - G.elem jHi = (j - jHi) * G.diff := by
              rw [PalGroup.elem_eq, PalGroup.elem_eq, Nat.sub_mul j jHi G.diff]
              have := Nat.mul_le_mul_right G.diff hj_ge
              omega
            have hsub2 : q * G.diff - (G.count - 1 - j) * G.diff = (j - jHi) * G.diff := by
              rw [← Nat.sub_mul]; congr 1; dsimp only [jHi]; omega
            have hle_m : (G.count - 1 - j) * G.diff ≤ q * G.diff :=
              Nat.mul_le_mul_right G.diff (by dsimp only [jHi] at hj_ge ⊢; omega)
            have hle_elem : G.elem jHi ≤ G.elem j := by
              rw [PalGroup.elem_eq, PalGroup.elem_eq]
              have := Nat.mul_le_mul_right G.diff hj_ge
              omega
            omega
  refine ⟨fun j hj0 hj1 hne => ?_, hpart2, hpart3.1, hpart3.2⟩
  have h1 := hpart1 j hj0 hj1 hne
  exact ⟨h1, by rw [extLen_eq, h1]⟩

/-- **Lemma 4** (`lem:batched_extension`, `main.tex:449-464`) specialized to any group
`G = (palGroups T i)[r]` (`r < (palGroups T i).length`, including `r = 0`). -/
theorem batched_extension_palGroup {α : Type*} [DecidableEq α] (T : List α) (i : ℕ)
    (hi : i ≤ T.length) (Z : List α) (r : ℕ) (hr : r < (palGroups T i).length) :
    let Y := T.take i
    let G := (palGroups T i)[r]
    let α0 := extLcp Y Z G.start
    let β0 := extLcp Y Z G.last
    let γ0 := extLcp Y Z (G.elem (G.count - 1 - (α0 - β0) / G.diff))
    (∀ j, 0 < j → j + 1 < G.count → G.elem j + α0 ≠ G.last + β0 →
      extLen Y Z (G.elem j) = G.elem j + 2 * min α0 (β0 + (G.count - 1 - j) * G.diff)) ∧
    (∃ s ∈ G.elems, extLen Y Z s = batchedGroupMaxVal G α0 β0 γ0) ∧
    (∀ s ∈ G.elems, extLen Y Z s ≤ batchedGroupMaxVal G α0 β0 γ0) := by
  dsimp only
  have hcnt : 1 ≤ ((palGroups T i)[r]'hr).count :=
    palGroups_count_pos T i _ (List.getElem_mem hr)
  have hne : palGroups T i ≠ [] := List.ne_nil_of_length_pos (by omega)
  by_cases hr0 : r = 0
  · subst hr0
    obtain ⟨h0d, h0c, _⟩ := palGroups_head_and_adj T i hne
    have hc1 : ((palGroups T i)[0]'hr).count = 1 := by rwa [← List.head_eq_getElem_zero]
    have hd0 : ((palGroups T i)[0]'hr).diff = 0 := by rwa [← List.head_eq_getElem_zero]
    rw [batchedGroupMaxVal_of_singleton (Or.inr hd0)]
    refine ⟨fun j hj0 hj1 _ => by omega,
      ⟨((palGroups T i)[0]'hr).start, PalGroup.start_mem_elems hcnt, by rw [extLen_eq]⟩, ?_⟩
    intro s hs
    obtain ⟨j, hj, rfl⟩ := (PalGroup.mem_elems_iff _ s).mp hs
    have hj0 : j = 0 := by omega
    subst hj0; rw [PalGroup.elem_zero, extLen_eq]
  · have hr_pos : 0 < r := by omega
    have hd_pos : 0 < ((palGroups T i)[r]'hr).diff := palGroups_diff_pos_of_pos T i r hr_pos hr
    have hfact := palGroup_uv_factorization T i r hr_pos hr
    dsimp only at hfact
    obtain ⟨u, v, _, _, _, huv_len, _, _, hGj⟩ := hfact
    have hlast_mem : IsMaxPalEnd T i ((palGroups T i)[r]'hr).last :=
      mem_maxPalEnd_iff.mp (mem_maxPalEnd_of_mem_palGroup hr (PalGroup.last_mem_elems hcnt))
    have hlast_le : ((palGroups T i)[r]'hr).last ≤ (T.take i).length := by
      rw [List.length_take_of_le hi]; exact hlast_mem.2.1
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
    have hmain := batched_extension_of_periodic (Z := Z) hcnt hd_pos huv_len hlast_le hrep_last
    dsimp only at hmain
    exact ⟨fun j hj0 hj1 hne => (hmain.1 j hj0 hj1 hne).2, hmain.2.2.1, hmain.2.2.2⟩

/-- **Lemma 4** (`lem:batched_extension`) specialized to the extended group
`G' = extendedGroup ((palGroups T i)[r])` (`r < (palGroups T i).length`). -/
theorem batched_extension_extendedGroup {α : Type*} [DecidableEq α] (T : List α) (i : ℕ)
    (hi : i ≤ T.length) (Z : List α) (r : ℕ) (hr : r < (palGroups T i).length) :
    let Y := T.take i
    let G' := extendedGroup ((palGroups T i)[r])
    let α0 := extLcp Y Z G'.start
    let β0 := extLcp Y Z G'.last
    let γ0 := extLcp Y Z (G'.elem (G'.count - 1 - (α0 - β0) / G'.diff))
    (∃ s ∈ G'.elems, extLen Y Z s = batchedGroupMaxVal G' α0 β0 γ0) ∧
    (∀ s ∈ G'.elems, extLen Y Z s ≤ batchedGroupMaxVal G' α0 β0 γ0) := by
  dsimp only
  have hne : palGroups T i ≠ [] := List.ne_nil_of_length_pos (by omega)
  by_cases hr0 : r = 0
  · subst hr0
    obtain ⟨h0d, _, _⟩ := palGroups_head_and_adj T i hne
    have hd0 : ((palGroups T i)[0]'hr).diff = 0 := by rwa [← List.head_eq_getElem_zero]
    rw [extendedGroup_of_diff_zero hd0]
    exact (batched_extension_palGroup T i hi Z 0 hr).2
  · have hr_pos : 0 < r := by omega
    have hcnt_G : 1 ≤ ((palGroups T i)[r]'hr).count :=
      palGroups_count_pos T i _ (List.getElem_mem hr)
    have hd_pos : 0 < ((palGroups T i)[r]'hr).diff := palGroups_diff_pos_of_pos T i r hr_pos hr
    have hext_eq := extendedGroup_of_diff_pos hd_pos
    have hfact := palGroup_uv_factorization T i r hr_pos hr
    dsimp only at hfact
    obtain ⟨u, v, _, _, _, huv_len, _, hEq, _⟩ := hfact
    have hcnt_ext : 1 ≤ (extendedGroup ((palGroups T i)[r]'hr)).count := by
      rw [hext_eq]; dsimp only; omega
    have hd_ext : 0 < (extendedGroup ((palGroups T i)[r]'hr)).diff := by
      rw [hext_eq]; exact hd_pos
    have hlast_ext := hEq ((extendedGroup ((palGroups T i)[r]'hr)).count - 1) (by omega)
    rw [PalGroup.elem_last] at hlast_ext
    have hlast_mem : IsMaxPalEnd T i (extendedGroup ((palGroups T i)[r]'hr)).last :=
      mem_maxPalEnd_iff.mp hlast_ext.1
    have hlast_le : (extendedGroup ((palGroups T i)[r]'hr)).last ≤ (T.take i).length := by
      rw [List.length_take_of_le hi]; exact hlast_mem.2.1
    have hrep : (T.take i).extract
        ((T.take i).length - (extendedGroup ((palGroups T i)[r]'hr)).last) (T.take i).length =
        (List.replicate (0 + (extendedGroup ((palGroups T i)[r]'hr)).count - 1)
          (u ++ v)).flatten ++ u := by
      rw [extract_take_end_eq T hi, Nat.zero_add]
      exact hlast_ext.2
    have hmain := batched_extension_of_periodic (Z := Z) (p := 0) hcnt_ext hd_ext
      (by rw [hext_eq]; exact huv_len) hlast_le hrep
    exact ⟨hmain.2.2.1, hmain.2.2.2⟩

end Papers.arxiv_1901_10722
