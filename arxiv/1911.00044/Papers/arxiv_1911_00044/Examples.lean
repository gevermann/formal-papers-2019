module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Baier, Thomas Büchler, Enno Ohlebusch,
   Pascal Weber, "Edge minimization in de Bruijn graphs", arXiv:1911.00044,
   https://arxiv.org/abs/1911.00044. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_00044.Algorithm1
public import Papers.arxiv_1911_00044.Algorithm1Complexity
public import Papers.arxiv_1911_00044.Algorithm2
public import Papers.arxiv_1911_00044.Algorithm3
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Running Example, Non-Vacuity Witnesses, and Formalization-Notes Counterexamples

This module provides concrete kernel-verified witnesses (without `native_decide`) on intended-domain
null-terminated strings for Baier, Büchler, Ohlebusch, and Weber, *Edge minimization in de Bruijn
graphs* (`arXiv:1911.00044`):

## Main definitions

* `agtggtgg`: the paper's running example `AGTGGTGG$` encoded over `Fin 4` (`$ = 0 < A = 1 < G = 2 <
  T = 3`).
* `abDollar`: the 3-character string `ab$` over `Fin 3` witnessing the full-cycle boundary case
  `|RT_k(S)| = |S|` in Theorem 3 (`main.tex:1241-1266`).
* `aaDollar`: the 3-character string `aa$` over `Fin 2` witnessing the `m* = |S|` boundary-retention
  edge case in Algorithm 2 (`main.tex:1074, 1090, 1138-1141, 1166-1171`).

## Main results

* `agtggtgg_bwtLast`, `agtggtgg_reducedEdgeCount_one`, `agtggtgg_reducedEdgeCount_two`,
  `agtggtgg_reducedEdgeCount_three`, `agtggtgg_isOptimalOrder_two`, `agtggtgg_alg1Order`,
  `agtggtgg_alg2Order`: exact reproduction of Figures 1–2 on `AGTGGTGG$`.
* `agtggtgg_fusiblePath_mem`, `agtggtgg_fusiblePath_prefixInterval`,
  `agtggtgg_alg3_tunneledBWT`, `agtggtgg_alg3_withTerm_lengths`: exact reproduction of Figure 3's
  fusible path `GT → TG → GG`, prefix interval `⟨2, [3, 4]⟩`, and tunneled BWT
  `(G$GTAGG, 1111101, 1111011)`, plus repaired 0-based termination-bit lengths `(7, 8, 8)`.
* `agtggtgg_main_theorems_witness`: joint non-vacuity witness instantiating the paper's main
  theorems (`lem_edgeWL`, `lem_key`, `lem_sumOfWeights`, `lem_WLs`, `lem_oneChild`,
  `thm_correctness`, `thm_time_complexity_steps`, `alg2Order_isOptimalOrder`,
  `thm_dbg_fps_bwt_pis`, `cor_erdbgedgecnttbwtlength`, `alg3BuildTunneledBWT_eq_tunnelBWT`, and
  `alg2_alg3_end_to_end`) on `agtggtgg`.
* `abDollar_thm3_cycle_counterexample`: kernel-verified disproof of pairwise disjointness for
  inclusion-maximal simple fusible paths when `|RT_k(S)| = |S|` (`main.tex:1241-1266`).
* `aaDollar_alg2_retainBounds_counterexample`: kernel-verified disproof of Algorithm 2's unmodified
  `m* ← |S|` boundary retention when the global minimum equals `|S|` (`main.tex:1074, 1138-1141`),
  paired with the repaired `m* ← |S| + 1` witness.

## References

* Uwe Baier, Thomas Büchler, Enno Ohlebusch, and Pascal Weber, *Edge minimization in de Bruijn
  graphs*, `arXiv:1911.00044` (2019), Figures 1–3, Sections 2–5.
-/

public section

namespace Papers.arxiv_1911_00044

open Cslib.Algorithms.Lean.BurrowsWheeler

/-! ## Concrete BWT evaluation helpers -/

private theorem bwtMatrix_eq_of_sorted {α : Type*} [LinearOrder α] {S : List α}
    (hS : IsNullTerminated S) {M : List (List α)}
    (hpw : M.Pairwise (· < ·))
    (hmem : ∀ r, r ∈ M ↔ ∃ i < S.length, S.rotate i = r) :
    bwtMatrix S = M := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    ((pairwise_lt_bwtMatrix hS).imp le_of_lt) (hpw.imp le_of_lt)
  rw [List.perm_ext_iff_of_nodup (bwtMatrix_nodup hS) (hpw.imp ne_of_lt)]
  intro r
  rw [mem_bwtMatrix_iff_exists_rotate hS, hmem]

private theorem bwtLast_eq_of_bwtMatrix {α : Type*} [LinearOrder α] {S : List α}
    {M : List (List α)} {L : List α} (hM : bwtMatrix S = M)
    (hlen : M.length = L.length)
    (hlast : ∀ i (hi : i < M.length), (M[i]'hi).getLast? = some (L[i]'(hlen ▸ hi))) :
    bwtLast S = L := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_bwtLast, hM]
  by_cases hi : i < M.length
  · rw [List.getElem?_eq_getElem hi, Option.bind_some, hlast i hi,
      List.getElem?_eq_getElem (hlen ▸ hi)]
  · rw [List.getElem?_eq_none (by omega), Option.bind_none,
      List.getElem?_eq_none (by omega)]

private theorem rtInterval_eq_of_bwtMatrix {α : Type*} [LinearOrder α] {S : List α}
    {M : List (List α)} (hM : bwtMatrix S = M) {u : List α} (hu : u ∈ rtNodes S) {lb rb : ℕ}
    (hlo : ∀ i (hi : i < M.length), i < lb → (M[i]'hi).take u.length ≠ u)
    (hin : ∀ i (hi : i < M.length), lb ≤ i → i ≤ rb → (M[i]'hi).take u.length = u)
    (hhi : ∀ i (hi : i < M.length), rb < i → (M[i]'hi).take u.length ≠ u)
    (hlb_le : lb ≤ rb) (hrb_lt : rb < M.length) :
    rtLb S u = lb ∧ rtRb S u = rb ∧ rtSize S u = rb - lb + 1 := by
  have hlb_len : lb < (bwtMatrix S).length := by rw [hM]; omega
  have hrb_len : rb < (bwtMatrix S).length := by rw [hM]; exact hrb_lt
  have h1 := (take_getElem_bwtMatrix_eq_iff hu hlb_len).mp
    (by simp only [hM]; exact hin lb (by omega) le_rfl hlb_le)
  have h2 := (take_getElem_bwtMatrix_eq_iff hu hrb_len).mp
    (by simp only [hM]; exact hin rb hrb_lt hlb_le le_rfl)
  have hlb_ge : lb ≤ rtLb S u := by
    by_contra hlt
    have hlt_len : rtLb S u < (bwtMatrix S).length := by
      have := rtLb_le_rtRb hu; have := rtRb_lt_length_bwtMatrix hu; omega
    have hr := (take_getElem_bwtMatrix_eq_iff hu hlt_len).mpr ⟨le_rfl, rtLb_le_rtRb hu⟩
    simp only [hM] at hr hlt_len
    exact hlo (rtLb S u) hlt_len (by omega) hr
  have hrb_le : rtRb S u ≤ rb := by
    by_contra hgt
    have hlt_len := rtRb_lt_length_bwtMatrix hu
    have hr := (take_getElem_bwtMatrix_eq_iff hu hlt_len).mpr ⟨rtLb_le_rtRb hu, le_rfl⟩
    simp only [hM] at hr hlt_len
    exact hhi (rtRb S u) hlt_len (by omega) hr
  have hlb_eq : rtLb S u = lb := by omega
  have hrb_eq : rtRb S u = rb := by omega
  have hsz := rtSize_eq_rtRb_sub_rtLb_add_one hu
  exact ⟨hlb_eq, hrb_eq, by omega⟩

private theorem nodeWeight_eq_one_of_rtSize_eq_one {α : Type*} [LinearOrder α] {S : List α}
    {u : List α} (hsz : rtSize S u = 1) : nodeWeight S u = 1 := by
  by_cases h : ∃ c ∈ weinerChars S u,
      HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)
  · obtain ⟨c, hc, huniq, hns⟩ := h
    exact nodeWeight_eq_one_of_unique hc huniq hns
  · rw [nodeWeight_eq_rtSize_of_not h, hsz]

/-! ## Running example `AGTGGTGG$` (Figures 1–3) -/

/-- The paper's running example `AGTGGTGG$` encoded over `Fin 4` (`$ = 0, A = 1, G = 2, T = 3`). -/
@[expose] def agtggtgg : List (Fin 4) := [1, 2, 3, 2, 2, 3, 2, 2, 0]

/-- `agtggtgg` is null-terminated. -/
theorem agtggtgg_isNullTerminated : IsNullTerminated agtggtgg := by
  rw [isNullTerminated_iff]
  refine ⟨by decide, fun i hi => ?_⟩
  have hi' : i < 8 := hi
  interval_cases i <;> decide +revert

private abbrev agtggtggMatrix : List (List (Fin 4)) :=
  [[0, 1, 2, 3, 2, 2, 3, 2, 2],
   [1, 2, 3, 2, 2, 3, 2, 2, 0],
   [2, 0, 1, 2, 3, 2, 2, 3, 2],
   [2, 2, 0, 1, 2, 3, 2, 2, 3],
   [2, 2, 3, 2, 2, 0, 1, 2, 3],
   [2, 3, 2, 2, 0, 1, 2, 3, 2],
   [2, 3, 2, 2, 3, 2, 2, 0, 1],
   [3, 2, 2, 0, 1, 2, 3, 2, 2],
   [3, 2, 2, 3, 2, 2, 0, 1, 2]]

private theorem agtggtgg_bwtMatrix : bwtMatrix agtggtgg = agtggtggMatrix := by
  apply bwtMatrix_eq_of_sorted agtggtgg_isNullTerminated (by decide)
  intro r
  constructor
  · intro hr
    simp only [agtggtggMatrix, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < 9 := hi
    interval_cases i <;> decide

/-- The BWT of `AGTGGTGG$` is `G$GTTGAGG` = `[2, 0, 2, 3, 3, 2, 1, 2, 2]`. -/
theorem agtggtgg_bwtLast : bwtLast agtggtgg = [2, 0, 2, 3, 3, 2, 1, 2, 2] :=
  bwtLast_eq_of_bwtMatrix agtggtgg_bwtMatrix rfl fun i hi => by
    have hi' : i < 9 := hi
    interval_cases i <;> decide +revert

private theorem agtggtgg_rtLevel_one :
    rtLevel agtggtgg 1 = {[0], [1], [2], [3]} := by
  ext u
  rw [mem_rtLevel_iff, agtggtgg_bwtMatrix]
  simp only [agtggtggMatrix, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, Finset.mem_insert, Finset.mem_singleton]
  have h0 : ([0, 1, 2, 3, 2, 2, 3, 2, 2] : List (Fin 4)).take 1 = [0] := rfl
  have h1 : ([1, 2, 3, 2, 2, 3, 2, 2, 0] : List (Fin 4)).take 1 = [1] := rfl
  have h2 : ([2, 0, 1, 2, 3, 2, 2, 3, 2] : List (Fin 4)).take 1 = [2] := rfl
  have h3 : ([2, 2, 0, 1, 2, 3, 2, 2, 3] : List (Fin 4)).take 1 = [2] := rfl
  have h4 : ([2, 2, 3, 2, 2, 0, 1, 2, 3] : List (Fin 4)).take 1 = [2] := rfl
  have h5 : ([2, 3, 2, 2, 0, 1, 2, 3, 2] : List (Fin 4)).take 1 = [2] := rfl
  have h6 : ([2, 3, 2, 2, 3, 2, 2, 0, 1] : List (Fin 4)).take 1 = [2] := rfl
  have h7 : ([3, 2, 2, 0, 1, 2, 3, 2, 2] : List (Fin 4)).take 1 = [3] := rfl
  have h8 : ([3, 2, 2, 3, 2, 2, 0, 1, 2] : List (Fin 4)).take 1 = [3] := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, eq_comm]; tauto

private theorem agtggtgg_rtLevel_two :
    rtLevel agtggtgg 2 = {[0, 1], [1, 2], [2, 0], [2, 2], [2, 3], [3, 2]} := by
  ext u
  rw [mem_rtLevel_iff, agtggtgg_bwtMatrix]
  simp only [agtggtggMatrix, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, Finset.mem_insert, Finset.mem_singleton]
  have h0 : ([0, 1, 2, 3, 2, 2, 3, 2, 2] : List (Fin 4)).take 2 = [0, 1] := rfl
  have h1 : ([1, 2, 3, 2, 2, 3, 2, 2, 0] : List (Fin 4)).take 2 = [1, 2] := rfl
  have h2 : ([2, 0, 1, 2, 3, 2, 2, 3, 2] : List (Fin 4)).take 2 = [2, 0] := rfl
  have h3 : ([2, 2, 0, 1, 2, 3, 2, 2, 3] : List (Fin 4)).take 2 = [2, 2] := rfl
  have h4 : ([2, 2, 3, 2, 2, 0, 1, 2, 3] : List (Fin 4)).take 2 = [2, 2] := rfl
  have h5 : ([2, 3, 2, 2, 0, 1, 2, 3, 2] : List (Fin 4)).take 2 = [2, 3] := rfl
  have h6 : ([2, 3, 2, 2, 3, 2, 2, 0, 1] : List (Fin 4)).take 2 = [2, 3] := rfl
  have h7 : ([3, 2, 2, 0, 1, 2, 3, 2, 2] : List (Fin 4)).take 2 = [3, 2] := rfl
  have h8 : ([3, 2, 2, 3, 2, 2, 0, 1, 2] : List (Fin 4)).take 2 = [3, 2] := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, eq_comm]; tauto

private theorem agtggtgg_rtLevel_three :
    rtLevel agtggtgg 3 =
      {[0, 1, 2], [1, 2, 3], [2, 0, 1], [2, 2, 0], [2, 2, 3], [2, 3, 2], [3, 2, 2]} := by
  ext u
  rw [mem_rtLevel_iff, agtggtgg_bwtMatrix]
  simp only [agtggtggMatrix, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, Finset.mem_insert, Finset.mem_singleton]
  have h0 : ([0, 1, 2, 3, 2, 2, 3, 2, 2] : List (Fin 4)).take 3 = [0, 1, 2] := rfl
  have h1 : ([1, 2, 3, 2, 2, 3, 2, 2, 0] : List (Fin 4)).take 3 = [1, 2, 3] := rfl
  have h2 : ([2, 0, 1, 2, 3, 2, 2, 3, 2] : List (Fin 4)).take 3 = [2, 0, 1] := rfl
  have h3 : ([2, 2, 0, 1, 2, 3, 2, 2, 3] : List (Fin 4)).take 3 = [2, 2, 0] := rfl
  have h4 : ([2, 2, 3, 2, 2, 0, 1, 2, 3] : List (Fin 4)).take 3 = [2, 2, 3] := rfl
  have h5 : ([2, 3, 2, 2, 0, 1, 2, 3, 2] : List (Fin 4)).take 3 = [2, 3, 2] := rfl
  have h6 : ([2, 3, 2, 2, 3, 2, 2, 0, 1] : List (Fin 4)).take 3 = [2, 3, 2] := rfl
  have h7 : ([3, 2, 2, 0, 1, 2, 3, 2, 2] : List (Fin 4)).take 3 = [3, 2, 2] := rfl
  have h8 : ([3, 2, 2, 3, 2, 2, 0, 1, 2] : List (Fin 4)).take 3 = [3, 2, 2] := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, eq_comm]; tauto

private theorem agtggtgg_rtLevel_four :
    rtLevel agtggtgg 4 =
      {[0, 1, 2, 3], [1, 2, 3, 2], [2, 0, 1, 2], [2, 2, 0, 1], [2, 2, 3, 2],
       [2, 3, 2, 2], [3, 2, 2, 0], [3, 2, 2, 3]} := by
  ext u
  rw [mem_rtLevel_iff, agtggtgg_bwtMatrix]
  simp only [agtggtggMatrix, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, Finset.mem_insert, Finset.mem_singleton]
  have h0 : ([0, 1, 2, 3, 2, 2, 3, 2, 2] : List (Fin 4)).take 4 = [0, 1, 2, 3] := rfl
  have h1 : ([1, 2, 3, 2, 2, 3, 2, 2, 0] : List (Fin 4)).take 4 = [1, 2, 3, 2] := rfl
  have h2 : ([2, 0, 1, 2, 3, 2, 2, 3, 2] : List (Fin 4)).take 4 = [2, 0, 1, 2] := rfl
  have h3 : ([2, 2, 0, 1, 2, 3, 2, 2, 3] : List (Fin 4)).take 4 = [2, 2, 0, 1] := rfl
  have h4 : ([2, 2, 3, 2, 2, 0, 1, 2, 3] : List (Fin 4)).take 4 = [2, 2, 3, 2] := rfl
  have h5 : ([2, 3, 2, 2, 0, 1, 2, 3, 2] : List (Fin 4)).take 4 = [2, 3, 2, 2] := rfl
  have h6 : ([2, 3, 2, 2, 3, 2, 2, 0, 1] : List (Fin 4)).take 4 = [2, 3, 2, 2] := rfl
  have h7 : ([3, 2, 2, 0, 1, 2, 3, 2, 2] : List (Fin 4)).take 4 = [3, 2, 2, 0] := rfl
  have h8 : ([3, 2, 2, 3, 2, 2, 0, 1, 2] : List (Fin 4)).take 4 = [3, 2, 2, 3] := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, eq_comm]; tauto

private theorem agtggtgg_rtSize (u : List (Fin 4)) :
    rtSize agtggtgg u =
      agtggtggMatrix.countP (fun r => decide (r.take u.length = u)) := by
  rw [rtSize_eq_countP_bwtMatrix, agtggtgg_bwtMatrix]

private theorem agtggtgg_weinerChars_iff {k : ℕ} (hk : k < 9) {u : List (Fin 4)}
    (hu : u ∈ rtLevel agtggtgg k) (c : Fin 4) :
    c ∈ weinerChars agtggtgg u ↔ c :: u ∈ rtLevel agtggtgg (k + 1) := by
  have hu_len : u.length = k :=
    length_of_mem_rtLevel (by simpa [agtggtgg] using (by omega : k ≤ 9)) hu
  rw [mem_weinerChars_iff, weinerTarget_of_lt (by simpa [agtggtgg] using (by omega : u.length < 9))]
  have hc_mem : c ∈ bwtLast agtggtgg := by
    rw [agtggtgg_bwtLast]; fin_cases c <;> decide
  simp only [hc_mem, true_and]
  constructor
  · intro hN
    simpa [hu_len] using mem_rtLevel_of_mem_rtNodes hN
  · intro hL
    exact mem_rtNodes_of_mem_rtLevel (by simpa [agtggtgg] using (by omega : k + 1 ≤ 9)) hL

private theorem not_rtHasSiblings_of_singleton {α : Type*} [LinearOrder α] {S : List α}
    {u : List α} (h : ∀ w ∈ rtChildren S (rtParent u), w = u) :
    ¬ rtHasSiblings S u := by
  rw [rtHasSiblings_iff]
  intro hgt
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hgt
  exact hne ((h a ha).trans (h b hb).symm)

/-- Exact reduced edge count at order `k = 1` for `AGTGGTGG$`: `m_1 = 9`. -/
theorem agtggtgg_reducedEdgeCount_one : reducedEdgeCount agtggtgg 1 = 9 := by
  rw [lem_sumOfWeights agtggtgg_isNullTerminated (by decide) (by decide), agtggtgg_rtLevel_one]
  have hw0 : nodeWeight agtggtgg [0] = 1 :=
    nodeWeight_eq_one_of_rtSize_eq_one (by rw [agtggtgg_rtSize]; decide)
  have hw1 : nodeWeight agtggtgg [1] = 1 :=
    nodeWeight_eq_one_of_rtSize_eq_one (by rw [agtggtgg_rtSize]; decide)
  have hw2 : nodeWeight agtggtgg [2] = 5 := by
    have h2_lvl : [2] ∈ rtLevel agtggtgg 1 := by rw [agtggtgg_rtLevel_one]; simp
    have hnot : ¬ ∃ c ∈ weinerChars agtggtgg [2],
        HasUniqueWeinerLink agtggtgg [2] ∧
        ¬ rtHasSiblings agtggtgg (weinerTarget agtggtgg [2] c) := by
      rintro ⟨_, _, huniq, _⟩
      have h1 : (1 : Fin 4) ∈ weinerChars agtggtgg [2] :=
        (agtggtgg_weinerChars_iff (by omega) h2_lvl 1).mpr (by rw [agtggtgg_rtLevel_two]; simp)
      have h2 : (2 : Fin 4) ∈ weinerChars agtggtgg [2] :=
        (agtggtgg_weinerChars_iff (by omega) h2_lvl 2).mpr (by rw [agtggtgg_rtLevel_two]; simp)
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp ((hasUniqueWeinerLink_iff _ _).mp huniq)
      exact absurd ((Finset.mem_singleton.mp (hd ▸ h1)).trans
        (Finset.mem_singleton.mp (hd ▸ h2)).symm) (by decide)
    rw [nodeWeight_eq_rtSize_of_not hnot, agtggtgg_rtSize]; decide
  have hw3 : nodeWeight agtggtgg [3] = 2 := by
    have h3_lvl : [3] ∈ rtLevel agtggtgg 1 := by rw [agtggtgg_rtLevel_one]; simp
    have hwl : weinerChars agtggtgg [3] = {2} := by
      ext c; rw [agtggtgg_weinerChars_iff (by omega) h3_lvl, agtggtgg_rtLevel_two]
      fin_cases c <;> decide
    have hnot : ¬ ∃ c ∈ weinerChars agtggtgg [3],
        HasUniqueWeinerLink agtggtgg [3] ∧
        ¬ rtHasSiblings agtggtgg (weinerTarget agtggtgg [3] c) := by
      rintro ⟨c, hc, _, hns⟩
      rw [hwl, Finset.mem_singleton] at hc; subst hc
      rw [weinerTarget_of_lt (by decide)] at hns
      have hpar : rtParent ([2, 3] : List (Fin 4)) = [2] := rtParent_append_singleton [2] 3
      have hsib : rtHasSiblings agtggtgg [2, 3] := by
        rw [rtHasSiblings_iff, hpar]
        refine Finset.one_lt_card.mpr ⟨[2, 0], ?_, [2, 3], ?_, by decide⟩
        · exact mem_rtChildren_iff.mpr
            ⟨by change [2, 0] ∈ rtLevel agtggtgg 2; rw [agtggtgg_rtLevel_two]; simp, by decide⟩
        · exact mem_rtChildren_iff.mpr
            ⟨by change [2, 3] ∈ rtLevel agtggtgg 2; rw [agtggtgg_rtLevel_two]; simp, by decide⟩
      exact hns hsib
    rw [nodeWeight_eq_rtSize_of_not hnot, agtggtgg_rtSize]; decide
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, List.cons.injEq,
    Fin.reduceEq, and_true, or_self, not_false_eq_true, Finset.sum_singleton, hw0, hw1, hw2, hw3]
  rfl

/-- Exact reduced edge count at order `k = 2` for `AGTGGTGG$`: `m_2 = 7` (unique minimum). -/
theorem agtggtgg_reducedEdgeCount_two : reducedEdgeCount agtggtgg 2 = 7 := by
  rw [lem_sumOfWeights agtggtgg_isNullTerminated (by decide) (by decide), agtggtgg_rtLevel_two]
  have hw01 : nodeWeight agtggtgg [0, 1] = 1 :=
    nodeWeight_eq_one_of_rtSize_eq_one (by rw [agtggtgg_rtSize]; decide)
  have hw12 : nodeWeight agtggtgg [1, 2] = 1 :=
    nodeWeight_eq_one_of_rtSize_eq_one (by rw [agtggtgg_rtSize]; decide)
  have hw20 : nodeWeight agtggtgg [2, 0] = 1 :=
    nodeWeight_eq_one_of_rtSize_eq_one (by rw [agtggtgg_rtSize]; decide)
  have hw22 : nodeWeight agtggtgg [2, 2] = 1 := by
    have h_lvl : [2, 2] ∈ rtLevel agtggtgg 2 := by rw [agtggtgg_rtLevel_two]; simp
    have hwl : weinerChars agtggtgg [2, 2] = {3} := by
      ext c; rw [agtggtgg_weinerChars_iff (by omega) h_lvl, agtggtgg_rtLevel_three]
      fin_cases c <;> decide
    refine nodeWeight_eq_one_of_unique (c := 3)
      (by rw [hwl]; exact Finset.mem_singleton_self _)
      ((hasUniqueWeinerLink_iff _ _).mpr (by rw [hwl]; simp)) ?_
    rw [weinerTarget_of_lt (by decide)]
    apply not_rtHasSiblings_of_singleton
    intro w hw
    have hw' := mem_rtChildren_iff.mp hw
    have hpar : rtParent ([3, 2, 2] : List (Fin 4)) = [3, 2] := rtParent_append_singleton [3, 2] 2
    rw [hpar] at hw'
    have hwl3 : w ∈ rtLevel agtggtgg 3 := hw'.1
    rw [agtggtgg_rtLevel_three] at hwl3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwl3
    rcases hwl3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd hw'.2 (by decide) | rfl
  have hw23 : nodeWeight agtggtgg [2, 3] = 2 := by
    have h_lvl : [2, 3] ∈ rtLevel agtggtgg 2 := by rw [agtggtgg_rtLevel_two]; simp
    have hnot : ¬ ∃ c ∈ weinerChars agtggtgg [2, 3],
        HasUniqueWeinerLink agtggtgg [2, 3] ∧
        ¬ rtHasSiblings agtggtgg (weinerTarget agtggtgg [2, 3] c) := by
      rintro ⟨_, _, huniq, _⟩
      have h1 : (1 : Fin 4) ∈ weinerChars agtggtgg [2, 3] :=
        (agtggtgg_weinerChars_iff (by omega) h_lvl 1).mpr (by rw [agtggtgg_rtLevel_three]; simp)
      have h2 : (2 : Fin 4) ∈ weinerChars agtggtgg [2, 3] :=
        (agtggtgg_weinerChars_iff (by omega) h_lvl 2).mpr (by rw [agtggtgg_rtLevel_three]; simp)
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp ((hasUniqueWeinerLink_iff _ _).mp huniq)
      exact absurd ((Finset.mem_singleton.mp (hd ▸ h1)).trans
        (Finset.mem_singleton.mp (hd ▸ h2)).symm) (by decide)
    rw [nodeWeight_eq_rtSize_of_not hnot, agtggtgg_rtSize]; decide
  have hw32 : nodeWeight agtggtgg [3, 2] = 1 := by
    have h_lvl : [3, 2] ∈ rtLevel agtggtgg 2 := by rw [agtggtgg_rtLevel_two]; simp
    have hwl : weinerChars agtggtgg [3, 2] = {2} := by
      ext c; rw [agtggtgg_weinerChars_iff (by omega) h_lvl, agtggtgg_rtLevel_three]
      fin_cases c <;> decide
    refine nodeWeight_eq_one_of_unique (c := 2)
      (by rw [hwl]; exact Finset.mem_singleton_self _)
      ((hasUniqueWeinerLink_iff _ _).mpr (by rw [hwl]; simp)) ?_
    rw [weinerTarget_of_lt (by decide)]
    apply not_rtHasSiblings_of_singleton
    intro w hw
    have hw' := mem_rtChildren_iff.mp hw
    have hpar : rtParent ([2, 3, 2] : List (Fin 4)) = [2, 3] := rtParent_append_singleton [2, 3] 2
    rw [hpar] at hw'
    have hwl3 : w ∈ rtLevel agtggtgg 3 := hw'.1
    rw [agtggtgg_rtLevel_three] at hwl3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwl3
    rcases hwl3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd hw'.2 (by decide) | rfl
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, List.cons.injEq,
    Fin.reduceEq, and_true, and_false, or_self, not_false_eq_true, Finset.sum_singleton,
    hw01, hw12, hw20, hw22, hw23, hw32]
  rfl

/-- Exact reduced edge count at order `k = 3` for `AGTGGTGG$`: `m_3 = 8`. -/
theorem agtggtgg_reducedEdgeCount_three : reducedEdgeCount agtggtgg 3 = 8 := by
  rw [lem_sumOfWeights agtggtgg_isNullTerminated (by decide) (by decide), agtggtgg_rtLevel_three]
  have hw0 : nodeWeight agtggtgg [0, 1, 2] = 1 :=
    nodeWeight_eq_one_of_rtSize_eq_one (by rw [agtggtgg_rtSize]; decide)
  have hw1 : nodeWeight agtggtgg [1, 2, 3] = 1 :=
    nodeWeight_eq_one_of_rtSize_eq_one (by rw [agtggtgg_rtSize]; decide)
  have hw2 : nodeWeight agtggtgg [2, 0, 1] = 1 :=
    nodeWeight_eq_one_of_rtSize_eq_one (by rw [agtggtgg_rtSize]; decide)
  have hw3 : nodeWeight agtggtgg [2, 2, 0] = 1 :=
    nodeWeight_eq_one_of_rtSize_eq_one (by rw [agtggtgg_rtSize]; decide)
  have hw4 : nodeWeight agtggtgg [2, 2, 3] = 1 :=
    nodeWeight_eq_one_of_rtSize_eq_one (by rw [agtggtgg_rtSize]; decide)
  have hw232 : nodeWeight agtggtgg [2, 3, 2] = 2 := by
    have h_lvl : [2, 3, 2] ∈ rtLevel agtggtgg 3 := by rw [agtggtgg_rtLevel_three]; simp
    have hnot : ¬ ∃ c ∈ weinerChars agtggtgg [2, 3, 2],
        HasUniqueWeinerLink agtggtgg [2, 3, 2] ∧
        ¬ rtHasSiblings agtggtgg (weinerTarget agtggtgg [2, 3, 2] c) := by
      rintro ⟨_, _, huniq, _⟩
      have h1 : (1 : Fin 4) ∈ weinerChars agtggtgg [2, 3, 2] :=
        (agtggtgg_weinerChars_iff (by omega) h_lvl 1).mpr (by rw [agtggtgg_rtLevel_four]; simp)
      have h2 : (2 : Fin 4) ∈ weinerChars agtggtgg [2, 3, 2] :=
        (agtggtgg_weinerChars_iff (by omega) h_lvl 2).mpr (by rw [agtggtgg_rtLevel_four]; simp)
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp ((hasUniqueWeinerLink_iff _ _).mp huniq)
      exact absurd ((Finset.mem_singleton.mp (hd ▸ h1)).trans
        (Finset.mem_singleton.mp (hd ▸ h2)).symm) (by decide)
    rw [nodeWeight_eq_rtSize_of_not hnot, agtggtgg_rtSize]; decide
  have hw322 : nodeWeight agtggtgg [3, 2, 2] = 1 := by
    have h_lvl : [3, 2, 2] ∈ rtLevel agtggtgg 3 := by rw [agtggtgg_rtLevel_three]; simp
    have hwl : weinerChars agtggtgg [3, 2, 2] = {2} := by
      ext c; rw [agtggtgg_weinerChars_iff (by omega) h_lvl, agtggtgg_rtLevel_four]
      fin_cases c <;> decide
    refine nodeWeight_eq_one_of_unique (c := 2)
      (by rw [hwl]; exact Finset.mem_singleton_self _)
      ((hasUniqueWeinerLink_iff _ _).mpr (by rw [hwl]; simp)) ?_
    rw [weinerTarget_of_lt (by decide)]
    apply not_rtHasSiblings_of_singleton
    intro w hw
    have hw' := mem_rtChildren_iff.mp hw
    have hpar : rtParent ([2, 3, 2, 2] : List (Fin 4)) = [2, 3, 2] :=
      rtParent_append_singleton [2, 3, 2] 2
    rw [hpar] at hw'
    have hwl4 : w ∈ rtLevel agtggtgg 4 := hw'.1
    rw [agtggtgg_rtLevel_four] at hwl4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwl4
    rcases hwl4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd hw'.2 (by decide) | rfl
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, List.cons.injEq,
    Fin.reduceEq, and_true, and_false, or_self, not_false_eq_true, Finset.sum_singleton,
    hw0, hw1, hw2, hw3, hw4, hw232, hw322]
  rfl

private theorem agtggtgg_reducedEdgeCount_ge_eight_of_ge_four {k : ℕ} (hk4 : 4 ≤ k) (hk9 : k ≤ 9) :
    8 ≤ reducedEdgeCount agtggtgg k := by
  have hcard4 : (rtLevel agtggtgg 4).card = 8 := by rw [agtggtgg_rtLevel_four]; decide
  have hmono : (rtLevel agtggtgg 4).card ≤ (rtLevel agtggtgg k).card :=
    card_rtLevel_le_of_le hk4 (by simpa [agtggtgg] using hk9)
  have hge := card_rtLevel_le_reducedEdgeCount agtggtgg_isNullTerminated (k := k) (by omega)
    (by simpa [agtggtgg] using hk9)
  omega

/-- `k = 2` is the unique optimal order for `AGTGGTGG$`. -/
theorem agtggtgg_isOptimalOrder_two : IsOptimalOrder agtggtgg 2 := by
  rw [isOptimalOrder_iff]
  refine ⟨by decide, by decide, fun k hk1 hk9 => ?_⟩
  rw [agtggtgg_reducedEdgeCount_two]
  have hk9' : k ≤ 9 := by simpa [agtggtgg] using hk9
  by_cases h4 : 4 ≤ k
  · have := agtggtgg_reducedEdgeCount_ge_eight_of_ge_four h4 hk9'; omega
  · interval_cases k
    · rw [agtggtgg_reducedEdgeCount_one]; omega
    · rw [agtggtgg_reducedEdgeCount_two]
    · rw [agtggtgg_reducedEdgeCount_three]; omega

private theorem agtggtgg_eq_two_of_isOptimalOrder {k : ℕ} (hopt : IsOptimalOrder agtggtgg k) :
    k = 2 := by
  have hopt' := isOptimalOrder_iff.mp hopt
  have hle : reducedEdgeCount agtggtgg k ≤ 7 := by
    rw [← agtggtgg_reducedEdgeCount_two]
    exact hopt'.2.2 2 (by decide) (by decide)
  have hk9 : k ≤ 9 := by simpa [agtggtgg] using hopt'.2.1
  by_cases h4 : 4 ≤ k
  · have := agtggtgg_reducedEdgeCount_ge_eight_of_ge_four h4 hk9; omega
  · have hk1 := hopt'.1
    interval_cases k
    · rw [agtggtgg_reducedEdgeCount_one] at hle; omega
    · rfl
    · rw [agtggtgg_reducedEdgeCount_three] at hle; omega

/-- Algorithm 1 outputs `k* = 2` on `AGTGGTGG$`. -/
theorem agtggtgg_alg1Order : alg1Order agtggtgg = 2 :=
  agtggtgg_eq_two_of_isOptimalOrder (alg1Order_isOptimalOrder agtggtgg_isNullTerminated)

/-- Algorithm 2 outputs `k* = 2` on `AGTGGTGG$`. -/
theorem agtggtgg_alg2Order : alg2Order agtggtgg = 2 :=
  agtggtgg_eq_two_of_isOptimalOrder (alg2Order_isOptimalOrder agtggtgg_isNullTerminated)

/-! ## Running example: Figure 3 fusible path, prefix interval, and tunneled BWT -/

private theorem agtggtgg_fusible_edges_two :
    (deBruijnGraph agtggtgg 2).IsFusibleEdge [2, 3] [3, 2] ∧
    (deBruijnGraph agtggtgg 2).IsFusibleEdge [3, 2] [2, 2] ∧
    (deBruijnGraph agtggtgg 2).IsFusibleEdge [2, 0] [0, 1] ∧
    (deBruijnGraph agtggtgg 2).IsFusibleEdge [0, 1] [1, 2] ∧
    (∀ x, ¬ (deBruijnGraph agtggtgg 2).IsFusibleEdge x [2, 3]) ∧
    (∀ x, ¬ (deBruijnGraph agtggtgg 2).IsFusibleEdge x [2, 0]) ∧
    (∀ y, ¬ (deBruijnGraph agtggtgg 2).IsFusibleEdge [2, 2] y) ∧
    (∀ y, ¬ (deBruijnGraph agtggtgg 2).IsFusibleEdge [1, 2] y) := by
  have h_no_sib : ∀ v ∈ ({[2, 3, 2], [3, 2, 2], [2, 0, 1], [0, 1, 2]} : Finset (List (Fin 4))),
      ¬ rtHasSiblings agtggtgg v := by
    intro v hv
    apply not_rtHasSiblings_of_singleton
    intro w hw
    have hw' := mem_rtChildren_iff.mp hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · have hpar : rtParent ([2, 3, 2] : List (Fin 4)) = [2, 3] := rtParent_append_singleton [2, 3] 2
      rw [hpar] at hw'
      have hwl3 : w ∈ rtLevel agtggtgg 3 := hw'.1
      rw [agtggtgg_rtLevel_three] at hwl3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwl3
      rcases hwl3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd hw'.2 (by decide) | rfl
    · have hpar : rtParent ([3, 2, 2] : List (Fin 4)) = [3, 2] := rtParent_append_singleton [3, 2] 2
      rw [hpar] at hw'
      have hwl3 : w ∈ rtLevel agtggtgg 3 := hw'.1
      rw [agtggtgg_rtLevel_three] at hwl3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwl3
      rcases hwl3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd hw'.2 (by decide) | rfl
    · have hpar : rtParent ([2, 0, 1] : List (Fin 4)) = [2, 0] := rtParent_append_singleton [2, 0] 1
      rw [hpar] at hw'
      have hwl3 : w ∈ rtLevel agtggtgg 3 := hw'.1
      rw [agtggtgg_rtLevel_three] at hwl3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwl3
      rcases hwl3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd hw'.2 (by decide) | rfl
    · have hpar : rtParent ([0, 1, 2] : List (Fin 4)) = [0, 1] := rtParent_append_singleton [0, 1] 2
      rw [hpar] at hw'
      have hwl3 : w ∈ rtLevel agtggtgg 3 := hw'.1
      rw [agtggtgg_rtLevel_three] at hwl3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwl3
      rcases hwl3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd hw'.2 (by decide) | rfl
  have hf1 : (deBruijnGraph agtggtgg 2).IsFusibleEdge [2, 3] [3, 2] := by
    have h := (lem_key agtggtgg_isNullTerminated (by decide) (by decide)
      (by rw [agtggtgg_rtLevel_two]; simp : [3, 2] ∈ rtLevel agtggtgg 2) 2).mp
      ⟨by ext c; rw [agtggtgg_weinerChars_iff (k := 2) (by decide)
          (by rw [agtggtgg_rtLevel_two]; simp), agtggtgg_rtLevel_three]; fin_cases c <;> decide,
        h_no_sib [2, 3, 2] (by simp)⟩
    have hpar : rtParent ([2, 3, 2] : List (Fin 4)) = [2, 3] := rtParent_append_singleton [2, 3] 2
    rwa [hpar] at h
  have hf2 : (deBruijnGraph agtggtgg 2).IsFusibleEdge [3, 2] [2, 2] := by
    have h := (lem_key agtggtgg_isNullTerminated (by decide) (by decide)
      (by rw [agtggtgg_rtLevel_two]; simp : [2, 2] ∈ rtLevel agtggtgg 2) 3).mp
      ⟨by ext c; rw [agtggtgg_weinerChars_iff (k := 2) (by decide)
          (by rw [agtggtgg_rtLevel_two]; simp), agtggtgg_rtLevel_three]; fin_cases c <;> decide,
        h_no_sib [3, 2, 2] (by simp)⟩
    have hpar : rtParent ([3, 2, 2] : List (Fin 4)) = [3, 2] := rtParent_append_singleton [3, 2] 2
    rwa [hpar] at h
  have hf3 : (deBruijnGraph agtggtgg 2).IsFusibleEdge [2, 0] [0, 1] := by
    have h := (lem_key agtggtgg_isNullTerminated (by decide) (by decide)
      (by rw [agtggtgg_rtLevel_two]; simp : [0, 1] ∈ rtLevel agtggtgg 2) 2).mp
      ⟨by ext c; rw [agtggtgg_weinerChars_iff (k := 2) (by decide)
          (by rw [agtggtgg_rtLevel_two]; simp), agtggtgg_rtLevel_three]; fin_cases c <;> decide,
        h_no_sib [2, 0, 1] (by simp)⟩
    have hpar : rtParent ([2, 0, 1] : List (Fin 4)) = [2, 0] := rtParent_append_singleton [2, 0] 1
    rwa [hpar] at h
  have hf4 : (deBruijnGraph agtggtgg 2).IsFusibleEdge [0, 1] [1, 2] := by
    have h := (lem_key agtggtgg_isNullTerminated (by decide) (by decide)
      (by rw [agtggtgg_rtLevel_two]; simp : [1, 2] ∈ rtLevel agtggtgg 2) 0).mp
      ⟨by ext c; rw [agtggtgg_weinerChars_iff (k := 2) (by decide)
          (by rw [agtggtgg_rtLevel_two]; simp), agtggtgg_rtLevel_three]; fin_cases c <;> decide,
        h_no_sib [0, 1, 2] (by simp)⟩
    have hpar : rtParent ([0, 1, 2] : List (Fin 4)) = [0, 1] := rtParent_append_singleton [0, 1] 2
    rwa [hpar] at h
  have hno_in_23 : ∀ x, ¬ (deBruijnGraph agtggtgg 2).IsFusibleEdge x [2, 3] := by
    intro x hfus
    obtain ⟨_, _, huniq, _⟩ := (lem_key_exists agtggtgg_isNullTerminated (by decide) (by decide)
      (by rw [agtggtgg_rtLevel_two]; simp : [2, 3] ∈ rtLevel agtggtgg 2)).mpr ⟨x, hfus⟩
    have h1 : (1 : Fin 4) ∈ weinerChars agtggtgg [2, 3] :=
      (agtggtgg_weinerChars_iff (k := 2) (by decide) (by rw [agtggtgg_rtLevel_two]; simp) 1).mpr
        (by rw [agtggtgg_rtLevel_three]; simp)
    have h2 : (2 : Fin 4) ∈ weinerChars agtggtgg [2, 3] :=
      (agtggtgg_weinerChars_iff (k := 2) (by decide) (by rw [agtggtgg_rtLevel_two]; simp) 2).mpr
        (by rw [agtggtgg_rtLevel_three]; simp)
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp ((hasUniqueWeinerLink_iff _ _).mp huniq)
    exact absurd ((Finset.mem_singleton.mp (hd ▸ h1)).trans
      (Finset.mem_singleton.mp (hd ▸ h2)).symm) (by decide)
  have hno_in_20 : ∀ x, ¬ (deBruijnGraph agtggtgg 2).IsFusibleEdge x [2, 0] := by
    intro x hfus
    obtain ⟨c, hc, _, hns⟩ := (lem_key_exists agtggtgg_isNullTerminated (by decide) (by decide)
      (by rw [agtggtgg_rtLevel_two]; simp : [2, 0] ∈ rtLevel agtggtgg 2)).mpr ⟨x, hfus⟩
    have hwl : weinerChars agtggtgg [2, 0] = {2} := by
      ext d; rw [agtggtgg_weinerChars_iff (k := 2) (by decide)
        (by rw [agtggtgg_rtLevel_two]; simp), agtggtgg_rtLevel_three]; fin_cases d <;> decide
    rw [hwl, Finset.mem_singleton] at hc; subst hc
    rw [weinerTarget_of_lt (by decide)] at hns
    have hpar : rtParent ([2, 2, 0] : List (Fin 4)) = [2, 2] := rtParent_append_singleton [2, 2] 0
    apply hns
    rw [rtHasSiblings_iff, hpar]
    refine Finset.one_lt_card.mpr ⟨[2, 2, 0], ?_, [2, 2, 3], ?_, by decide⟩
    · exact mem_rtChildren_iff.mpr
        ⟨by change [2, 2, 0] ∈ rtLevel agtggtgg 3; rw [agtggtgg_rtLevel_three]; simp, by decide⟩
    · exact mem_rtChildren_iff.mpr
        ⟨by change [2, 2, 3] ∈ rtLevel agtggtgg 3; rw [agtggtgg_rtLevel_three]; simp, by decide⟩
  have hno_out_22 : ∀ y, ¬ (deBruijnGraph agtggtgg 2).IsFusibleEdge [2, 2] y := by
    intro y hfus
    have hsucc := ((DirectedMultigraph.isFusibleEdge_iff_eq
      (G := deBruijnGraph agtggtgg 2)).mp hfus).2.1
    have hsub := successors_eq_image_rtChildren agtggtgg_isNullTerminated (by decide)
      (by rw [agtggtgg_rtLevel_two]; simp : [2, 2] ∈ rtLevel agtggtgg 2)
    have hmem1 : [2, 0] ∈ (deBruijnGraph agtggtgg 2).successors [2, 2] := by
      rw [hsub]; exact Finset.mem_image.mpr ⟨[2, 2, 0],
        mem_rtChildren_iff.mpr
          ⟨by change [2, 2, 0] ∈ rtLevel agtggtgg 3; rw [agtggtgg_rtLevel_three]; simp, by decide⟩,
        rfl⟩
    have hmem2 : [2, 3] ∈ (deBruijnGraph agtggtgg 2).successors [2, 2] := by
      rw [hsub]; exact Finset.mem_image.mpr ⟨[2, 2, 3],
        mem_rtChildren_iff.mpr
          ⟨by change [2, 2, 3] ∈ rtLevel agtggtgg 3; rw [agtggtgg_rtLevel_three]; simp, by decide⟩,
        rfl⟩
    rw [hsucc, Finset.mem_singleton] at hmem1 hmem2
    exact absurd (hmem1.trans hmem2.symm) (by decide)
  have hno_out_12 : ∀ y, ¬ (deBruijnGraph agtggtgg 2).IsFusibleEdge [1, 2] y := by
    intro y hfus
    have hsucc := ((DirectedMultigraph.isFusibleEdge_iff_eq
      (G := deBruijnGraph agtggtgg 2)).mp hfus).2.1
    have hsub := successors_eq_image_rtChildren agtggtgg_isNullTerminated (by decide)
      (by rw [agtggtgg_rtLevel_two]; simp : [1, 2] ∈ rtLevel agtggtgg 2)
    have hmem : [2, 3] ∈ (deBruijnGraph agtggtgg 2).successors [1, 2] := by
      rw [hsub]; exact Finset.mem_image.mpr ⟨[1, 2, 3],
        mem_rtChildren_iff.mpr
          ⟨by change [1, 2, 3] ∈ rtLevel agtggtgg 3; rw [agtggtgg_rtLevel_three]; simp, by decide⟩,
        rfl⟩
    rw [hsucc, Finset.mem_singleton] at hmem
    exact hno_in_23 [1, 2] (hmem ▸ hfus)
  exact ⟨hf1, hf2, hf3, hf4, hno_in_23, hno_in_20, hno_out_22, hno_out_12⟩

/-- The Figure 1/3 fusible path `GT → TG → GG` (`[[2, 3], [3, 2], [2, 2]]`) is a maximal fusible
path in `G_2(AGTGGTGG$)`. -/
theorem agtggtgg_fusiblePath_mem :
    [[2, 3], [3, 2], [2, 2]] ∈ maximalFusiblePaths agtggtgg 2 := by
  have hf := agtggtgg_fusible_edges_two
  rw [mem_maximalFusiblePaths_iff agtggtgg_isNullTerminated (by decide) (by decide),
    isEndpointMaximalFusiblePath_iff, isFusiblePath_iff]
  refine ⟨⟨by decide, by decide, fun i hi => ?_⟩, fun _ x => hf.2.2.2.2.1 x,
    fun _ y => hf.2.2.2.2.2.2.1 y⟩
  have hi' : i < 2 := by simp only [List.length_cons, List.length_nil] at hi; omega
  interval_cases i
  · exact hf.1
  · exact hf.2.1

/-- `[[2, 3], [3, 2], [2, 2]]` maps to the Figure 3 prefix interval `⟨2, [3, 4]⟩`. -/
theorem agtggtgg_fusiblePath_prefixInterval :
    pathToPrefixInterval agtggtgg [[2, 3], [3, 2], [2, 2]] = ⟨2, 3, 4⟩ := by
  have hint := rtInterval_eq_of_bwtMatrix agtggtgg_bwtMatrix
    (mem_rtNodes_of_mem_rtLevel (by decide)
      (by rw [agtggtgg_rtLevel_two]; simp : [2, 2] ∈ rtLevel agtggtgg 2)) (lb := 3) (rb := 4)
    (fun i hi hlt => by have : i < 3 := hlt; interval_cases i <;> decide +revert)
    (fun i hi h1 h2 => by interval_cases i <;> decide +revert)
    (fun i hi hgt => by have : i < 9 := hi; interval_cases i <;> decide +revert)
    (by decide) (by decide)
  rw [pathToPrefixInterval_eq]
  simp only [List.length_cons, List.length_nil, List.getLastD_eq_getLast?,
    List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, hint.1, hint.2.1]

private theorem agtggtgg_maximalFusiblePaths_two :
    maximalFusiblePaths agtggtgg 2 =
      {[[2, 3], [3, 2], [2, 2]], [[2, 0], [0, 1], [1, 2]]} := by
  have hf := agtggtgg_fusible_edges_two
  have hp2 : [[2, 0], [0, 1], [1, 2]] ∈ maximalFusiblePaths agtggtgg 2 := by
    rw [mem_maximalFusiblePaths_iff agtggtgg_isNullTerminated (by decide) (by decide),
      isEndpointMaximalFusiblePath_iff, isFusiblePath_iff]
    refine ⟨⟨by decide, by decide, fun i hi => ?_⟩, fun _ x => hf.2.2.2.2.2.1 x,
      fun _ y => hf.2.2.2.2.2.2.2 y⟩
    have hi' : i < 2 := by simp only [List.length_cons, List.length_nil] at hi; omega
    interval_cases i
    · exact hf.2.2.1
    · exact hf.2.2.2.1
  ext p
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    have hmax := (isEndpointMaximalFusiblePath_iff agtggtgg 2 p).mp
      ((mem_maximalFusiblePaths_iff agtggtgg_isNullTerminated (by decide) (by decide)).mp hp)
    have hfp' := (isFusiblePath_iff agtggtgg 2 p).mp hmax.1
    have hne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h0_lvl : p[0]'(by omega) ∈ rtLevel agtggtgg 2 :=
      mem_rtLevel_of_mem_isFusiblePath agtggtgg_isNullTerminated (by decide) hmax.1
        (List.getElem_mem _)
    have h_no_in : ∀ x, ¬ (deBruijnGraph agtggtgg 2).IsFusibleEdge x (p[0]'(by omega)) := by
      simpa [List.head_eq_getElem_zero] using hmax.2.1 hne
    rw [agtggtgg_rtLevel_two] at h0_lvl
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0_lvl
    have hhead : p[0]'(by omega) = [2, 3] ∨ p[0]'(by omega) = [2, 0] := by
      rcases h0_lvl with h | h | h | h | h | h
      · exact absurd (h ▸ hf.2.2.1) (h_no_in [2, 0])
      · exact absurd (h ▸ hf.2.2.2.1) (h_no_in [0, 1])
      · exact Or.inr h
      · exact absurd (h ▸ hf.2.1) (h_no_in [3, 2])
      · exact Or.inl h
      · exact absurd (h ▸ hf.1) (h_no_in [2, 3])
    rcases hhead with h0 | h0
    · left
      by_contra hne_p
      exact disjoint_of_mem_maximalFusiblePaths agtggtgg_isNullTerminated (by decide) (by decide)
        hp agtggtgg_fusiblePath_mem hne_p [2, 3] (h0 ▸ List.getElem_mem _) (by simp)
    · right
      by_contra hne_p
      exact disjoint_of_mem_maximalFusiblePaths agtggtgg_isNullTerminated (by decide) (by decide)
        hp hp2 hne_p [2, 0] (h0 ▸ List.getElem_mem _) (by simp)
  · rintro (rfl | rfl)
    · exact agtggtgg_fusiblePath_mem
    · exact hp2

private theorem agtggtgg_lfPerm_4 :
    (lfPerm agtggtgg agtggtgg_isNullTerminated ⟨4, by decide⟩).1 = 8 := by
  have h : ∀ q : Fin agtggtgg.length,
      (agtggtggMatrix[q.1]'(by simpa [agtggtgg] using q.2)).rotate 1 = agtggtggMatrix[4] →
      q.1 = 8 := by
    rintro ⟨v, hv⟩ hrot
    have hv' : v < 9 := hv
    interval_cases v <;> first | rfl | exact absurd hrot (by decide +revert)
  have hrot := rotate_one_bwtMatrix_lfPerm agtggtgg agtggtgg_isNullTerminated ⟨4, by decide⟩
  simp only [agtggtgg_bwtMatrix] at hrot
  exact h _ hrot

private theorem agtggtgg_lfPerm_8 :
    (lfPerm agtggtgg agtggtgg_isNullTerminated ⟨8, by decide⟩).1 = 6 := by
  have h : ∀ q : Fin agtggtgg.length,
      (agtggtggMatrix[q.1]'(by simpa [agtggtgg] using q.2)).rotate 1 = agtggtggMatrix[8] →
      q.1 = 6 := by
    rintro ⟨v, hv⟩ hrot
    have hv' : v < 9 := hv
    interval_cases v <;> first | rfl | exact absurd hrot (by decide +revert)
  have hrot := rotate_one_bwtMatrix_lfPerm agtggtgg agtggtgg_isNullTerminated ⟨8, by decide⟩
  simp only [agtggtgg_bwtMatrix] at hrot
  exact h _ hrot

/-- Exact reproduction of Figure 3 (`main.tex` Figure 3): Algorithm 3 on `AGTGGTGG$` at optimal
order `k = 2` produces `L = G$GTAGG`, `d_out = 1111101`, `d_in = 1111011`. -/
theorem agtggtgg_alg3_tunneledBWT :
    alg3BuildTunneledBWT agtggtgg (levelBoundBitvec agtggtgg 2) =
      ⟨[2, 0, 2, 3, 2, 1, 2],
       [true, true, true, true, true, false, true],
       [true, true, true, true, false, true, true]⟩ := by
  have hspec := alg3Phase1_spec agtggtgg_isNullTerminated (k := 2) (by decide) (by decide)
  have hpis : maximalFusiblePrefixIntervals agtggtgg 2 = {⟨2, 3, 4⟩, ⟨2, 1, 1⟩} := by
    have hint12 := rtInterval_eq_of_bwtMatrix agtggtgg_bwtMatrix
      (mem_rtNodes_of_mem_rtLevel (by decide)
        (by rw [agtggtgg_rtLevel_two]; simp : [1, 2] ∈ rtLevel agtggtgg 2)) (lb := 1) (rb := 1)
      (fun i hi hlt => by have : i < 1 := hlt; interval_cases i; decide +revert)
      (fun i hi h1 h2 => by interval_cases i; decide +revert)
      (fun i hi hgt => by have : i < 9 := hi; interval_cases i <;> decide +revert)
      (by decide) (by decide)
    have hpi2 : pathToPrefixInterval agtggtgg [[2, 0], [0, 1], [1, 2]] = ⟨2, 1, 1⟩ := by
      rw [pathToPrefixInterval_eq]
      simp only [List.length_cons, List.length_nil, List.getLastD_eq_getLast?,
        List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, hint12.1, hint12.2.1]
    rw [maximalFusiblePrefixIntervals_eq, agtggtgg_maximalFusiblePaths_two,
      Finset.image_insert, Finset.image_singleton, agtggtgg_fusiblePath_prefixInterval, hpi2]
  let i4 : Fin agtggtgg.length := ⟨4, by decide⟩
  let i6 : Fin agtggtgg.length := ⟨6, by decide⟩
  let i8 : Fin agtggtgg.length := ⟨8, by decide⟩
  have hlf0 : lfIter agtggtgg agtggtgg_isNullTerminated ((0 : ℕ) : ℤ) i4 = i4 := by
    rw [Int.natCast_zero, lfIter_zero]
  have hlf1 : lfIter agtggtgg agtggtgg_isNullTerminated ((1 : ℕ) : ℤ) i4 = i8 := by
    rw [Int.natCast_one, lfIter_one]; exact Fin.ext agtggtgg_lfPerm_4
  have hlf2 : lfIter agtggtgg agtggtgg_isNullTerminated ((2 : ℕ) : ℤ) i4 = i6 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, lfIter_natCast_succ, hlf1]
    exact Fin.ext agtggtgg_lfPerm_8
  have hdIn : ∀ p : Fin agtggtgg.length,
      (alg3Phase1 agtggtgg (levelBoundBitvec agtggtgg 2)).dIn p.1 =
        decide (p.1 ≠ 4 ∧ p.1 ≠ 8) := by
    intro p
    rw [hspec.1 p]
    apply Bool.eq_iff_iff.mpr
    rw [altTunnelDIn_eq_true_iff, hpis]
    simp only [Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨fun hp4 => h ⟨⟨2, 3, 4⟩, Or.inl rfl, i4, 0, by decide, by decide,
          by decide, by rw [hlf0]; exact Fin.ext hp4.symm⟩,
        fun hp8 => h ⟨⟨2, 3, 4⟩, Or.inl rfl, i4, 1, by decide, by decide,
          by decide, by rw [hlf1]; exact Fin.ext hp8.symm⟩⟩
    · rintro ⟨h4, h8⟩ ⟨pi, rfl | rfl, y, m, hlb, hrb, hm, hpeq⟩
      · have hy4 : y = i4 := Fin.ext (by dsimp only [i4] at hlb hrb ⊢; omega)
        subst hy4
        have hm2 : m < 2 := hm
        interval_cases m
        · exact h4 (congrArg Fin.val (hlf0.symm.trans hpeq)).symm
        · exact h8 (congrArg Fin.val (hlf1.symm.trans hpeq)).symm
      · dsimp only at hlb hrb; omega
  have hdOut : ∀ p : Fin agtggtgg.length,
      (alg3Phase1 agtggtgg (levelBoundBitvec agtggtgg 2)).dOut p.1 =
        decide (p.1 ≠ 6 ∧ p.1 ≠ 8) := by
    intro p
    rw [hspec.2 p]
    apply Bool.eq_iff_iff.mpr
    rw [altTunnelDOut_eq_true_iff, hpis]
    simp only [Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨fun hp6 => h ⟨⟨2, 3, 4⟩, Or.inl rfl, i4, 1, by decide, by decide,
          by decide, by rw [show (1 + 1 : ℕ) = 2 from rfl, hlf2]; exact Fin.ext hp6.symm⟩,
        fun hp8 => h ⟨⟨2, 3, 4⟩, Or.inl rfl, i4, 0, by decide, by decide,
          by decide, by rw [show (0 + 1 : ℕ) = 1 from rfl, hlf1]; exact Fin.ext hp8.symm⟩⟩
    · rintro ⟨h6, h8⟩ ⟨pi, rfl | rfl, y, m, hlb, hrb, hm, hpeq⟩
      · have hy4 : y = i4 := Fin.ext (by dsimp only [i4] at hlb hrb ⊢; omega)
        subst hy4
        have hm2 : m < 2 := hm
        interval_cases m
        · exact h8 (congrArg Fin.val (hlf1.symm.trans hpeq)).symm
        · exact h6 (congrArg Fin.val (hlf2.symm.trans hpeq)).symm
      · dsimp only at hlb hrb; omega
  rw [alg3BuildTunneledBWT_eq, alg3Compact_eq_filter_map]
  ext1
  · dsimp only
    rw [List.filter_congr fun p _ => hdIn p]
    have hL : ∀ p : Fin agtggtgg.length,
        (bwtLast agtggtgg)[p.1]'(by rw [length_bwtLast]; exact p.2) =
          ([2, 0, 2, 3, 3, 2, 1, 2, 2] : List (Fin 4))[p.1]'(by simpa [agtggtgg] using p.2) := by
      intro p; simp only [agtggtgg_bwtLast]
    rw [List.map_congr_left fun p _ => hL p]
    decide
  · dsimp only
    rw [List.filter_congr fun p _ => hdIn p, List.map_congr_left fun p _ => hdOut p]
    decide
  · dsimp only
    rw [List.filter_congr fun p _ => hdOut p, List.map_congr_left fun p _ => hdIn p]
    decide

/-- Exact lengths of Algorithm 3 with termination bits (`main.tex:1525-1526`, repaired 0-based
trim) on `AGTGGTGG$` at `k = 2`: `bwtL.length = 7`, `dOut.length = 8`, `dIn.length = 8`. -/
theorem agtggtgg_alg3_withTerm_lengths :
    let tbwt := alg3BuildTunneledBWTWithTerm agtggtgg (levelBoundBitvec agtggtgg 2)
    tbwt.bwtL.length = 7 ∧ tbwt.dOut.length = 8 ∧ tbwt.dIn.length = 8 := by
  have h := alg3BuildTunneledBWTWithTerm_length agtggtgg_isNullTerminated (k := 2)
    (by decide) (by decide)
  rw [agtggtgg_reducedEdgeCount_two] at h
  exact h

/-- **Joint non-vacuity witness** on the non-degenerate intended-domain string `agtggtgg`
(`AGTGGTGG$`, length 9, 4-letter alphabet, non-trivial optimal order `k* = 2`, non-empty fusible
path `GT → TG → GG`), jointly instantiating the paper's main theorems. -/
theorem agtggtgg_main_theorems_witness :
    IsNullTerminated agtggtgg ∧
    2 ≤ agtggtgg.length ∧
    IsOptimalOrder agtggtgg (alg1Order agtggtgg) ∧
    alg2Order agtggtgg = alg1Order agtggtgg ∧
    (alg1Run agtggtgg).steps ≤ 12 * (alg1Run agtggtgg).mStar ∧
    (maximalFusiblePaths agtggtgg 2).Nonempty ∧
    (alg3BuildTunneledBWT agtggtgg (levelBoundBitvec agtggtgg 2)).bwtL.length = 7 ∧
    alg3BuildTunneledBWT agtggtgg
        (alg2RetainBounds (alg2RunFrom agtggtgg (agtggtgg.length + 1))) =
      tunnelBWT agtggtgg agtggtgg_isNullTerminated
        (maximalFusiblePrefixIntervals agtggtgg
          (alg2RunFrom agtggtgg (agtggtgg.length + 1)).kStar) := by
  have he2e := alg2_alg3_end_to_end agtggtgg_isNullTerminated (by decide)
  exact ⟨agtggtgg_isNullTerminated, by decide,
    alg1Order_isOptimalOrder agtggtgg_isNullTerminated,
    alg2Order_eq_alg1Order agtggtgg_isNullTerminated,
    (thm_time_complexity_steps agtggtgg_isNullTerminated).1,
    ⟨[[2, 3], [3, 2], [2, 2]], agtggtgg_fusiblePath_mem⟩,
    by rw [agtggtgg_alg3_tunneledBWT]; rfl,
    he2e.2.1⟩

/-! ## Formalization Notes counterexample 1: Theorem 3 full-cycle case (`main.tex:1241-1266`) -/

/-- The 3-character null-terminated string `ab$` over `Fin 3` (`$ = 0 < a = 1 < b = 2`), where
`|RT_1(S)| = |S| = 3` and `G_1(S)` is a single directed 3-cycle of fusible edges. -/
@[expose] def abDollar : List (Fin 3) := [1, 2, 0]

/-- `abDollar` is null-terminated. -/
theorem abDollar_isNullTerminated : IsNullTerminated abDollar := by
  rw [isNullTerminated_iff]
  refine ⟨by decide, fun i hi => ?_⟩
  have hi' : i < 2 := hi
  interval_cases i <;> decide +revert

private theorem abDollar_bwtMatrix :
    bwtMatrix abDollar = [[0, 1, 2], [1, 2, 0], [2, 0, 1]] := by
  apply bwtMatrix_eq_of_sorted abDollar_isNullTerminated (by decide)
  intro r
  constructor
  · intro hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < 3 := hi
    interval_cases i <;> decide

private theorem abDollar_rtLevel_one :
    rtLevel abDollar 1 = {[0], [1], [2]} := by
  ext u
  rw [mem_rtLevel_iff, abDollar_bwtMatrix]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Finset.mem_insert, Finset.mem_singleton]
  have h0 : ([0, 1, 2] : List (Fin 3)).take 1 = [0] := rfl
  have h1 : ([1, 2, 0] : List (Fin 3)).take 1 = [1] := rfl
  have h2 : ([2, 0, 1] : List (Fin 3)).take 1 = [2] := rfl
  simp only [h0, h1, h2, eq_comm]

private theorem abDollar_rtLevel_two :
    rtLevel abDollar 2 = {[0, 1], [1, 2], [2, 0]} := by
  ext u
  rw [mem_rtLevel_iff, abDollar_bwtMatrix]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Finset.mem_insert, Finset.mem_singleton]
  have h0 : ([0, 1, 2] : List (Fin 3)).take 2 = [0, 1] := rfl
  have h1 : ([1, 2, 0] : List (Fin 3)).take 2 = [1, 2] := rfl
  have h2 : ([2, 0, 1] : List (Fin 3)).take 2 = [2, 0] := rfl
  simp only [h0, h1, h2, eq_comm]

/-- **Counterexample for Theorem 3 (`thm:dbg-fps-bwt-pis`, `main.tex:1241-1266`) when
`|RT_k(S)| = |S|`**: on `S = ab$` (`abDollar`) at `k = 1`, `G_1(S)` is the 3-cycle
`a → b → $ → a` of multiplicity-1 fusible edges. Thus `[[1], [2], [0]]` and `[[2], [0], [1]]` are
two distinct *inclusion-maximal* (longest) simple fusible paths, yet their corresponding BWT prefix
intervals are **not** disjoint (both cover row `0`). By contrast, endpoint-maximal fusible paths
(`maximalFusiblePaths`) restore pairwise disjointness unconditionally (`thm_dbg_fps_bwt_pis`) and
coincide with inclusion-maximal paths whenever `|RT_k(S)| < |S|`
(`endpointMaximal_iff_inclusionMaximal`). -/
theorem abDollar_thm3_cycle_counterexample :
    (rtLevel abDollar 1).card = abDollar.length ∧
    IsInclusionMaximalFusiblePath abDollar 1 [[1], [2], [0]] ∧
    IsInclusionMaximalFusiblePath abDollar 1 [[2], [0], [1]] ∧
    ([[1], [2], [0]] : List (List (Fin 3))) ≠ [[2], [0], [1]] ∧
    ¬ Disjoint
      (prefixIntervalCells abDollar abDollar_isNullTerminated
        (pathToPrefixInterval abDollar [[1], [2], [0]]))
      (prefixIntervalCells abDollar abDollar_isNullTerminated
        (pathToPrefixInterval abDollar [[2], [0], [1]])) := by
  have hcard : (rtLevel abDollar 1).card = abDollar.length := by
    rw [abDollar_rtLevel_one]; decide
  have h1_lvl : [1] ∈ rtLevel abDollar 1 := by rw [abDollar_rtLevel_one]; simp
  have h0_lvl : [0] ∈ rtLevel abDollar 1 := by rw [abDollar_rtLevel_one]; simp
  have hf_all : ∀ u ∈ rtLevel abDollar 1, ∃ v, (deBruijnGraph abDollar 1).IsFusibleEdge u v :=
    fun u hu => (exists_fusible_of_card_eq abDollar_isNullTerminated (by decide) hcard hu).2
  have hsucc : ∀ (a b : Fin 3), [a, b] ∈ rtLevel abDollar 2 →
      (deBruijnGraph abDollar 1).IsFusibleEdge [a] [b] := by
    intro a b hab
    have hpar : rtParent ([a, b] : List (Fin 3)) = [a] := rtParent_append_singleton [a] b
    have ha : [a] ∈ rtLevel abDollar 1 :=
      hpar ▸ rtParent_mem_rtLevel (by decide : 1 + 1 ≤ abDollar.length) hab
    obtain ⟨v, hv⟩ := hf_all [a] ha
    have hv_eq := ((DirectedMultigraph.isFusibleEdge_iff_eq
      (G := deBruijnGraph abDollar 1)).mp hv).2.1
    have hmem : [b] ∈ (deBruijnGraph abDollar 1).successors [a] := by
      rw [successors_eq_image_rtChildren abDollar_isNullTerminated (by decide) ha]
      exact Finset.mem_image.mpr ⟨[a, b],
        mem_rtChildren_iff.mpr ⟨by simpa using hab, ⟨[b], rfl⟩⟩, rfl⟩
    rw [hv_eq, Finset.mem_singleton] at hmem
    rw [hmem]; exact hv
  have hf12 : (deBruijnGraph abDollar 1).IsFusibleEdge [1] [2] :=
    hsucc 1 2 (by rw [abDollar_rtLevel_two]; simp)
  have hf20 : (deBruijnGraph abDollar 1).IsFusibleEdge [2] [0] :=
    hsucc 2 0 (by rw [abDollar_rtLevel_two]; simp)
  have hf01 : (deBruijnGraph abDollar 1).IsFusibleEdge [0] [1] :=
    hsucc 0 1 (by rw [abDollar_rtLevel_two]; simp)
  have hfp1 : IsFusiblePath abDollar 1 [[1], [2], [0]] :=
    (isFusiblePath_iff _ _ _).mpr ⟨by decide, by decide, fun i hi => by
      have hi' : i < 2 := by simp only [List.length_cons, List.length_nil] at hi; omega
      interval_cases i
      · exact hf12
      · exact hf20⟩
  have hfp2 : IsFusiblePath abDollar 1 [[2], [0], [1]] :=
    (isFusiblePath_iff _ _ _).mpr ⟨by decide, by decide, fun i hi => by
      have hi' : i < 2 := by simp only [List.length_cons, List.length_nil] at hi; omega
      interval_cases i
      · exact hf20
      · exact hf01⟩
  have hlen_le3 : ∀ q : List (List (Fin 3)), IsFusiblePath abDollar 1 q → q.length ≤ 3 := by
    intro q hfq
    have hfq' := (isFusiblePath_iff _ _ _).mp hfq
    have hsub_fin : q.toFinset ⊆ rtLevel abDollar 1 := fun u hu =>
      mem_rtLevel_of_mem_isFusiblePath abDollar_isNullTerminated (by decide) hfq
        (List.mem_toFinset.mp hu)
    have hc := Finset.card_le_card hsub_fin
    rw [List.toFinset_card_of_nodup hfq'.2.1, hcard] at hc
    exact hc
  have hmax_of_len3 : ∀ p : List (List (Fin 3)),
      IsFusiblePath abDollar 1 p → p.length = 3 → IsInclusionMaximalFusiblePath abDollar 1 p := by
    intro p hfp hlen
    refine (isInclusionMaximalFusiblePath_iff _ _ _).mpr ⟨hfp, fun x hx => ?_, fun y hy => ?_⟩
    · have := hlen_le3 (x :: p) hx; simp only [List.length_cons, hlen] at this; omega
    · have := hlen_le3 (p ++ [y]) hy
      simp only [List.length_append, List.length_singleton, hlen] at this; omega
  have hrt0 : rtLb abDollar [0] = 0 ∧ rtRb abDollar [0] = 0 := by
    have h := rtInterval_eq_of_bwtMatrix abDollar_bwtMatrix
      (mem_rtNodes_of_mem_rtLevel (by decide) h0_lvl) (lb := 0) (rb := 0)
      (fun i _ hlt => by omega)
      (fun i _ h1 h2 => by interval_cases i; decide +revert)
      (fun i hi hgt => by have : i < 3 := hi; interval_cases i <;> decide +revert)
      le_rfl (by decide)
    exact ⟨h.1, h.2.1⟩
  have hrt1 : rtLb abDollar [1] = 1 ∧ rtRb abDollar [1] = 1 := by
    have h := rtInterval_eq_of_bwtMatrix abDollar_bwtMatrix
      (mem_rtNodes_of_mem_rtLevel (by decide) h1_lvl) (lb := 1) (rb := 1)
      (fun i _ hlt => by have : i < 1 := hlt; interval_cases i; decide +revert)
      (fun i _ h1 h2 => by interval_cases i; decide +revert)
      (fun i hi hgt => by have : i < 3 := hi; interval_cases i; decide +revert)
      le_rfl (by decide)
    exact ⟨h.1, h.2.1⟩
  let j0 : Fin abDollar.length := ⟨0, by decide⟩
  let j1 : Fin abDollar.length := ⟨1, by decide⟩
  have hlf1 : lfPerm abDollar abDollar_isNullTerminated j1 = j0 := by
    have h : ∀ q : Fin abDollar.length,
        (([[0, 1, 2], [1, 2, 0], [2, 0, 1]] : List (List (Fin 3)))[q.1]'(by
          simpa [abDollar] using q.2)).rotate 1 =
          ([[0, 1, 2], [1, 2, 0], [2, 0, 1]] : List (List (Fin 3)))[1] → q = j0 := by
      rintro ⟨v, hv⟩ hrot
      apply Fin.ext
      have hv' : v < 3 := hv
      interval_cases v <;> first | rfl | exact absurd hrot (by decide +revert)
    have hrot := rotate_one_bwtMatrix_lfPerm abDollar abDollar_isNullTerminated j1
    simp only [abDollar_bwtMatrix] at hrot
    exact h _ hrot
  have h0_mem1 : j0 ∈
      prefixIntervalCells abDollar abDollar_isNullTerminated
        (pathToPrefixInterval abDollar [[1], [2], [0]]) := by
    rw [mem_prefixIntervalCells_iff, pathToPrefixInterval_eq]
    refine ⟨j0, 0, ?_, ?_, by decide, by rw [Int.natCast_zero, lfIter_zero]⟩
    · simp [j0, hrt0.1]
    · simp [j0, hrt0.2]
  have h0_mem2 : j0 ∈
      prefixIntervalCells abDollar abDollar_isNullTerminated
        (pathToPrefixInterval abDollar [[2], [0], [1]]) := by
    rw [mem_prefixIntervalCells_iff, pathToPrefixInterval_eq]
    refine ⟨j1, 1, ?_, ?_, by decide, by rw [Int.natCast_one, lfIter_one]; exact hlf1⟩
    · simp [j1, hrt1.1]
    · simp [j1, hrt1.2]
  exact ⟨hcard, hmax_of_len3 _ hfp1 rfl, hmax_of_len3 _ hfp2 rfl, by decide,
    fun hdisj => Finset.disjoint_left.mp hdisj h0_mem1 h0_mem2⟩

/-! ## Formalization Notes counterexample 2: Algorithm 2 `m* = |S|` retention -/

/-- The 3-character null-terminated string `aa$` over `Fin 2` (`$ = 0 < a = 1`), where the global
minimum reduced edge count equals `|S| = 3`. -/
@[expose] def aaDollar : List (Fin 2) := [1, 1, 0]

/-- `aaDollar` is null-terminated. -/
theorem aaDollar_isNullTerminated : IsNullTerminated aaDollar := by
  rw [isNullTerminated_iff]
  refine ⟨by decide, fun i hi => ?_⟩
  have hi' : i < 2 := hi
  interval_cases i <;> decide +revert

private theorem aaDollar_bwtMatrix :
    bwtMatrix aaDollar = [[0, 1, 1], [1, 0, 1], [1, 1, 0]] := by
  apply bwtMatrix_eq_of_sorted aaDollar_isNullTerminated (by decide)
  intro r
  constructor
  · intro hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < 3 := hi
    interval_cases i <;> decide

private theorem aaDollar_bwtLast : bwtLast aaDollar = [1, 1, 0] :=
  bwtLast_eq_of_bwtMatrix aaDollar_bwtMatrix rfl fun i hi => by
    have hi' : i < 3 := hi
    interval_cases i <;> decide +revert

private theorem aaDollar_rtLevel_one :
    rtLevel aaDollar 1 = {[0], [1]} := by
  ext u
  rw [mem_rtLevel_iff, aaDollar_bwtMatrix]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Finset.mem_insert, Finset.mem_singleton]
  have h0 : ([0, 1, 1] : List (Fin 2)).take 1 = [0] := rfl
  have h1 : ([1, 0, 1] : List (Fin 2)).take 1 = [1] := rfl
  have h2 : ([1, 1, 0] : List (Fin 2)).take 1 = [1] := rfl
  simp only [h0, h1, h2, eq_comm]; tauto

private theorem aaDollar_rtLevel_two :
    rtLevel aaDollar 2 = {[0, 1], [1, 0], [1, 1]} := by
  ext u
  rw [mem_rtLevel_iff, aaDollar_bwtMatrix]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Finset.mem_insert, Finset.mem_singleton]
  have h0 : ([0, 1, 1] : List (Fin 2)).take 2 = [0, 1] := rfl
  have h1 : ([1, 0, 1] : List (Fin 2)).take 2 = [1, 0] := rfl
  have h2 : ([1, 1, 0] : List (Fin 2)).take 2 = [1, 1] := rfl
  simp only [h0, h1, h2, eq_comm]

/-- **Counterexample for Algorithm 2 boundary retention (`main.tex:1074, 1090, 1138-1141,
1166-1171`)**: on `S = aa$` (`aaDollar`, length `3 ≥ 2`), the optimal reduced edge count equals
`|S| = 3`. Because Algorithm 2 initializes `m* ← |S|`, the strict test `m < m*` never fires, so
clearing `extBuf` yields `levelBoundBitvec S 0` (`false` at position `1`) instead of
`levelBoundBitvec S (alg2Order S)` (`true` at position `1`). Initializing `m* ← |S| + 1` restores
exact agreement (`alg2RetainBounds_repaired_eq`). -/
theorem aaDollar_alg2_retainBounds_counterexample :
    2 ≤ aaDollar.length ∧
    reducedEdgeCount aaDollar (alg2Order aaDollar) = aaDollar.length ∧
    alg2RetainBounds (alg2Run aaDollar) 1 = false ∧
    levelBoundBitvec aaDollar (alg2Order aaDollar) 1 = true ∧
    (∀ p ≤ aaDollar.length,
      alg2RetainBounds (alg2RunFrom aaDollar (aaDollar.length + 1)) p =
        levelBoundBitvec aaDollar (alg2RunFrom aaDollar (aaDollar.length + 1)).kStar p) := by
  have hm1 : reducedEdgeCount aaDollar 1 = 3 := by
    rw [lem_sumOfWeights aaDollar_isNullTerminated (by decide) (by decide), aaDollar_rtLevel_one]
    have hw0 : nodeWeight aaDollar [0] = 1 :=
      nodeWeight_eq_one_of_rtSize_eq_one
        (by rw [rtSize_eq_countP_bwtMatrix, aaDollar_bwtMatrix]; decide)
    have hw1 : nodeWeight aaDollar [1] = 2 := by
      have hnot : ¬ ∃ c ∈ weinerChars aaDollar [1],
          HasUniqueWeinerLink aaDollar [1] ∧
          ¬ rtHasSiblings aaDollar (weinerTarget aaDollar [1] c) := by
        rintro ⟨_, _, huniq, _⟩
        have h0w : (0 : Fin 2) ∈ weinerChars aaDollar [1] := by
          rw [mem_weinerChars_iff, weinerTarget_of_lt (by decide), aaDollar_bwtLast]
          exact ⟨by decide, mem_rtNodes_of_mem_rtLevel (by decide)
            (by rw [aaDollar_rtLevel_two]; simp : [0, 1] ∈ rtLevel aaDollar 2)⟩
        have h1w : (1 : Fin 2) ∈ weinerChars aaDollar [1] := by
          rw [mem_weinerChars_iff, weinerTarget_of_lt (by decide), aaDollar_bwtLast]
          exact ⟨by decide, mem_rtNodes_of_mem_rtLevel (by decide)
            (by rw [aaDollar_rtLevel_two]; simp : [1, 1] ∈ rtLevel aaDollar 2)⟩
        obtain ⟨d, hd⟩ := Finset.card_eq_one.mp ((hasUniqueWeinerLink_iff _ _).mp huniq)
        exact absurd ((Finset.mem_singleton.mp (hd ▸ h0w)).trans
          (Finset.mem_singleton.mp (hd ▸ h1w)).symm) (by decide)
      rw [nodeWeight_eq_rtSize_of_not hnot, rtSize_eq_countP_bwtMatrix, aaDollar_bwtMatrix]
      decide
    simp only [Finset.sum_insert, Finset.mem_singleton, List.cons.injEq, Fin.reduceEq, and_true,
      not_false_eq_true, Finset.sum_singleton, hw0, hw1]
  have hall_ge3 : ∀ k, 1 ≤ k → k ≤ aaDollar.length → reducedEdgeCount aaDollar k = 3 := by
    intro k hk1 hk3
    have hlen : aaDollar.length = 3 := rfl
    have hle := reducedEdgeCount_le_length aaDollar_isNullTerminated hk1 hk3
    have hk3' : k ≤ 3 := hk3
    interval_cases k
    · exact hm1
    · have hcard2 : (rtLevel aaDollar 2).card = 3 := by rw [aaDollar_rtLevel_two]; decide
      have hge := card_rtLevel_le_reducedEdgeCount aaDollar_isNullTerminated (k := 2)
        (by decide) (by decide)
      omega
    · have hcard2 : (rtLevel aaDollar 2).card = 3 := by rw [aaDollar_rtLevel_two]; decide
      have hmono := card_rtLevel_le_of_le (S := aaDollar) (by decide : 2 ≤ 3) (by decide)
      have hge := card_rtLevel_le_reducedEdgeCount aaDollar_isNullTerminated (k := 3)
        (by decide) (by decide)
      omega
  have hopt := isOptimalOrder_iff.mp (alg2Order_isOptimalOrder aaDollar_isNullTerminated)
  have hmin_eq : reducedEdgeCount aaDollar (alg2Order aaDollar) = aaDollar.length :=
    hall_ge3 (alg2Order aaDollar) hopt.1 hopt.2.1
  have hret0 : alg2RetainBounds (alg2Run aaDollar) 1 = false := by
    rw [alg2RetainBounds_eq_zero_of_eq aaDollar_isNullTerminated hmin_eq 1,
      levelBoundBitvec_zero aaDollar_isNullTerminated 1]
    decide
  have htrue1 : levelBoundBitvec aaDollar (alg2Order aaDollar) 1 = true := by
    have h0N := mem_rtNodes_of_mem_rtLevel (by decide)
      (by rw [aaDollar_rtLevel_one]; simp : [0] ∈ rtLevel aaDollar 1)
    have hrb0 : rtRb aaDollar [0] = 0 :=
      (rtInterval_eq_of_bwtMatrix aaDollar_bwtMatrix h0N (lb := 0) (rb := 0)
        (fun i _ hlt => by omega)
        (fun i _ h1 h2 => by interval_cases i; decide +revert)
        (fun i hi hgt => by have : i < 3 := hi; interval_cases i <;> decide +revert)
        le_rfl (by decide)).2.1
    have hk_lvl : ([0, 1, 1] : List (Fin 2)).take (alg2Order aaDollar) ∈
        rtLevel aaDollar (alg2Order aaDollar) :=
      mem_rtLevel_iff.mpr ⟨[0, 1, 1], by rw [aaDollar_bwtMatrix]; simp, rfl⟩
    have h0_eq : rtRb aaDollar (([0, 1, 1] : List (Fin 2)).take (alg2Order aaDollar)) = 0 := by
      have hN := mem_rtNodes_of_mem_rtLevel hopt.2.1 hk_lvl
      have hsub := rtInterval_subset_of_prefix hN
        (show [0] <+: ([0, 1, 1] : List (Fin 2)).take (alg2Order aaDollar) by
          have hk1 := hopt.1
          have hk3 : alg2Order aaDollar ≤ 3 := hopt.2.1
          interval_cases (alg2Order aaDollar) <;> decide)
      omega
    exact (levelBoundBitvec_eq_true_iff aaDollar (alg2Order aaDollar) 1).mpr
      (Or.inr (Or.inr ⟨_, hk_lvl, by omega⟩))
  exact ⟨by decide, hmin_eq, hret0, htrue1, fun p _ =>
    (alg2RetainBounds_repaired_eq aaDollar_isNullTerminated (by decide)).2.2.1 p⟩

end Papers.arxiv_1911_00044
