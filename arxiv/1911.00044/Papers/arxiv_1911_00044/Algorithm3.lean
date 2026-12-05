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

public import Papers.arxiv_1911_00044.Tunneling
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# Algorithm 3 Correctness and End-to-End Pipeline (`arXiv:1911.00044`, Section 5)

This module proves the exact correctness of **Algorithm 3** (`alg:tbwt_from_nodebounds`,
`main.tex:1476-1533`) of Baier, Büchler, Ohlebusch, and Weber, *Edge minimization in de Bruijn
graphs* (`arXiv:1911.00044`), showing that feeding the node-boundary bitvector `B` of order `k`
into Algorithm 3 produces the exact same tunneled BWT `(L, d_out, d_in)` as tunneling all maximal
fusible prefix intervals via Definition 8, and combines Algorithm 2 and Algorithm 3 end-to-end.

## Main results

* `alg3Phase1_spec`: exact invariant and output characterization of Phase 1 of Algorithm 3
  (`main.tex:1485-1508`), including the soundness of in-place mutation of `B` as `d_out` and `d_in`.
* `alg3BuildTunneledBWT_eq_tunnelBWT`: exact equality between `alg3BuildTunneledBWT` and
  `tunnelBWT S hS (maximalFusiblePrefixIntervals S k)`.
* `alg3BuildTunneledBWT_length` & `alg3BuildTunneledBWTWithTerm_length`: exact length identities
  matching `reducedEdgeCount S k` (and `reducedEdgeCount S k + 1` with trailing termination bits).
* `alg2_alg3_end_to_end`: end-to-end theorem chaining Algorithm 2 (repaired boundary retention)
  with Algorithm 3 to construct a minimum-length `k`-mer tunneled BWT.

## References

* Uwe Baier, Thomas Büchler, Enno Ohlebusch, and Pascal Weber, *Edge minimization in de Bruijn
  graphs*, `arXiv:1911.00044` (2019), Section 5.
-/

public section

namespace Papers.arxiv_1911_00044

open Cslib.Algorithms.Lean.BurrowsWheeler List

variable {α : Type*} [LinearOrder α]

/-! ## Interval-tiling and Phase 1 block helpers -/

/-- The sorted level-`k` intervals `[rtLb S y, rtRb S y]` tile `List.range S.length` in exact
lexicographical order. -/
private theorem range_eq_flatMap_rtLevel {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k ≤ S.length) :
    ((rtLevel S k).sort (· ≤ ·)).flatMap (fun y => List.range' (rtLb S y) (rtSize S y)) =
      List.range S.length := by
  let L := (rtLevel S k).sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort (rtLevel S k) (· ≤ ·)).and (Finset.sort_nodup (rtLevel S k) (· ≤ ·))).imp
      fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hL_sub : ∀ y ∈ L, y ∈ rtLevel S k := fun y hy => (Finset.mem_sort (· ≤ ·)).mp hy
  have hpair_flat :
      (L.flatMap fun y => List.range' (rtLb S y) (rtSize S y)).Pairwise (· < ·) := by
    have hgen : ∀ l : List (List α), (∀ y ∈ l, y ∈ rtLevel S k) → l.Pairwise (· < ·) →
        (l.flatMap fun y => List.range' (rtLb S y) (rtSize S y)).Pairwise (· < ·) := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons u rest ih =>
        intro hsub hpw
        rw [List.pairwise_cons] at hpw
        rw [List.flatMap_cons, List.pairwise_append]
        have huN := mem_rtNodes_of_mem_rtLevel hkn (hsub u List.mem_cons_self)
        refine ⟨List.pairwise_lt_range', ih (fun y hy => hsub y (List.mem_cons_of_mem u hy)) hpw.2,
          fun a ha b hb => ?_⟩
        rw [List.mem_range'] at ha
        rw [List.mem_flatMap] at hb
        obtain ⟨v, hv, hbv⟩ := hb
        rw [List.mem_range'] at hbv
        have hlt_uv := rtRb_lt_rtLb_of_lt hkn (hsub u List.mem_cons_self)
          (hsub v (List.mem_cons_of_mem u hv)) (hpw.1 v hv)
        have hsz_u := rtSize_eq_rtRb_sub_rtLb_add_one huN
        have hlb_u := rtLb_le_rtRb huN
        omega
    exact hgen L hL_sub hL_lt
  have hnd_flat : (L.flatMap fun y => List.range' (rtLb S y) (rtSize S y)).Nodup :=
    hpair_flat.imp ne_of_lt
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (hpair_flat.imp le_of_lt)
    (List.pairwise_lt_range.imp le_of_lt)
  rw [List.perm_ext_iff_of_nodup hnd_flat List.nodup_range]
  intro p
  simp only [List.mem_flatMap, List.mem_range', List.mem_range]
  constructor
  · rintro ⟨y, hy, i, hi, rfl⟩
    have hyN := mem_rtNodes_of_mem_rtLevel hkn (hL_sub y hy)
    have hsz := rtSize_eq_rtRb_sub_rtLb_add_one hyN
    have hrb := rtRb_lt_length_bwtMatrix hyN
    rw [length_bwtMatrix hS.ne_nil] at hrb
    have hlb := rtLb_le_rtRb hyN
    omega
  · intro hp
    have hp_M : p < (bwtMatrix S).length := by rw [length_bwtMatrix hS.ne_nil]; exact hp
    let y := ((bwtMatrix S)[p]'hp_M).take k
    have hy_lvl : y ∈ rtLevel S k :=
      mem_rtLevel_iff.mpr ⟨(bwtMatrix S)[p]'hp_M, List.getElem_mem hp_M, rfl⟩
    have hyN := mem_rtNodes_of_mem_rtLevel hkn hy_lvl
    have hy_len : y.length = k := length_of_mem_rtLevel hkn hy_lvl
    have hbounds := (take_getElem_bwtMatrix_eq_iff hyN hp_M).mp (by rw [hy_len])
    have hsz := rtSize_eq_rtRb_sub_rtLb_add_one hyN
    exact ⟨y, (Finset.mem_sort (· ≤ ·)).mpr hy_lvl, p - rtLb S y, by omega, by omega⟩

/-- Adjacent-block boundary lemma for `(rtLevel S k).sort (· ≤ ·)`: the first node starts at `0`,
and any consecutive pair `(z, y)` satisfies `rtRb S z + 1 = rtLb S y`. -/
private theorem rtLevel_sort_chain {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k ≤ S.length) (l₁ l₂ : List (List α))
    (hsplit : (rtLevel S k).sort (· ≤ ·) = l₁ ++ l₂)
    (y : List α) (rest : List (List α)) (hl₂ : l₂ = y :: rest) :
    (l₁ = [] → rtLb S y = 0) ∧
    (∀ z, l₁.getLast? = some z → rtRb S z + 1 = rtLb S y) := by
  have hflat := range_eq_flatMap_rtLevel hS hkn
  rw [hsplit, hl₂, List.flatMap_append, List.flatMap_cons] at hflat
  have hL_mem : ∀ u, u ∈ (rtLevel S k).sort (· ≤ ·) ↔ u ∈ rtLevel S k :=
    fun u => Finset.mem_sort (· ≤ ·)
  constructor
  · rintro rfl
    simp only [List.flatMap_nil, List.nil_append] at hflat
    have hy_lvl := (hL_mem y).mp (by rw [hsplit, hl₂]; simp)
    have hsz_pos : 0 < rtSize S y := rtSize_pos (mem_rtNodes_of_mem_rtLevel hkn hy_lvl)
    have h0 : (List.range' (rtLb S y) (rtSize S y) ++
        rest.flatMap fun u => List.range' (rtLb S u) (rtSize S u))[0]? =
        (List.range S.length)[0]? := congrArg (·[0]?) hflat
    rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_eq_getElem (by simp; omega), List.getElem_range',
      List.getElem?_eq_getElem (by simp only [List.length_range]; exact hS.length_pos),
      List.getElem_range] at h0
    simpa using Option.some.inj h0
  · intro z hlast
    have hne1 : l₁ ≠ [] := by intro h; simp [h] at hlast
    have hz_eq : l₁.getLast hne1 = z := Option.some.inj
      ((List.getLast?_eq_getLast_of_ne_nil hne1).symm.trans hlast)
    have hl1_eq : l₁ = l₁.dropLast ++ [z] := by
      rw [← hz_eq]; exact (List.dropLast_append_getLast hne1).symm
    rw [hl1_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc] at hflat
    let pref := l₁.dropLast.flatMap fun u => List.range' (rtLb S u) (rtSize S u)
    let suf := rest.flatMap fun u => List.range' (rtLb S u) (rtSize S u)
    have hflat' : pref ++ List.range' (rtLb S z) (rtSize S z) ++
        (List.range' (rtLb S y) (rtSize S y) ++ suf) = List.range S.length := by
      simpa [pref, suf, List.append_assoc] using hflat
    have hlen_flat : pref.length + rtSize S z + (rtSize S y + suf.length) =
        (List.range S.length).length := by
      have h := congrArg List.length hflat'
      simpa only [List.length_append, List.length_range'] using h
    have hz_lvl := (hL_mem z).mp (by rw [hsplit, hl1_eq]; simp)
    have hy_lvl := (hL_mem y).mp (by rw [hsplit, hl₂]; simp)
    have hzN := mem_rtNodes_of_mem_rtLevel hkn hz_lvl
    have hyN := mem_rtNodes_of_mem_rtLevel hkn hy_lvl
    have hsz_z := rtSize_pos hzN
    have hsz_y := rtSize_pos hyN
    let idx := pref.length + rtSize S z - 1
    have hidx1 : idx < (List.range S.length).length := by omega
    have hidx2 : idx + 1 < (List.range S.length).length := by omega
    have ha : (List.range S.length)[idx]'hidx1 = rtRb S z := by
      have h := congrArg (·[idx]?) hflat'
      rw [List.getElem?_eq_getElem hidx1] at h
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_range']; omega),
        List.getElem?_append_right (by omega),
        List.getElem?_eq_getElem (by simp only [List.length_range']; omega),
        List.getElem_range'] at h
      have hsz_eq := rtSize_eq_rtRb_sub_rtLb_add_one hzN
      have hlb_z := rtLb_le_rtRb hzN
      have hv := Option.some.inj h.symm
      omega
    have hb : (List.range S.length)[idx + 1]'hidx2 = rtLb S y := by
      have h := congrArg (·[idx + 1]?) hflat'
      rw [List.getElem?_eq_getElem hidx2] at h
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_range']; omega),
        List.getElem?_append_left (by simp only [List.length_append, List.length_range']; omega),
        List.getElem?_eq_getElem (by simp only [List.length_append, List.length_range']; omega),
        List.getElem_range'] at h
      have hlen_p : (pref ++ List.range' (rtLb S z) (rtSize S z)).length =
          pref.length + rtSize S z := by simp only [List.length_append, List.length_range']
      rw [hlen_p] at h
      have hv := Option.some.inj h.symm
      omega
    rw [List.getElem_range] at ha hb
    omega

/-- At every internal position `p ∈ (rtLb S y, rtRb S y]` of a level-`k` node `y`,
`levelBoundBitvec S k p = false`. -/
private theorem levelBoundBitvec_false_of_mem_Ioc {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k ≤ S.length) {y : List α} (hy : y ∈ rtLevel S k) {p : ℕ}
    (hlb : rtLb S y < p) (hrb : p ≤ rtRb S y) :
    levelBoundBitvec S k p = false := by
  have hyN := mem_rtNodes_of_mem_rtLevel hkn hy
  have hrb_lt : rtRb S y < S.length := by
    rw [← length_bwtMatrix hS.ne_nil]; exact rtRb_lt_length_bwtMatrix hyN
  apply Bool.eq_false_iff.mpr
  intro ht
  rcases (levelBoundBitvec_eq_true_iff S k p).mp ht with rfl | rfl | ⟨u, hu, hru⟩
  · omega
  · omega
  · rcases lt_trichotomy u y with hlt | rfl | hgt
    · have := rtRb_lt_rtLb_of_lt hkn hu hy hlt; omega
    · omega
    · have := rtRb_lt_rtLb_of_lt hkn hy hu hgt
      have := rtLb_le_rtRb (mem_rtNodes_of_mem_rtLevel hkn hu); omega

/-- Folding `alg3Phase1Step S` across a single `k`-mer block `List.range' (rtLb S y) (rtSize S y)`
reduces to a single call `alg3Phase1Step S st (rtRb S y)`. -/
private theorem alg3Phase1_block_eq {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k ≤ S.length) {y : List α} (hy : y ∈ rtLevel S k) (st : Alg3State)
    (hB : ∀ p, rtLb S y < p → p ≤ rtRb S y → st.dIn p = levelBoundBitvec S k p) :
    (List.range' (rtLb S y) (rtSize S y)).foldl (alg3Phase1Step S) st =
      alg3Phase1Step S st (rtRb S y) := by
  have hyN := mem_rtNodes_of_mem_rtLevel hkn hy
  have hlb_le := rtLb_le_rtRb hyN
  have hsz := rtSize_eq_rtRb_sub_rtLb_add_one hyN
  have hsplit : List.range' (rtLb S y) (rtSize S y) =
      List.range' (rtLb S y) (rtRb S y - rtLb S y) ++ [rtRb S y] := by
    rw [hsz, List.range'_concat,
      show rtLb S y + 1 * (rtRb S y - rtLb S y) = rtRb S y by omega]
  rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hnoop : ∀ (l : List ℕ), (∀ j ∈ l, st.dIn (j + 1) = false) →
      l.foldl (alg3Phase1Step S) st = st := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro hall
      rw [List.foldl_cons, alg3Phase1Step_of_false S st a (hall a List.mem_cons_self)]
      exact ih fun j hj => hall j (List.mem_cons_of_mem a hj)
  rw [hnoop]
  intro j hj
  rw [List.mem_range'] at hj
  obtain ⟨t, ht, rfl⟩ := hj
  rw [hB _ (by omega) (by omega)]
  exact levelBoundBitvec_false_of_mem_Ioc hS hkn hy (by omega) (by omega)

omit [LinearOrder α] in
/-- Folding `setRange · lb rb true true` over a list of triples sets `q` to `true` iff `q` lies
in at least one `[lb, rb]` in the list. -/
private theorem foldl_setRange_true_apply (l : List (α × ℕ × ℕ)) (d : ℕ → Bool) (q : ℕ) :
    (l.foldl (fun f e => setRange f e.2.1 e.2.2 true true) d) q =
      if ∃ e ∈ l, e.2.1 ≤ q ∧ q ≤ e.2.2 then true else d q := by
  induction l generalizing d with
  | nil => simp
  | cons e rest ih =>
    rw [List.foldl_cons, ih]
    by_cases hr : ∃ e' ∈ rest, e'.2.1 ≤ q ∧ q ≤ e'.2.2
    · have hc : ∃ e' ∈ e :: rest, e'.2.1 ≤ q ∧ q ≤ e'.2.2 := by
        obtain ⟨e', h1, h2⟩ := hr; exact ⟨e', List.mem_cons_of_mem e h1, h2⟩
      simp only [hr, hc, ↓reduceIte]
    · simp only [hr, ↓reduceIte, setRange_apply]
      by_cases he : e.2.1 ≤ q ∧ q ≤ e.2.2
      · have hc : ∃ e' ∈ e :: rest, e'.2.1 ≤ q ∧ q ≤ e'.2.2 := ⟨e, List.mem_cons_self, he⟩
        simp only [he.1, he.2, and_self, hc, ↓reduceIte, ite_self]
      · have hnc : ¬ ∃ e' ∈ e :: rest, e'.2.1 ≤ q ∧ q ≤ e'.2.2 := by
          rintro ⟨e', hmem, hq⟩
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact he hq
          · exact hr ⟨e', hrest, hq⟩
        simp only [he, hnc, ↓reduceIte]

/-- Dropping the first character of a `(k + 1)`-mer yields a `k`-mer in `RT_k(S)`. -/
private theorem drop_one_mem_rtLevel {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hklt : k < S.length) {v : List α} (hv : v ∈ rtLevel S (k + 1)) :
    v.drop 1 ∈ rtLevel S k := by
  obtain ⟨r, hr, rfl⟩ := mem_rtLevel_iff.mp hv
  refine mem_rtLevel_iff.mpr ⟨r.rotate 1, rotate_mem_bwtMatrix_of_mem hS hr 1, ?_⟩
  have hr_len : r.length = S.length := length_of_mem_bwtMatrix hr
  apply List.ext_getElem
  · simp [List.length_take, List.length_rotate, hr_len]; omega
  · intro j hj1 hj2
    simp only [List.getElem_take, List.getElem_rotate, List.getElem_drop]
    congr 1; rw [hr_len, Nat.mod_eq_of_lt (by simp [hr_len] at hj1; omega)]; omega

/-! ## Modular Phase 1 invariant and step proof for `1 ≤ k < |S|` -/

/-- Phase 1 loop invariant for `1 ≤ k < |S|` after processing prefix `done` of
`(rtLevel S k).sort (· ≤ ·)` with remaining suffix `rem`. -/
private structure Alg3Phase1Inv (S : List α) (k : ℕ) (done rem : List (List α))
    (st : Alg3State) : Prop where
  i_eq : ∀ y rest, rem = y :: rest → st.i = rtLb S y
  dIn_len : st.dIn S.length = true
  dOut_len : st.dOut S.length = true
  dIn_done : ∀ z ∈ done, ∀ p, rtLb S z ≤ p → p ≤ rtRb S z →
    (st.dIn p = true ↔ ¬ ((∃ x, (deBruijnGraph S k).IsFusibleEdge x z) ∧ rtLb S z < p))
  dIn_rem : ∀ z ∈ rem, ∀ p, rtLb S z ≤ p → p ≤ rtRb S z →
    st.dIn p = levelBoundBitvec S k p
  dOut_done : ∀ v ∈ rtLevel S (k + 1), v.drop 1 ∈ done → ∀ q, rtLb S v ≤ q → q ≤ rtRb S v →
    (st.dOut q = true ↔
      ¬ ((deBruijnGraph S k).IsFusibleEdge (rtParent v) (v.drop 1) ∧ rtLb S v < q))
  dOut_rem : ∀ v ∈ rtLevel S (k + 1), v.drop 1 ∈ rem → ∀ q, rtLb S v ≤ q → q ≤ rtRb S v →
    st.dOut q = levelBoundBitvec S k q

/-- In-place `dOut` boundary check lemma: at step `y` in Phase 1, `st.dOut lb && st.dOut (rb + 1)`
agrees with `levelBoundBitvec S k lb && levelBoundBitvec S k (rb + 1)`, hence characterizes
`¬ rtHasSiblings S (c :: y)`. -/
private theorem alg3Phase1_dOut_check {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hklt : k < S.length) {done : List (List α)} {y : List α}
    {rest : List (List α)} (hL : (rtLevel S k).sort (· ≤ ·) = done ++ y :: rest)
    {st : Alg3State} (hinv : Alg3Phase1Inv S k done (y :: rest) st)
    {c : α} (hc : c ∈ weinerChars S y) :
    (st.dOut (rtLb S (c :: y)) = true ∧ st.dOut (rtRb S (c :: y) + 1) = true) ↔
      ¬ rtHasSiblings S (c :: y) := by
  have hy_lvl : y ∈ rtLevel S k := (Finset.mem_sort (· ≤ ·)).mp (by rw [hL]; simp)
  have hy_len : y.length = k := length_of_mem_rtLevel (by omega) hy_lvl
  have hcy_lvl : c :: y ∈ rtLevel S (k + 1) := by
    have hm := (mem_weinerChars_iff.mp hc).2
    rw [weinerTarget_of_lt (by omega)] at hm
    simpa [hy_len] using mem_rtLevel_of_mem_rtNodes hm
  have hcyN := mem_rtNodes_of_mem_rtLevel (by omega) hcy_lvl
  have hdOut_lb : st.dOut (rtLb S (c :: y)) = levelBoundBitvec S k (rtLb S (c :: y)) :=
    hinv.dOut_rem (c :: y) hcy_lvl (by simp) _ le_rfl (rtLb_le_rtRb hcyN)
  have hdOut_rb : st.dOut (rtRb S (c :: y) + 1) = levelBoundBitvec S k (rtRb S (c :: y) + 1) := by
    by_cases hlt_n : rtRb S (c :: y) + 1 < S.length
    · have hp_M : rtRb S (c :: y) + 1 < (bwtMatrix S).length := by
        rw [length_bwtMatrix hS.ne_nil]; exact hlt_n
      let w := ((bwtMatrix S)[rtRb S (c :: y) + 1]'hp_M).take (k + 1)
      have hw_lvl : w ∈ rtLevel S (k + 1) :=
        mem_rtLevel_iff.mpr ⟨_, List.getElem_mem hp_M, rfl⟩
      have hwN := mem_rtNodes_of_mem_rtLevel (by omega) hw_lvl
      have hw_len : w.length = k + 1 := length_of_mem_rtLevel (by omega) hw_lvl
      have hbounds_w := (take_getElem_bwtMatrix_eq_iff hwN hp_M).mp (by rw [hw_len])
      have hcy_lt_w : c :: y < w := by
        rcases lt_trichotomy (c :: y) w with hlt | heq | hgt
        · exact hlt
        · exfalso
          have h1 := (take_getElem_bwtMatrix_eq_iff hcyN hp_M).mp
            (by rw [List.length_cons, hy_len]; exact heq.symm)
          omega
        · have := rtRb_lt_rtLb_of_lt (by omega) hw_lvl hcy_lvl hgt
          have := rtLb_le_rtRb hcyN; omega
      have hw_lb : rtLb S w = rtRb S (c :: y) + 1 := by
        have := rtRb_lt_rtLb_of_lt (by omega) hcy_lvl hw_lvl hcy_lt_w; omega
      by_cases hBt : levelBoundBitvec S k (rtRb S (c :: y) + 1) = true
      · rw [hBt]
        have hwd_mem : w.drop 1 ∈ done ∨ w.drop 1 ∈ y :: rest := by
          have h := (Finset.mem_sort (· ≤ ·)).mpr (drop_one_mem_rtLevel hS hklt hw_lvl)
          rwa [hL, List.mem_append] at h
        rcases hwd_mem with hwd | hwr
        · exact (hinv.dOut_done w hw_lvl hwd _ hbounds_w.1 hbounds_w.2).mpr
            (by rw [hw_lb]; simp)
        · rw [hinv.dOut_rem w hw_lvl hwr _ hbounds_w.1 hbounds_w.2, hBt]
      · have hBf : levelBoundBitvec S k (rtRb S (c :: y) + 1) = false :=
          Bool.eq_false_iff.mpr hBt
        rw [hBf]
        have hnrm : ¬ rtIsRightmostSibling S (c :: y) := fun hrm =>
          hBt ((levelBoundBitvec_rightmost_iff hS hklt hcy_lvl).mp hrm)
        have hrs : rtHasRightSibling S (c :: y) :=
          rtHasRightSibling_iff_not_rightmost.mpr hnrm
        obtain ⟨w', hw'_ch, hlt'⟩ := (rtHasRightSibling_iff S (c :: y)).mp hrs
        have hpar_lvl : rtParent (c :: y) ∈ rtLevel S k :=
          rtParent_mem_rtLevel (by omega) hcy_lvl
        have hparN := mem_rtNodes_of_mem_rtLevel (by omega) hpar_lvl
        have hw'_lvl : w' ∈ rtLevel S (k + 1) := by
          have hm := (mem_rtChildren_iff.mp hw'_ch).1
          rwa [length_of_mem_rtLevel (by omega) hpar_lvl] at hm
        have hw'_N := mem_rtNodes_of_mem_rtLevel (by omega) hw'_lvl
        have hw'_sub := rtInterval_subset_of_prefix hw'_N (mem_rtChildren_iff.mp hw'_ch).2
        have hcy_sub := rtInterval_subset_of_prefix hcyN
          (mem_rtChildren_iff.mp (mem_rtChildren_rtParent (by omega) hcy_lvl)).2
        have hlt_rb := rtRb_lt_rtLb_of_lt (by omega) hcy_lvl hw'_lvl hlt'
        have hcy_lb_le := rtLb_le_rtRb hcyN
        have hw'_lb_le := rtLb_le_rtRb hw'_N
        have hpar_take : ((bwtMatrix S)[rtRb S (c :: y) + 1]'hp_M).take k =
            rtParent (c :: y) := by
          have h := (take_getElem_bwtMatrix_eq_iff hparN hp_M).mpr ⟨by omega, by omega⟩
          rwa [length_of_mem_rtLevel (by omega) hpar_lvl] at h
        have hw_head : w.head? = some c := by
          have htake_k : w.take k = rtParent (c :: y) := by
            simp only [w, List.take_take, Nat.min_eq_left (Nat.le_succ k), hpar_take]
          have hhh := congrArg (·.head?) htake_k
          simp only [List.head?_take, show k ≠ 0 by omega, ↓reduceIte] at hhh
          exact hhh.trans (head?_rtParent_cons c (List.ne_nil_of_length_pos (by omega)))
        have hw_cons : w = c :: w.drop 1 := by
          cases hw_c : w with
          | nil => simp [hw_c] at hw_head
          | cons a t =>
            simp only [hw_c, List.head?_cons, Option.some.injEq] at hw_head
            simp [hw_head]
        have hy_lt_wd : y < w.drop 1 := by
          rw [hw_cons] at hcy_lt_w
          cases hcy_lt_w with
          | rel hlt_cc => exact absurd hlt_cc (lt_irrefl c)
          | cons hlt_t => exact hlt_t
        have hdone_lt : ∀ z ∈ done, z < y := by
          intro z hz
          have hpw : ((rtLevel S k).sort (· ≤ ·)).Pairwise (· < ·) :=
            ((Finset.pairwise_sort (rtLevel S k) (· ≤ ·)).and
              (Finset.sort_nodup (rtLevel S k) (· ≤ ·))).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
          rw [hL, List.pairwise_append] at hpw
          exact hpw.2.2 z hz y List.mem_cons_self
        have hwd_rem : w.drop 1 ∈ y :: rest := by
          have h := (Finset.mem_sort (· ≤ ·)).mpr (drop_one_mem_rtLevel hS hklt hw_lvl)
          rw [hL, List.mem_append] at h
          exact h.resolve_left fun hd => not_lt_of_gt hy_lt_wd (hdone_lt _ hd)
        rw [hinv.dOut_rem w hw_lvl hwd_rem _ hbounds_w.1 hbounds_w.2, hBf]
    · have hrb_lt : rtRb S (c :: y) < S.length := by
        rw [← length_bwtMatrix hS.ne_nil]; exact rtRb_lt_length_bwtMatrix hcyN
      have heq_n : rtRb S (c :: y) + 1 = S.length := by omega
      rw [heq_n, hinv.dOut_len]
      exact ((levelBoundBitvec_eq_true_iff S k S.length).mpr (Or.inr (Or.inl rfl))).symm
  rw [hdOut_lb, hdOut_rb]
  exact (levelBoundBitvec_no_siblings_iff hS hklt hcy_lvl).symm

/-- Single outer-block preservation of `Alg3Phase1Inv` when `1 ≤ k < |S|`. -/
private theorem alg3Phase1_step_lt {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hklt : k < S.length) {done : List (List α)} {y : List α}
    {rest : List (List α)} (hL : (rtLevel S k).sort (· ≤ ·) = done ++ y :: rest)
    {st : Alg3State} (hinv : Alg3Phase1Inv S k done (y :: rest) st) :
    Alg3Phase1Inv S k (done ++ [y]) rest (alg3Phase1Step S st (rtRb S y)) := by
  have hy_lvl : y ∈ rtLevel S k := (Finset.mem_sort (· ≤ ·)).mp (by rw [hL]; simp)
  have hyN := mem_rtNodes_of_mem_rtLevel (by omega) hy_lvl
  have hy_len : y.length = k := length_of_mem_rtLevel (by omega) hy_lvl
  have hy_rb_lt : rtRb S y < S.length := by
    rw [← length_bwtMatrix hS.ne_nil]; exact rtRb_lt_length_bwtMatrix hyN
  have hst_i : st.i = rtLb S y := hinv.i_eq y rest rfl
  have hL_nd : ((rtLevel S k).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ (· ≤ ·)
  have hdone_ne_y : ∀ z ∈ done, z ≠ y := by
    intro z hz hzy
    have hnd := hL ▸ hL_nd
    rw [List.nodup_append] at hnd
    exact hnd.2.2 z hz y List.mem_cons_self hzy
  have hrest_ne_y : ∀ z ∈ rest, z ≠ y := by
    intro z hz hzy
    have hnd := hL ▸ hL_nd
    rw [List.nodup_append, List.nodup_cons] at hnd
    exact hnd.2.1.1 (hzy ▸ hz)
  have hdIn_end : st.dIn (rtRb S y + 1) = true := by
    cases rest with
    | nil =>
      have hrb_n : rtRb S y + 1 = S.length := by
        have hflat := range_eq_flatMap_rtLevel hS (by omega : k ≤ S.length)
        rw [hL, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hflat
        have hsz := rtSize_pos hyN
        have hsz_eq := rtSize_eq_rtRb_sub_rtLb_add_one hyN
        have hlb_le := rtLb_le_rtRb hyN
        have hlast_eq := congrArg List.getLast? hflat
        rw [List.getLast?_append_of_ne_nil _ (by simp; omega),
          List.getLast?_range', List.getLast?_range] at hlast_eq
        have hpos := hS.length_pos
        simp only [show rtSize S y ≠ 0 by omega, show S.length ≠ 0 by omega, ↓reduceIte,
          Option.some.injEq] at hlast_eq
        omega
      rw [hrb_n]; exact hinv.dIn_len
    | cons y₂ rest₂ =>
      have hchain := (rtLevel_sort_chain hS (by omega : k ≤ S.length) (done ++ [y]) (y₂ :: rest₂)
        (by simpa [List.append_assoc] using hL) y₂ rest₂ rfl).2 y (by simp)
      have hy2_lvl : y₂ ∈ rtLevel S k := (Finset.mem_sort (· ≤ ·)).mp (by rw [hL]; simp)
      rw [hchain, hinv.dIn_rem y₂ (List.mem_cons_of_mem y List.mem_cons_self) (rtLb S y₂)
        le_rfl (rtLb_le_rtRb (mem_rtNodes_of_mem_rtLevel (by omega) hy2_lvl)), ← hchain]
      exact (levelBoundBitvec_eq_true_iff S k _).mpr (Or.inr (Or.inr ⟨y, hy_lvl, rfl⟩))
  have hM_eq : getIntervals S st.i (rtRb S y) =
      ((weinerChars S y).sort (· ≤ ·)).map fun c => (c, rtLb S (c :: y), rtRb S (c :: y)) := by
    rw [hst_i]; exact getIntervals_eq_weinerChars hS hyN (by omega)
  let st1 := alg3Phase1Step S st (rtRb S y)
  have hst1_props :
      st1.i = rtRb S y + 1 ∧
      st1.dIn S.length = true ∧
      st1.dOut S.length = true ∧
      (∀ p,
        (rtLb S y ≤ p ∧ p ≤ rtRb S y →
          (st1.dIn p = true ↔ ¬ ((∃ x, (deBruijnGraph S k).IsFusibleEdge x y) ∧ rtLb S y < p))) ∧
        (¬ (rtLb S y ≤ p ∧ p ≤ rtRb S y) → st1.dIn p = st.dIn p)) ∧
      (∀ v ∈ rtLevel S (k + 1), ∀ q, rtLb S v ≤ q → q ≤ rtRb S v →
        (v.drop 1 = y →
          (st1.dOut q = true ↔
            ¬ ((deBruijnGraph S k).IsFusibleEdge (rtParent v) y ∧ rtLb S v < q))) ∧
        (v.drop 1 ≠ y → st1.dOut q = st.dOut q)) := by
    by_cases hfus : ∃ x, (deBruijnGraph S k).IsFusibleEdge x y
    · obtain ⟨c, hc, huniq, hns⟩ := (lem_key_exists hS hk1 hklt hy_lvl).mpr hfus
      rw [weinerTarget_of_lt (by omega)] at hns
      have hwl_eq : weinerChars S y = {c} := by
        obtain ⟨d, hd⟩ := Finset.card_eq_one.mp ((hasUniqueWeinerLink_iff S y).mp huniq)
        have hcd : c = d := Finset.mem_singleton.mp (hd ▸ hc)
        rwa [← hcd] at hd
      have hM1 : getIntervals S st.i (rtRb S y) = [(c, rtLb S (c :: y), rtRb S (c :: y))] := by
        rw [hM_eq, hwl_eq]; simp
      have hB1 := (alg3Phase1_dOut_check hS hk1 hklt hL hinv hc).mpr hns
      have hst1_eq : st1 =
          { i := rtRb S y + 1
            dOut := setRange st.dOut (rtLb S (c :: y)) (rtRb S (c :: y)) true false
            dIn := setRange st.dIn (rtLb S y) (rtRb S y) true false } := by
        simpa [st1, hst_i] using alg3Phase1Step_of_fusible S st (rtRb S y) hdIn_end hM1 hB1
      have hcy_lvl : c :: y ∈ rtLevel S (k + 1) := by
        have hm := (mem_weinerChars_iff.mp hc).2
        rw [weinerTarget_of_lt (by omega)] at hm
        simpa [hy_len] using mem_rtLevel_of_mem_rtNodes hm
      have hcy_rb_lt : rtRb S (c :: y) < S.length := by
        rw [← length_bwtMatrix hS.ne_nil]
        exact rtRb_lt_length_bwtMatrix (mem_rtNodes_of_mem_rtLevel (by omega) hcy_lvl)
      rw [hst1_eq]
      refine ⟨rfl,
        by simp [setRange_apply, show ¬ S.length ≤ rtRb S y by omega, hinv.dIn_len],
        by simp [setRange_apply, show ¬ S.length ≤ rtRb S (c :: y) by omega, hinv.dOut_len],
        fun p => ⟨fun hp => ?_, fun hnp => ?_⟩,
        fun v hv q hql hqr => ⟨fun hvy => ?_, fun hnvy => ?_⟩⟩
      · simp only [setRange_apply, hp, ↓reduceIte, hfus, true_and]
        by_cases hpeq : p = rtLb S y
        · simp [hpeq]
        · simp [hpeq, show rtLb S y < p by omega]
      · simp [setRange_apply, hnp]
      · have hv_eq : v = c :: y := by
          have hv_len : v.length = k + 1 := length_of_mem_rtLevel (by omega) hv
          cases hv_c : v with
          | nil => simp [hv_c] at hv_len
          | cons d t =>
            have ht : t = y := by simpa [hv_c] using hvy
            subst t
            have hd_wl : d ∈ weinerChars S y := by
              have hdN := mem_rtNodes_of_mem_rtLevel (by omega) (hv_c ▸ hv)
              obtain ⟨r, hr, htake, hlast⟩ :=
                (cons_mem_rtNodes_iff_exists_leaf (by omega) d).mp hdN
              exact (mem_weinerChars_iff_exists_leaf hS hyN d).mpr ⟨r, hr, htake, hlast⟩
            rw [hwl_eq, Finset.mem_singleton] at hd_wl; rw [hd_wl]
        subst hv_eq
        have hfus_cy : (deBruijnGraph S k).IsFusibleEdge (rtParent (c :: y)) y :=
          (lem_key hS hk1 hklt hy_lvl c).mp ⟨hwl_eq, hns⟩
        simp only [setRange_apply, hql, hqr, and_self, ↓reduceIte, hfus_cy, true_and]
        by_cases hqeq : q = rtLb S (c :: y)
        · simp [hqeq]
        · simp [hqeq, show rtLb S (c :: y) < q by omega]
      · have hne_v : v ≠ c :: y := fun h => hnvy (by simp [h])
        have hnot_in : ¬ (rtLb S (c :: y) ≤ q ∧ q ≤ rtRb S (c :: y)) := by
          rintro ⟨h1, h2⟩
          rcases lt_trichotomy v (c :: y) with hlt | heq | hgt
          · have := rtRb_lt_rtLb_of_lt (by omega) hv hcy_lvl hlt; omega
          · exact hne_v heq
          · have := rtRb_lt_rtLb_of_lt (by omega) hcy_lvl hv hgt; omega
        simp [setRange_apply, hnot_in]
    · have hnf : ∀ c lb rb, getIntervals S st.i (rtRb S y) = [(c, lb, rb)] →
          ¬ (st.dOut lb = true ∧ st.dOut (rb + 1) = true) := by
        intro c lb rb hM1 hB1
        rw [hM_eq] at hM1
        have hcard1 : ((weinerChars S y).sort (· ≤ ·)).length = 1 := by
          have := congrArg List.length hM1; simpa using this
        cases hsort : (weinerChars S y).sort (· ≤ ·) with
        | nil => simp [hsort] at hcard1
        | cons c' rest' =>
          cases rest' with
          | cons _ _ => simp [hsort] at hcard1
          | nil =>
            rw [hsort] at hM1
            simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
              and_true] at hM1
            rcases hM1 with ⟨rfl, rfl, rfl⟩
            have hwl_eq : weinerChars S y = {c'} := by
              ext d; rw [← Finset.mem_sort (· ≤ ·), hsort, List.mem_singleton, Finset.mem_singleton]
            have hc' : c' ∈ weinerChars S y := by rw [hwl_eq]; exact Finset.mem_singleton_self _
            have hns := (alg3Phase1_dOut_check hS hk1 hklt hL hinv hc').mp hB1
            exact hfus ⟨rtParent (c' :: y), (lem_key hS hk1 hklt hy_lvl c').mp ⟨hwl_eq, hns⟩⟩
      have hst1_eq := alg3Phase1Step_of_nonfusible S st (rtRb S y) hdIn_end hnf
      have hnf_v : ∀ v ∈ rtLevel S (k + 1), v.drop 1 = y →
          ¬ (deBruijnGraph S k).IsFusibleEdge (rtParent v) y := fun v _ _ h => hfus ⟨_, h⟩
      refine ⟨by simp [st1, hst1_eq],
        by simp [st1, hst1_eq, hst_i, setRange_apply,
          show ¬ S.length ≤ rtRb S y by omega, hinv.dIn_len],
        ?_, fun p => ⟨fun hp => ?_, fun hnp => ?_⟩,
        fun v hv q hql hqr => ⟨fun hvy => ?_, fun hnvy => ?_⟩⟩
      · rw [show st1.dOut S.length = _ from congrArg (fun s => s.dOut S.length) hst1_eq]
        dsimp only
        rw [foldl_setRange_true_apply, hM_eq]
        have hnot : ¬ ∃ e ∈ ((weinerChars S y).sort (· ≤ ·)).map
            (fun c => (c, rtLb S (c :: y), rtRb S (c :: y))),
            e.2.1 ≤ S.length ∧ S.length ≤ e.2.2 := by
          rintro ⟨e, he, _, hle⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
          dsimp only at hle
          have hc' := (Finset.mem_sort (· ≤ ·)).mp hc
          have hcyN : c :: y ∈ rtNodes S := by
            have := (mem_weinerChars_iff.mp hc').2; rwa [weinerTarget_of_lt (by omega)] at this
          have hrb := rtRb_lt_length_bwtMatrix hcyN
          rw [length_bwtMatrix hS.ne_nil] at hrb; omega
        simp only [hnot, ↓reduceIte, hinv.dOut_len]
      · rw [show st1.dIn p = _ from congrArg (fun s => s.dIn p) hst1_eq]
        dsimp only
        rw [hst_i, setRange_apply]
        simp only [hp.1, hp.2, and_self, ↓reduceIte, ite_self, hfus, false_and,
          not_false_eq_true]
      · rw [show st1.dIn p = _ from congrArg (fun s => s.dIn p) hst1_eq]
        dsimp only
        rw [hst_i, setRange_apply]
        simp only [hnp, ↓reduceIte]
      · rw [show st1.dOut q = _ from congrArg (fun s => s.dOut q) hst1_eq]
        dsimp only
        rw [foldl_setRange_true_apply, hM_eq]
        have hv_len : v.length = k + 1 := length_of_mem_rtLevel (by omega) hv
        cases hv_c : v with
        | nil => simp [hv_c] at hv_len
        | cons d t =>
          have ht : t = y := by simpa [hv_c] using hvy
          subst t
          have hd_wl : d ∈ weinerChars S y := by
            have hdN := mem_rtNodes_of_mem_rtLevel (by omega) (hv_c ▸ hv)
            obtain ⟨r, hr, htake, hlast⟩ :=
              (cons_mem_rtNodes_iff_exists_leaf (by omega) d).mp hdN
            exact (mem_weinerChars_iff_exists_leaf hS hyN d).mpr ⟨r, hr, htake, hlast⟩
          have hex : ∃ e ∈ ((weinerChars S y).sort (· ≤ ·)).map
              (fun c => (c, rtLb S (c :: y), rtRb S (c :: y))), e.2.1 ≤ q ∧ q ≤ e.2.2 :=
            ⟨(d, rtLb S (d :: y), rtRb S (d :: y)),
              List.mem_map.mpr ⟨d, (Finset.mem_sort (· ≤ ·)).mpr hd_wl, rfl⟩,
              by simpa [hv_c] using hql, by simpa [hv_c] using hqr⟩
          have hnf_dy := hnf_v (d :: y) (hv_c ▸ hv) (by simp)
          simp only [hex, ↓reduceIte, hnf_dy, false_and, not_false_eq_true]
      · rw [show st1.dOut q = _ from congrArg (fun s => s.dOut q) hst1_eq]
        dsimp only
        rw [foldl_setRange_true_apply, hM_eq]
        have hnot : ¬ ∃ e ∈ ((weinerChars S y).sort (· ≤ ·)).map
            (fun c => (c, rtLb S (c :: y), rtRb S (c :: y))), e.2.1 ≤ q ∧ q ≤ e.2.2 := by
          rintro ⟨e, he, h1, h2⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
          dsimp only at h1 h2
          have hc' := (Finset.mem_sort (· ≤ ·)).mp hc
          have hcy_lvl : c :: y ∈ rtLevel S (k + 1) := by
            have hm := (mem_weinerChars_iff.mp hc').2
            rw [weinerTarget_of_lt (by omega)] at hm
            simpa [hy_len] using mem_rtLevel_of_mem_rtNodes hm
          have hne_v : v ≠ c :: y := fun h => hnvy (by simp [h])
          rcases lt_trichotomy v (c :: y) with hlt | heq | hgt
          · have := rtRb_lt_rtLb_of_lt (by omega) hv hcy_lvl hlt; omega
          · exact hne_v heq
          · have := rtRb_lt_rtLb_of_lt (by omega) hcy_lvl hv hgt; omega
        simp only [hnot, ↓reduceIte]
  refine
    { i_eq := fun y₂ rest₂ hrest => by
        rw [hst1_props.1]
        exact (rtLevel_sort_chain hS (by omega : k ≤ S.length) (done ++ [y]) (y₂ :: rest₂)
          (by rw [hL, hrest]; simp [List.append_assoc]) y₂ rest₂ rfl).2 y (by simp)
      dIn_len := hst1_props.2.1
      dOut_len := hst1_props.2.2.1
      dIn_done := fun z hz p h1 h2 => by
        rw [List.mem_append, List.mem_singleton] at hz
        rcases hz with hzd | rfl
        · have hz_lvl : z ∈ rtLevel S k :=
            (Finset.mem_sort (· ≤ ·)).mp (hL.symm ▸ List.mem_append_left _ hzd)
          have hnot : ¬ (rtLb S y ≤ p ∧ p ≤ rtRb S y) := by
            rintro ⟨ha, hb⟩
            rcases lt_trichotomy z y with hlt | heq | hgt
            · have := rtRb_lt_rtLb_of_lt (by omega) hz_lvl hy_lvl hlt; omega
            · exact hdone_ne_y z hzd heq
            · have := rtRb_lt_rtLb_of_lt (by omega) hy_lvl hz_lvl hgt; omega
          rw [(hst1_props.2.2.2.1 p).2 hnot]
          exact hinv.dIn_done z hzd p h1 h2
        · exact (hst1_props.2.2.2.1 p).1 ⟨h1, h2⟩
      dIn_rem := fun z hz p h1 h2 => by
        have hz_lvl : z ∈ rtLevel S k :=
          (Finset.mem_sort (· ≤ ·)).mp
            (hL.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem y hz))
        have hnot : ¬ (rtLb S y ≤ p ∧ p ≤ rtRb S y) := by
          rintro ⟨ha, hb⟩
          rcases lt_trichotomy z y with hlt | heq | hgt
          · have := rtRb_lt_rtLb_of_lt (by omega) hz_lvl hy_lvl hlt; omega
          · exact hrest_ne_y z hz heq
          · have := rtRb_lt_rtLb_of_lt (by omega) hy_lvl hz_lvl hgt; omega
        rw [(hst1_props.2.2.2.1 p).2 hnot]
        exact hinv.dIn_rem z (List.mem_cons_of_mem y hz) p h1 h2
      dOut_done := fun v hv hvd q h1 h2 => by
        rw [List.mem_append, List.mem_singleton] at hvd
        rcases hvd with hvd' | hvy
        · rw [(hst1_props.2.2.2.2 v hv q h1 h2).2 (hdone_ne_y _ hvd')]
          exact hinv.dOut_done v hv hvd' q h1 h2
        · rw [hvy]
          exact (hst1_props.2.2.2.2 v hv q h1 h2).1 hvy
      dOut_rem := fun v hv hvr q h1 h2 => by
        rw [(hst1_props.2.2.2.2 v hv q h1 h2).2 (hrest_ne_y _ hvr)]
        exact hinv.dOut_rem v hv (List.mem_cons_of_mem y hvr) q h1 h2 }

/-- Induction of `Alg3Phase1Inv` over all `k`-mer blocks when `1 ≤ k < |S|`. -/
private theorem alg3Phase1_inv_lt {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hklt : k < S.length) :
    let st := alg3Phase1 S (levelBoundBitvec S k)
    (∀ z ∈ rtLevel S k, ∀ p, rtLb S z ≤ p → p ≤ rtRb S z →
      (st.dIn p = true ↔ ¬ ((∃ x, (deBruijnGraph S k).IsFusibleEdge x z) ∧ rtLb S z < p))) ∧
    (∀ v ∈ rtLevel S (k + 1), ∀ q, rtLb S v ≤ q → q ≤ rtRb S v →
      (st.dOut q = true ↔
        ¬ ((deBruijnGraph S k).IsFusibleEdge (rtParent v) (v.drop 1) ∧ rtLb S v < q))) := by
  have hgen : ∀ (rem done : List (List α)), (rtLevel S k).sort (· ≤ ·) = done ++ rem →
      ∀ st, Alg3Phase1Inv S k done rem st →
        Alg3Phase1Inv S k ((rtLevel S k).sort (· ≤ ·)) []
          (rem.foldl
            (fun s y => (List.range' (rtLb S y) (rtSize S y)).foldl (alg3Phase1Step S) s) st) := by
    intro rem
    induction rem with
    | nil =>
      intro done hL st hinv
      rw [List.append_nil] at hL; rw [hL]; simpa using hinv
    | cons y rest ih =>
      intro done hL st hinv
      have hy_lvl : y ∈ rtLevel S k := (Finset.mem_sort (· ≤ ·)).mp (by rw [hL]; simp)
      rw [List.foldl_cons, alg3Phase1_block_eq hS (by omega) hy_lvl st
        (fun p h1 h2 => hinv.dIn_rem y List.mem_cons_self p (by omega) h2)]
      exact ih (done ++ [y]) (by simpa [List.append_assoc] using hL) _
        (alg3Phase1_step_lt hS hk1 hklt hL hinv)
  have hBn : levelBoundBitvec S k S.length = true :=
    (levelBoundBitvec_eq_true_iff S k S.length).mpr (Or.inr (Or.inl rfl))
  have hinit : Alg3Phase1Inv S k [] ((rtLevel S k).sort (· ≤ ·))
      { i := 0, dOut := levelBoundBitvec S k, dIn := levelBoundBitvec S k } :=
    { i_eq := fun y rest hL => ((rtLevel_sort_chain hS (by omega) [] _ rfl y rest hL).1 rfl).symm
      dIn_len := hBn
      dOut_len := hBn
      dIn_done := fun _ h => absurd h List.not_mem_nil
      dIn_rem := fun _ _ _ _ _ => rfl
      dOut_done := fun _ _ h => absurd h List.not_mem_nil
      dOut_rem := fun _ _ _ _ _ _ => rfl }
  have hfinal := hgen ((rtLevel S k).sort (· ≤ ·)) [] rfl _ hinit
  have hphase_eq : alg3Phase1 S (levelBoundBitvec S k) =
      ((rtLevel S k).sort (· ≤ ·)).foldl
        (fun s y => (List.range' (rtLb S y) (rtSize S y)).foldl (alg3Phase1Step S) s)
        { i := 0, dOut := levelBoundBitvec S k, dIn := levelBoundBitvec S k } := by
    rw [alg3Phase1_eq, ← range_eq_flatMap_rtLevel hS (by omega : k ≤ S.length), List.foldl_flatMap]
  rw [← hphase_eq] at hfinal
  exact ⟨fun z hz => hfinal.dIn_done z ((Finset.mem_sort (· ≤ ·)).mpr hz),
    fun v hv => hfinal.dOut_done v hv
      ((Finset.mem_sort (· ≤ ·)).mpr (drop_one_mem_rtLevel hS hklt hv))⟩

/-- Matching Phase 1 outputs to `altTunnelDIn` and `altTunnelDOut` when `1 ≤ k < |S|` and
`|RT_k(S)| < |S|`. -/
private theorem alg3Phase1_match_alt_lt {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hklt : k < S.length) (hcard : (rtLevel S k).card < S.length) :
    let st := alg3Phase1 S (levelBoundBitvec S k)
    (∀ p : Fin S.length,
      st.dIn p.1 = altTunnelDIn S hS (maximalFusiblePrefixIntervals S k) p) ∧
    (∀ p : Fin S.length,
      st.dOut p.1 = altTunnelDOut S hS (maximalFusiblePrefixIntervals S k) p) := by
  classical
  dsimp only
  have hkn : k ≤ S.length := by omega
  have hfinal := alg3Phase1_inv_lt hS hk1 hklt
  have hthm := thm_dbg_fps_bwt_pis hS hk1 hkn
  -- Helper: column left boundary `LF^m[pi.lb] = rtLb S path[path.length - 1 - m]`.
  have hcol_lb_eq : ∀ {path : List (List α)} (hpath : path ∈ maximalFusiblePaths S k)
      {m : ℕ} (hm : m < path.length),
      let pi := pathToPrefixInterval S path
      let hpi := ((isSelfDisjointPrefixInterval_iff S hS pi).mp (hthm.1 path hpath).2.1).1
      (lfIter S hS (m : ℤ) ⟨pi.lb, by have := (isPrefixInterval_iff S hS pi).mp hpi; omega⟩).1 =
        rtLb S (path[path.length - 1 - m]'(by omega)) := by
    intro path hpath m hm pi hpi
    have hfp := ((isEndpointMaximalFusiblePath_iff S k path).mp
      ((mem_maximalFusiblePaths_iff hS hk1 hkn).mp hpath)).1
    have hpi' := (isPrefixInterval_iff S hS pi).mp hpi
    have hw_lvl : path[path.length - 1 - m]'(by omega) ∈ rtLevel S k :=
      mem_rtLevel_of_mem_isFusiblePath hS hkn hfp (List.getElem_mem _)
    have hwN := mem_rtNodes_of_mem_rtLevel hkn hw_lvl
    have hw_rb_lt : rtRb S (path[path.length - 1 - m]'(by omega)) < S.length := by
      rw [← length_bwtMatrix hS.ne_nil]; exact rtRb_lt_length_bwtMatrix hwN
    have hcol_lb := (prefixIntervalCol_pathToPrefixInterval hS hk1 hkn hfp hm
      (lfIter S hS (m : ℤ) ⟨pi.lb, by omega⟩)).mp
      (mem_prefixIntervalCol_iff.mpr ⟨_, le_rfl, hpi'.1, rfl⟩)
    have h_rb := (prefixIntervalCol_pathToPrefixInterval hS hk1 hkn hfp hm
      ⟨rtLb S (path[path.length - 1 - m]'(by omega)), by have := rtLb_le_rtRb hwN; omega⟩).mpr
      ⟨le_rfl, rtLb_le_rtRb hwN⟩
    obtain ⟨y₁, hy1l, hy1r, hy1_eq⟩ := mem_prefixIntervalCol_iff.mp h_rb
    change pi.lb ≤ y₁.1 at hy1l
    change y₁.1 ≤ pi.rb at hy1r
    have hcont1 := lfIter_prefixInterval_contiguous hpi (m := m)
      (by simp [pi, pathToPrefixInterval_eq]; omega) (t := y₁.1 - pi.lb) (by omega)
    have hy1_mk : (⟨pi.lb + (y₁.1 - pi.lb), by omega⟩ : Fin S.length) = y₁ := by
      apply Fin.ext; simp only; omega
    rw [hy1_mk, hy1_eq] at hcont1
    dsimp only at hcont1
    omega
  refine ⟨fun p => ?_, fun q => ?_⟩
  · have hp_M : p.1 < (bwtMatrix S).length := by rw [length_bwtMatrix hS.ne_nil]; exact p.2
    let z := ((bwtMatrix S)[p.1]'hp_M).take k
    have hz_lvl : z ∈ rtLevel S k := mem_rtLevel_iff.mpr ⟨_, List.getElem_mem hp_M, rfl⟩
    have hzN := mem_rtNodes_of_mem_rtLevel hkn hz_lvl
    have hbp := (take_getElem_bwtMatrix_eq_iff hzN hp_M).mp
      (by rw [length_of_mem_rtLevel hkn hz_lvl])
    apply Bool.eq_iff_iff.mpr
    rw [hfinal.1 z hz_lvl p.1 hbp.1 hbp.2, altTunnelDIn_eq_true_iff, not_iff_not]
    constructor
    · rintro ⟨⟨x, hfus⟩, hgt⟩
      obtain ⟨path, hpath, idx, hidx, _, hpy⟩ :=
        exists_mem_maximalFusiblePaths_of_isFusibleEdge hS hk1 hkn hcard hfus
      have hfp := ((isEndpointMaximalFusiblePath_iff S k path).mp
        ((mem_maximalFusiblePaths_iff hS hk1 hkn).mp hpath)).1
      let pi := pathToPrefixInterval S path
      let m := path.length - 1 - (idx + 1)
      have hm_idx : path.length - 1 - m = idx + 1 := by omega
      have hp_col : p ∈ prefixIntervalCol S hS pi m :=
        (prefixIntervalCol_pathToPrefixInterval hS hk1 hkn hfp (by omega) p).mpr
          (by simpa [hm_idx, hpy] using hbp)
      obtain ⟨y₀, hy0l, hy0r, hy0_eq⟩ := mem_prefixIntervalCol_iff.mp hp_col
      have hpi := ((isSelfDisjointPrefixInterval_iff S hS pi).mp (hthm.1 path hpath).2.1).1
      have hpi' := (isPrefixInterval_iff S hS pi).mp hpi
      have hcont0 := lfIter_prefixInterval_contiguous hpi (m := m)
        (by simp [pi, pathToPrefixInterval_eq]; omega) (t := y₀.1 - pi.lb) (by omega)
      have hy0_mk : (⟨pi.lb + (y₀.1 - pi.lb), by omega⟩ : Fin S.length) = y₀ := by
        apply Fin.ext; simp only; omega
      have hlb_eq := hcol_lb_eq hpath (by omega : m < path.length)
      simp only [hm_idx, hpy] at hlb_eq
      rw [hy0_mk, hy0_eq, hlb_eq] at hcont0
      refine ⟨pi, (maximalFusiblePrefixIntervals_eq S k).symm ▸ Finset.mem_image_of_mem _ hpath,
        y₀, m, by omega, hy0r, by simp [pi, pathToPrefixInterval_eq]; omega, hy0_eq⟩
    · rintro ⟨pi, hpi_m, y₀, m, hy0l, hy0r, hm_lt, rfl⟩
      rw [maximalFusiblePrefixIntervals_eq] at hpi_m
      obtain ⟨path, hpath, rfl⟩ := Finset.mem_image.mp hpi_m
      have hfp := ((isEndpointMaximalFusiblePath_iff S k path).mp
        ((mem_maximalFusiblePaths_iff hS hk1 hkn).mp hpath)).1
      have hfp' := (isFusiblePath_iff S k path).mp hfp
      have hm_w : m < path.length - 1 := by simpa [pathToPrefixInterval_eq] using hm_lt
      have hcol := (prefixIntervalCol_pathToPrefixInterval hS hk1 hkn hfp (by omega)
        (lfIter S hS (m : ℤ) y₀)).mp (mem_prefixIntervalCol_iff.mpr ⟨y₀, by omega, hy0r, rfl⟩)
      have hw_lvl : path[path.length - 1 - m]'(by omega) ∈ rtLevel S k :=
        mem_rtLevel_of_mem_isFusiblePath hS hkn hfp (List.getElem_mem _)
      have hw_eq : path[path.length - 1 - m]'(by omega) = z := by
        have ht :=
          (take_getElem_bwtMatrix_eq_iff (mem_rtNodes_of_mem_rtLevel hkn hw_lvl) hp_M).mpr hcol
        rw [length_of_mem_rtLevel hkn hw_lvl] at ht; exact ht.symm
      have hfus_e := hfp'.2.2 (path.length - 1 - (m + 1)) (by omega)
      have hidx : path.length - 1 - (m + 1) + 1 = path.length - 1 - m := by omega
      simp only [hidx, hw_eq] at hfus_e
      have hpi := ((isSelfDisjointPrefixInterval_iff S hS _).mp (hthm.1 path hpath).2.1).1
      have hpi' := (isPrefixInterval_iff S hS _).mp hpi
      have hcont0 := lfIter_prefixInterval_contiguous hpi (m := m)
        (by simp [pathToPrefixInterval_eq]; omega) (t := y₀.1 - (pathToPrefixInterval S path).lb)
        (by omega)
      have hy0_mk : (⟨(pathToPrefixInterval S path).lb +
          (y₀.1 - (pathToPrefixInterval S path).lb), by omega⟩ : Fin S.length) = y₀ := by
        apply Fin.ext; simp only; omega
      have hlb_eq := hcol_lb_eq hpath (by omega : m < path.length)
      rw [hw_eq] at hlb_eq
      rw [hy0_mk, hlb_eq] at hcont0
      exact ⟨⟨_, hfus_e⟩, by omega⟩
  · have hq_M : q.1 < (bwtMatrix S).length := by rw [length_bwtMatrix hS.ne_nil]; exact q.2
    let v := ((bwtMatrix S)[q.1]'hq_M).take (k + 1)
    have hv_lvl : v ∈ rtLevel S (k + 1) := mem_rtLevel_iff.mpr ⟨_, List.getElem_mem hq_M, rfl⟩
    have hvN := mem_rtNodes_of_mem_rtLevel (by omega) hv_lvl
    have hbq := (take_getElem_bwtMatrix_eq_iff hvN hq_M).mp
      (by rw [length_of_mem_rtLevel (by omega) hv_lvl])
    apply Bool.eq_iff_iff.mpr
    rw [hfinal.2 v hv_lvl q.1 hbq.1 hbq.2, altTunnelDOut_eq_true_iff, not_iff_not]
    let x₀ := ((bwtMatrix S)[q.1]'hq_M).take k
    have hx0_eq : rtParent v = x₀ := by
      have hlen_r : ((bwtMatrix S)[q.1]'hq_M).length = S.length :=
        length_of_mem_bwtMatrix (List.getElem_mem hq_M)
      exact rtParent_take_succ (by omega)
    have hx0_lvl : x₀ ∈ rtLevel S k := hx0_eq ▸ rtParent_mem_rtLevel (by omega) hv_lvl
    have hx0N := mem_rtNodes_of_mem_rtLevel hkn hx0_lvl
    have hbx0 := (take_getElem_bwtMatrix_eq_iff hx0N hq_M).mp
      (by rw [length_of_mem_rtLevel hkn hx0_lvl])
    have hv_eq_x0 : (deBruijnGraph S k).IsFusibleEdge (rtParent v) (v.drop 1) →
        rtLb S v = rtLb S x₀ ∧ rtRb S v = rtRb S x₀ := by
      intro hfus
      have hv_len : v.length = k + 1 := length_of_mem_rtLevel (by omega) hv_lvl
      have hy_lvl := (fusibleEdge_bwt_props hS hk1 hkn hfus).2.1
      cases hv_c : v with
      | nil => simp [hv_c] at hv_len
      | cons c y =>
        have hns := ((lem_key hS hk1 hklt (by simpa [hv_c] using hy_lvl) c).mpr
          (by simpa [hv_c] using hfus)).2
        have hint := (not_rtHasSiblings_iff_interval_eq (by omega) (hv_c ▸ hv_lvl)).mp hns
        rw [hv_c] at hx0_eq
        rwa [hx0_eq] at hint
    constructor
    · rintro ⟨hfus, hgt⟩
      have hint := hv_eq_x0 hfus
      obtain ⟨path, hpath, idx, hidx, hpx, _⟩ :=
        exists_mem_maximalFusiblePaths_of_isFusibleEdge hS hk1 hkn hcard hfus
      rw [hx0_eq] at hpx
      have hfp := ((isEndpointMaximalFusiblePath_iff S k path).mp
        ((mem_maximalFusiblePaths_iff hS hk1 hkn).mp hpath)).1
      let pi := pathToPrefixInterval S path
      let m := path.length - 1 - (idx + 1)
      have hm1_idx : path.length - 1 - (m + 1) = idx := by omega
      have hq_col : q ∈ prefixIntervalCol S hS pi (m + 1) :=
        (prefixIntervalCol_pathToPrefixInterval hS hk1 hkn hfp (by omega) q).mpr
          (by simpa [hm1_idx, hpx] using hbx0)
      obtain ⟨y₀, hy0l, hy0r, hy0_eq⟩ := mem_prefixIntervalCol_iff.mp hq_col
      have hpi := ((isSelfDisjointPrefixInterval_iff S hS pi).mp (hthm.1 path hpath).2.1).1
      have hpi' := (isPrefixInterval_iff S hS pi).mp hpi
      have hcont0 := lfIter_prefixInterval_contiguous hpi (m := m + 1)
        (by simp [pi, pathToPrefixInterval_eq]; omega) (t := y₀.1 - pi.lb) (by omega)
      have hy0_mk : (⟨pi.lb + (y₀.1 - pi.lb), by omega⟩ : Fin S.length) = y₀ := by
        apply Fin.ext; simp only; omega
      have hlb_eq := hcol_lb_eq hpath (by omega : m + 1 < path.length)
      simp only [hm1_idx, hpx] at hlb_eq
      rw [hy0_mk, hy0_eq, hlb_eq] at hcont0
      refine ⟨pi, (maximalFusiblePrefixIntervals_eq S k).symm ▸ Finset.mem_image_of_mem _ hpath,
        y₀, m, by omega, hy0r, by simp [pi, pathToPrefixInterval_eq]; omega, hy0_eq⟩
    · rintro ⟨pi, hpi_m, y₀, m, hy0l, hy0r, hm_lt, rfl⟩
      rw [maximalFusiblePrefixIntervals_eq] at hpi_m
      obtain ⟨path, hpath, rfl⟩ := Finset.mem_image.mp hpi_m
      have hfp := ((isEndpointMaximalFusiblePath_iff S k path).mp
        ((mem_maximalFusiblePaths_iff hS hk1 hkn).mp hpath)).1
      have hfp' := (isFusiblePath_iff S k path).mp hfp
      have hm_w : m < path.length - 1 := by simpa [pathToPrefixInterval_eq] using hm_lt
      have hcol := (prefixIntervalCol_pathToPrefixInterval hS hk1 hkn hfp (by omega)
        (lfIter S hS ((m + 1 : ℕ) : ℤ) y₀)).mp
        (mem_prefixIntervalCol_iff.mpr ⟨y₀, by omega, hy0r, rfl⟩)
      have hx_lvl : path[path.length - 1 - (m + 1)]'(by omega) ∈ rtLevel S k :=
        mem_rtLevel_of_mem_isFusiblePath hS hkn hfp (List.getElem_mem _)
      have hx_eq : path[path.length - 1 - (m + 1)]'(by omega) = x₀ := by
        have ht :=
          (take_getElem_bwtMatrix_eq_iff (mem_rtNodes_of_mem_rtLevel hkn hx_lvl) hq_M).mpr hcol
        rw [length_of_mem_rtLevel hkn hx_lvl] at ht; exact ht.symm
      have hfus_e := hfp'.2.2 (path.length - 1 - (m + 1)) (by omega)
      rw [hx_eq, ← hx0_eq] at hfus_e
      have hv_ch : v ∈ rtChildren S (rtParent v) := mem_rtChildren_rtParent (by omega) hv_lvl
      have hv_succ : v.drop 1 ∈ (deBruijnGraph S k).successors (rtParent v) := by
        rw [successors_eq_image_rtChildren hS hklt (hx0_eq.symm ▸ hx0_lvl)]
        exact Finset.mem_image_of_mem _ hv_ch
      have hsucc_eq :=
        ((DirectedMultigraph.isFusibleEdge_iff_eq (G := deBruijnGraph S k)).mp hfus_e).2.1
      rw [hsucc_eq, Finset.mem_singleton] at hv_succ
      have hfus_v : (deBruijnGraph S k).IsFusibleEdge (rtParent v) (v.drop 1) := by rwa [hv_succ]
      have hint := hv_eq_x0 hfus_v
      have hpi := ((isSelfDisjointPrefixInterval_iff S hS _).mp (hthm.1 path hpath).2.1).1
      have hpi' := (isPrefixInterval_iff S hS _).mp hpi
      have hcont0 := lfIter_prefixInterval_contiguous hpi (m := m + 1)
        (by simp [pathToPrefixInterval_eq]; omega) (t := y₀.1 - (pathToPrefixInterval S path).lb)
        (by omega)
      have hy0_mk : (⟨(pathToPrefixInterval S path).lb +
          (y₀.1 - (pathToPrefixInterval S path).lb), by omega⟩ : Fin S.length) = y₀ := by
        apply Fin.ext; simp only; omega
      have hlb_eq := hcol_lb_eq hpath (by omega : m + 1 < path.length)
      rw [hx_eq] at hlb_eq
      rw [hy0_mk, hlb_eq] at hcont0
      exact ⟨hfus_v, by omega⟩

/-- Phase 1 specification in the full-rotation case `k = |S|`. -/
private theorem alg3Phase1_case_length {S : List α} (hS : IsNullTerminated S)
    (hk1 : 1 ≤ S.length) :
    let st := alg3Phase1 S (levelBoundBitvec S S.length)
    (∀ p : Fin S.length,
      st.dIn p.1 = altTunnelDIn S hS (maximalFusiblePrefixIntervals S S.length) p) ∧
    (∀ p : Fin S.length,
      st.dOut p.1 = altTunnelDOut S hS (maximalFusiblePrefixIntervals S S.length) p) := by
  dsimp only
  let B := levelBoundBitvec S S.length
  have hcard_eq : (rtLevel S S.length).card = S.length := by
    have h1 := sum_rtSize_rtLevel hS le_rfl
    have h2 : ∑ u ∈ rtLevel S S.length, rtSize S u = (rtLevel S S.length).card := by
      calc ∑ u ∈ rtLevel S S.length, rtSize S u = ∑ _u ∈ rtLevel S S.length, 1 :=
            Finset.sum_congr rfl fun u hu => rtSize_eq_one_of_mem_rtLevel_length hS hu
        _ = (rtLevel S S.length).card := by simp
    omega
  have hempty_p : maximalFusiblePaths S S.length = ∅ := by
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    have hmax := (isEndpointMaximalFusiblePath_iff S S.length p).mp
      ((mem_maximalFusiblePaths_iff hS hk1 le_rfl).mp hp)
    have hfp' := (isFusiblePath_iff S S.length p).mp hmax.1
    have hne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hh_lvl := mem_rtLevel_of_mem_isFusiblePath hS le_rfl hmax.1 (List.head_mem hne)
    obtain ⟨⟨z, hz⟩, _⟩ := exists_fusible_of_card_eq hS le_rfl hcard_eq hh_lvl
    exact hmax.2.1 hne z hz
  have hempty : maximalFusiblePrefixIntervals S S.length = ∅ := by
    rw [maximalFusiblePrefixIntervals_eq, hempty_p, Finset.image_empty]
  have hB_all : ∀ p ≤ S.length, B p = true := by
    intro p hp
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · exact (levelBoundBitvec_eq_true_iff S S.length 0).mpr (Or.inl rfl)
    · have hp1_M : p - 1 < (bwtMatrix S).length := by rw [length_bwtMatrix hS.ne_nil]; omega
      let z := ((bwtMatrix S)[p - 1]'hp1_M).take S.length
      have hz_lvl : z ∈ rtLevel S S.length := mem_rtLevel_iff.mpr ⟨_, List.getElem_mem hp1_M, rfl⟩
      have hzN := mem_rtNodes_of_mem_rtLevel le_rfl hz_lvl
      have hin := (take_getElem_bwtMatrix_eq_iff hzN hp1_M).mp
        (by rw [length_of_mem_rtLevel le_rfl hz_lvl])
      have hsz1 := rtSize_eq_one_of_mem_rtLevel_length hS hz_lvl
      have hsz_eq := rtSize_eq_rtRb_sub_rtLb_add_one hzN
      have hlb_le := rtLb_le_rtRb hzN
      exact (levelBoundBitvec_eq_true_iff S S.length p).mpr (Or.inr (Or.inr ⟨z, hz_lvl, by omega⟩))
  have hfold_n : ∀ m ≤ S.length,
      let st := (List.range m).foldl (alg3Phase1Step S) { i := 0, dOut := B, dIn := B }
      st.i = m ∧ (∀ p ≤ S.length, st.dIn p = true) ∧ (∀ p ≤ S.length, st.dOut p = true) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨rfl, hB_all, hB_all⟩
    | succ m ih =>
      intro hm
      obtain ⟨hi, hIn, hOut⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let st0 := (List.range m).foldl (alg3Phase1Step S) { i := 0, dOut := B, dIn := B }
      have hi0 : st0.i = m := hi
      have hIn0 : ∀ p ≤ S.length, st0.dIn p = true := hIn
      have hOut0 : ∀ p ≤ S.length, st0.dOut p = true := hOut
      have hM1 : getIntervals S st0.i m =
          [((bwtLast S)[m]'(by rw [length_bwtLast]; omega),
            (lfPerm S hS ⟨m, by omega⟩).1, (lfPerm S hS ⟨m, by omega⟩).1)] := by
        rw [hi0]; exact getIntervals_singleton hS ⟨m, by omega⟩
      have hlf_lt : (lfPerm S hS ⟨m, by omega⟩).1 < S.length := (lfPerm S hS ⟨m, by omega⟩).2
      have hstep := alg3Phase1Step_of_fusible S st0 m (hIn0 (m + 1) hm) hM1
        ⟨hOut0 _ (by omega), hOut0 _ (by omega)⟩
      rw [hstep]
      refine ⟨rfl, fun p hp => ?_, fun p hp => ?_⟩
      · dsimp only
        rw [setRange_apply, hi0]
        by_cases hpm : p = m
        · rw [hpm]; simp
        · simp only [show ¬ (m ≤ p ∧ p ≤ m) by omega, ↓reduceIte, hIn0 p hp]
      · dsimp only
        rw [setRange_apply]
        by_cases hpl : p = (lfPerm S hS ⟨m, by omega⟩).1
        · rw [hpl]; simp
        · simp only [show ¬ ((lfPerm S hS ⟨m, by omega⟩).1 ≤ p ∧
            p ≤ (lfPerm S hS ⟨m, by omega⟩).1) by omega, ↓reduceIte, hOut0 p hp]
  obtain ⟨_, hIn, hOut⟩ := hfold_n S.length le_rfl
  rw [alg3Phase1_eq]
  refine ⟨fun p => ?_, fun p => ?_⟩
  · rw [hIn p.1 (by omega), hempty]
    symm; exact (altTunnelDIn_eq_true_iff S hS ∅ p).mpr (by simp)
  · rw [hOut p.1 (by omega), hempty]
    symm; exact (altTunnelDOut_eq_true_iff S hS ∅ p).mpr (by simp)

/-! ## Public Algorithm 3 correctness theorems -/

/-- **Exact Phase 1 specification of Algorithm 3 (`main.tex:1485-1508`)**:
for any `1 ≤ k ≤ |S|`, running `alg3Phase1 S (levelBoundBitvec S k)` produces bitvectors `dIn`
and `dOut` matching `altTunnelDIn` and `altTunnelDOut` of `maximalFusiblePrefixIntervals S k` at
every position `p : Fin S.length`. -/
theorem alg3Phase1_spec {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) :
    let st := alg3Phase1 S (levelBoundBitvec S k)
    (∀ p : Fin S.length,
      st.dIn p.1 = altTunnelDIn S hS (maximalFusiblePrefixIntervals S k) p) ∧
    (∀ p : Fin S.length,
      st.dOut p.1 = altTunnelDOut S hS (maximalFusiblePrefixIntervals S k) p) := by
  rcases lt_or_eq_of_le hkn with hklt | rfl
  · by_cases hcard : (rtLevel S k).card < S.length
    · exact alg3Phase1_match_alt_lt hS hk1 hklt hcard
    · dsimp only
      have hfinal := alg3Phase1_inv_lt hS hk1 hklt
      have hcard_eq : (rtLevel S k).card = S.length := by
        have := card_rtLevel_le_length hS hkn; omega
      have hempty_p : maximalFusiblePaths S k = ∅ := by
        ext p
        simp only [Finset.notMem_empty, iff_false]
        intro hp
        have hmax := (isEndpointMaximalFusiblePath_iff S k p).mp
          ((mem_maximalFusiblePaths_iff hS hk1 hkn).mp hp)
        have hfp' := (isFusiblePath_iff S k p).mp hmax.1
        have hne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hh_lvl := mem_rtLevel_of_mem_isFusiblePath hS hkn hmax.1 (List.head_mem hne)
        obtain ⟨⟨z, hz⟩, _⟩ := exists_fusible_of_card_eq hS hkn hcard_eq hh_lvl
        exact hmax.2.1 hne z hz
      have hempty : maximalFusiblePrefixIntervals S k = ∅ := by
        rw [maximalFusiblePrefixIntervals_eq, hempty_p, Finset.image_empty]
      have hall_one : ∀ u ∈ rtLevel S k, rtSize S u = 1 := by
        intro u hu
        have hpos : ∀ w ∈ rtLevel S k, 1 ≤ rtSize S w := fun w hw =>
          rtSize_pos (mem_rtNodes_of_mem_rtLevel hkn hw)
        have hsum := sum_rtSize_rtLevel hS hkn
        by_contra hne
        have hge2 : 2 ≤ rtSize S u := by have := hpos u hu; omega
        have hsplit := Finset.add_sum_erase (rtLevel S k) (fun w => rtSize S w) hu
        have hrest : ((rtLevel S k).erase u).card ≤ ∑ w ∈ (rtLevel S k).erase u, rtSize S w := by
          calc ((rtLevel S k).erase u).card = ∑ _w ∈ (rtLevel S k).erase u, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun w hw => hpos w (Finset.mem_of_mem_erase hw)
        have herase := Finset.card_erase_add_one hu
        omega
      refine ⟨fun p => ?_, fun q => ?_⟩
      · have hp_M : p.1 < (bwtMatrix S).length := by rw [length_bwtMatrix hS.ne_nil]; exact p.2
        let z := ((bwtMatrix S)[p.1]'hp_M).take k
        have hz_lvl : z ∈ rtLevel S k := mem_rtLevel_iff.mpr ⟨_, List.getElem_mem hp_M, rfl⟩
        have hzN := mem_rtNodes_of_mem_rtLevel hkn hz_lvl
        have hbp := (take_getElem_bwtMatrix_eq_iff hzN hp_M).mp
          (by rw [length_of_mem_rtLevel hkn hz_lvl])
        have hsz1 := hall_one z hz_lvl
        have hsz_eq := rtSize_eq_rtRb_sub_rtLb_add_one hzN
        apply Bool.eq_iff_iff.mpr
        rw [hfinal.1 z hz_lvl p.1 hbp.1 hbp.2, hempty, altTunnelDIn_eq_true_iff]
        simp [show ¬ rtLb S z < p.1 by omega]
      · have hq_M : q.1 < (bwtMatrix S).length := by rw [length_bwtMatrix hS.ne_nil]; exact q.2
        let v := ((bwtMatrix S)[q.1]'hq_M).take (k + 1)
        have hv_lvl : v ∈ rtLevel S (k + 1) := mem_rtLevel_iff.mpr ⟨_, List.getElem_mem hq_M, rfl⟩
        have hvN := mem_rtNodes_of_mem_rtLevel (by omega) hv_lvl
        have hbq := (take_getElem_bwtMatrix_eq_iff hvN hq_M).mp
          (by rw [length_of_mem_rtLevel (by omega) hv_lvl])
        have hpar_lvl := rtParent_mem_rtLevel (by omega) hv_lvl
        have hparN := mem_rtNodes_of_mem_rtLevel hkn hpar_lvl
        have hsub := rtInterval_subset_of_prefix hvN
          (mem_rtChildren_iff.mp (mem_rtChildren_rtParent (by omega) hv_lvl)).2
        have hsz1 := hall_one _ hpar_lvl
        have hsz_eq := rtSize_eq_rtRb_sub_rtLb_add_one hparN
        have hlb_le := rtLb_le_rtRb hparN
        apply Bool.eq_iff_iff.mpr
        rw [hfinal.2 v hv_lvl q.1 hbq.1 hbq.2, hempty, altTunnelDOut_eq_true_iff]
        simp [show ¬ rtLb S v < q.1 by omega]
  · exact alg3Phase1_case_length hS hk1

/-- **Exact correctness of Algorithm 3 (`alg:tbwt_from_nodebounds`, `main.tex:1476-1533`)**:
for every `1 ≤ k ≤ |S|`, `alg3BuildTunneledBWT S (levelBoundBitvec S k)` produces the exact same
tunneled BWT `(L, d_out, d_in)` as tunneling all maximal fusible prefix intervals of `G_k(S)`
via Definition 8 (`tunnelBWT`). -/
theorem alg3BuildTunneledBWT_eq_tunnelBWT {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) :
    alg3BuildTunneledBWT S (levelBoundBitvec S k) =
      tunnelBWT S hS (maximalFusiblePrefixIntervals S k) := by
  have h1 := alg3Phase1_spec hS hk1 hkn
  have hw : ∀ pi ∈ maximalFusiblePrefixIntervals S k, 1 ≤ pi.width := by
    intro pi hpi
    rw [maximalFusiblePrefixIntervals_eq] at hpi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hpi
    exact ((thm_dbg_fps_bwt_pis hS hk1 hkn).1 p hp).1
  rw [← altTunnelBWT_eq_tunnelBWT S hS hw, alg3BuildTunneledBWT_eq, alg3Compact_eq_filter_map]
  ext1
  · dsimp only
    rw [altTunnelBWT_bwtL]
    congr 1; exact List.filter_congr fun p _ => h1.1 p
  · dsimp only
    rw [altTunnelBWT_dOut, List.filter_congr fun p _ => h1.1 p]
    exact List.map_congr_left fun p _ => h1.2 p
  · dsimp only
    rw [altTunnelBWT_dIn, List.filter_congr fun p _ => h1.2 p]
    exact List.map_congr_left fun p _ => h1.1 p

/-- **Exact size of Algorithm 3's tunneled BWT**: for every `1 ≤ k ≤ |S|`, all three components of
`alg3BuildTunneledBWT S (levelBoundBitvec S k)` have length `reducedEdgeCount S k`. -/
theorem alg3BuildTunneledBWT_length {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) :
    let tbwt := alg3BuildTunneledBWT S (levelBoundBitvec S k)
    tbwt.bwtL.length = reducedEdgeCount S k ∧
    tbwt.dOut.length = reducedEdgeCount S k ∧
    tbwt.dIn.length = reducedEdgeCount S k := by
  dsimp only
  rw [alg3BuildTunneledBWT_eq_tunnelBWT hS hk1 hkn]
  exact cor_erdbgedgecnttbwtlength hS hk1 hkn

/-- **Exact size of Algorithm 3 with termination bits (`main.tex:1525-1526`, repaired 0-based
trim)**: `bwtL.length = reducedEdgeCount S k`, `dOut.length = reducedEdgeCount S k + 1`, and
`dIn.length = reducedEdgeCount S k + 1`. -/
theorem alg3BuildTunneledBWTWithTerm_length {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) :
    let tbwt := alg3BuildTunneledBWTWithTerm S (levelBoundBitvec S k)
    tbwt.bwtL.length = reducedEdgeCount S k ∧
    tbwt.dOut.length = reducedEdgeCount S k + 1 ∧
    tbwt.dIn.length = reducedEdgeCount S k + 1 := by
  have h := alg3BuildTunneledBWT_length hS hk1 hkn
  simp only [alg3BuildTunneledBWTWithTerm_eq, List.length_append, List.length_singleton]
  exact ⟨h.1, by omega, by omega⟩

/-- **End-to-end Algorithm 2 + Algorithm 3 pipeline theorem**:
for any null-terminated string `S` with `2 ≤ |S|`, running Algorithm 2 (with repaired boundary
initialization `m* ← |S| + 1`) to obtain the retained optimal-order node boundary bitvector `B` and
feeding `B` into Algorithm 3 produces the exact optimal-order tunneled BWT whose length equals the
global minimum `reducedEdgeCount S k*` over all orders `1 ≤ k ≤ |S|`. -/
theorem alg2_alg3_end_to_end {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length) :
    let st := alg2RunFrom S (S.length + 1)
    let kStar := st.kStar
    let tbwt := alg3BuildTunneledBWT S (alg2RetainBounds st)
    IsOptimalOrder S kStar ∧
    tbwt = tunnelBWT S hS (maximalFusiblePrefixIntervals S kStar) ∧
    tbwt.bwtL.length = reducedEdgeCount S kStar ∧
    tbwt.dOut.length = reducedEdgeCount S kStar ∧
    tbwt.dIn.length = reducedEdgeCount S kStar := by
  dsimp only
  have hrep := alg2RetainBounds_repaired_eq hS h2
  have hopt := isOptimalOrder_iff.mp hrep.1
  have hret : alg2RetainBounds (alg2RunFrom S (S.length + 1)) =
      levelBoundBitvec S (alg2RunFrom S (S.length + 1)).kStar :=
    funext hrep.2.2.1
  rw [hret]
  have hlen := alg3BuildTunneledBWT_length hS hopt.1 hopt.2.1
  exact ⟨hrep.1, alg3BuildTunneledBWT_eq_tunnelBWT hS hopt.1 hopt.2.1, hlen.1, hlen.2.1, hlen.2.2⟩

end Papers.arxiv_1911_00044
