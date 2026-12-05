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

public import Papers.arxiv_1911_00044.TunnelingDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Fusible Edges, Acyclicity, and Maximal Fusible Paths (`arXiv:1911.00044`, Section 5)

This module proves the structural graph-theoretic and BWT properties of fusible edges and
maximal fusible paths in `G_k(S)` needed for Theorem 3, Corollary 1, and Algorithm 3 of
Baier, Büchler, Ohlebusch, and Weber, *Edge minimization in de Bruijn graphs* (`arXiv:1911.00044`):

## Main definitions

* `IsFusiblePath`: a simple directed path `(x_1, …, x_w)` (`w ≥ 2`) along fusible edges in `G_k(S)`.
* `IsEndpointMaximalFusiblePath`: a simple fusible path whose first vertex has no incoming fusible
  edge and whose last vertex has no outgoing fusible edge.
* `IsInclusionMaximalFusiblePath`: a simple fusible path that cannot be extended at either end.
* `maximalFusiblePaths`, `pathToPrefixInterval`, `maximalFusiblePrefixIntervals`: canonical finite
  sets of endpoint-maximal fusible paths and their corresponding prefix intervals.

## Main results

* `fusibleEdge_bwt_props`: every fusible edge `(x, y)` in `G_k(S)` (`1 ≤ k ≤ |S|`) satisfies
  `rtSize S x = rtSize S y = count (x, y)`, constant `bwtLast S` on `[rtLb S y, rtRb S y]`, and
  bijective `lfPerm` image onto `[rtLb S x, rtRb S x]`.
* `not_exists_fusibleCycle_of_card_lt` & `endpointMaximal_iff_inclusionMaximal`: whenever
  `|RT_k(S)| < |S|`, the fusible subgraph is acyclic and endpoint-maximal paths coincide with
  inclusion-maximal (longest) simple fusible paths.
* `mem_maximalFusiblePaths_iff`, `disjoint_of_mem_maximalFusiblePaths`,
  `exists_mem_maximalFusiblePaths_of_isFusibleEdge`: exact membership, pairwise vertex
  disjointness, and edge-partition properties of `maximalFusiblePaths S k`.

## References

* Uwe Baier, Thomas Büchler, Enno Ohlebusch, and Pascal Weber, *Edge minimization in de Bruijn
  graphs*, `arXiv:1911.00044` (2019), Section 5.
-/

public section

namespace Papers.arxiv_1911_00044

open Cslib.Algorithms.Lean.BurrowsWheeler List

variable {α : Type*} [LinearOrder α]

/-! ## Interval-cardinality helper -/

/-- Cardinality of a closed interval `[lb, rb]` inside `Fin n`. -/
private theorem card_fin_Icc {n lb rb : ℕ} (hlb : lb ≤ rb) (hrb : rb < n) :
    (Finset.univ.filter fun r : Fin n => lb ≤ r.1 ∧ r.1 ≤ rb).card = rb - lb + 1 := by
  let g : ℕ → Fin n := fun t => ⟨min (lb + t) (n - 1), by omega⟩
  have hset : (Finset.univ.filter fun r : Fin n => lb ≤ r.1 ∧ r.1 ≤ rb) =
      (Finset.range (rb - lb + 1)).image g := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨r.1 - lb, by omega, by apply Fin.ext; dsimp only [g]; omega⟩
    · rintro ⟨t, ht, rfl⟩
      dsimp only [g]; omega
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  have hv := congrArg Fin.val hab
  dsimp only [g] at hv; omega

/-! ## Single fusible edges in BWT coordinates -/

/-- Any edge `(x, y)` of `G_k(S)` (`k ≤ |S|`) connects vertices `x, y ∈ RT_k(S)`. -/
theorem mem_rtLevel_of_mem_dbgEdges {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k ≤ S.length) {x y : List α} (hmem : (x, y) ∈ dbgEdges S k) :
    x ∈ rtLevel S k ∧ y ∈ rtLevel S k := by
  obtain ⟨i, hi, heq⟩ := mem_dbgEdges_iff.mp hmem
  have hx : x = (S.rotate i).take k := by
    rw [← (Prod.mk.inj heq).1, cyclicSlice_take_k hi hkn]
  have hy : y = (S.rotate ((i + 1) % S.length)).take k := by
    rw [← (Prod.mk.inj heq).2, cyclicSlice_drop_one hi hkn]
  exact ⟨mem_rtLevel_iff.mpr ⟨S.rotate i, rotate_mem_bwtMatrix hS i, hx.symm⟩,
    mem_rtLevel_iff.mpr ⟨S.rotate ((i + 1) % S.length),
      rotate_mem_bwtMatrix hS ((i + 1) % S.length), hy.symm⟩⟩

/-- Every level-`|S|` node in `RT(S)` has `rtSize S u = 1`. -/
theorem rtSize_eq_one_of_mem_rtLevel_length {S : List α} (hS : IsNullTerminated S)
    {u : List α} (hu : u ∈ rtLevel S S.length) :
    rtSize S u = 1 := by
  have huN := mem_rtNodes_of_mem_rtLevel le_rfl hu
  have hlen : u.length = S.length := length_of_mem_rtLevel le_rfl hu
  have hrb_lt : rtRb S u < (bwtMatrix S).length := rtRb_lt_length_bwtMatrix huN
  have hlb_le : rtLb S u ≤ rtRb S u := rtLb_le_rtRb huN
  have hlb_lt : rtLb S u < (bwtMatrix S).length := by omega
  have h1 := (take_getElem_bwtMatrix_eq_iff huN hlb_lt).mpr ⟨le_rfl, hlb_le⟩
  have h2 := (take_getElem_bwtMatrix_eq_iff huN hrb_lt).mpr ⟨hlb_le, le_rfl⟩
  have hr1 : ((bwtMatrix S)[rtLb S u]'hlb_lt).length = S.length :=
    length_of_mem_bwtMatrix (List.getElem_mem hlb_lt)
  have hr2 : ((bwtMatrix S)[rtRb S u]'hrb_lt).length = S.length :=
    length_of_mem_bwtMatrix (List.getElem_mem hrb_lt)
  rw [hlen, ← hr1, List.take_length] at h1
  rw [hlen, ← hr2, List.take_length] at h2
  have hidx := (List.Nodup.getElem_inj_iff (bwtMatrix_nodup hS)).mp (h1.trans h2.symm)
  rw [rtSize_eq_rtRb_sub_rtLb_add_one huN]; omega

/-- **Fundamental BWT characterization of a single fusible edge (`main.tex:1256-1262`)**:
for any `1 ≤ k ≤ |S|` and fusible edge `(x, y)` in `G_k(S)`:
1. `x, y ∈ RT_k(S)`;
2. `rtSize S x = rtSize S y` and `(dbgEdges S k).count (x, y) = rtSize S y`;
3. all BWT entries in `[rtLb S y, rtRb S y]` are equal;
4. `lfPerm S hS` maps `[rtLb S y, rtRb S y]` bijectively onto `[rtLb S x, rtRb S x]`. -/
theorem fusibleEdge_bwt_props {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) {x y : List α}
    (hfus : (deBruijnGraph S k).IsFusibleEdge x y) :
    x ∈ rtLevel S k ∧ y ∈ rtLevel S k ∧
    rtSize S x = rtSize S y ∧
    (dbgEdges S k).count (x, y) = rtSize S y ∧
    (∀ (r₁ r₂ : Fin S.length), rtLb S y ≤ r₁.1 → r₁.1 ≤ rtRb S y →
      rtLb S y ≤ r₂.1 → r₂.1 ≤ rtRb S y →
      (bwtLast S)[r₁.1]'(by rw [length_bwtLast]; exact r₁.2) =
      (bwtLast S)[r₂.1]'(by rw [length_bwtLast]; exact r₂.2)) ∧
    (∀ r : Fin S.length,
      (rtLb S y ≤ r.1 ∧ r.1 ≤ rtRb S y) ↔
      (rtLb S x ≤ (lfPerm S hS r).1 ∧ (lfPerm S hS r).1 ≤ rtRb S x)) := by
  have hmem_e : (x, y) ∈ (deBruijnGraph S k).edges :=
    ((DirectedMultigraph.isFusibleEdge_iff_eq (G := deBruijnGraph S k)).mp hfus).1
  have hmem : (x, y) ∈ dbgEdges S k := by simpa [deBruijnGraph_edges] using hmem_e
  obtain ⟨hx_lvl, hy_lvl⟩ := mem_rtLevel_of_mem_dbgEdges hS hkn hmem
  have hxN := mem_rtNodes_of_mem_rtLevel hkn hx_lvl
  have hyN := mem_rtNodes_of_mem_rtLevel hkn hy_lvl
  have hx_len : x.length = k := length_of_mem_rtLevel hkn hx_lvl
  have hy_len : y.length = k := length_of_mem_rtLevel hkn hy_lvl
  rcases lt_or_eq_of_le hkn with hklt | rfl
  · -- Case `k < S.length`: apply `lem_key`.
    have hpred := predecessors_eq_image_weinerChars hS hk1 hklt hy_lvl
    have hx_pred : x ∈ (deBruijnGraph S k).predecessors y :=
      DirectedMultigraph.mem_predecessors.mpr hmem_e
    rw [hpred, Finset.mem_image] at hx_pred
    obtain ⟨c, hc, rfl⟩ := hx_pred
    obtain ⟨hwl, hnosib⟩ := (lem_key hS hk1 hklt hy_lvl c).mpr hfus
    have hcy_lvl : c :: y ∈ rtLevel S (k + 1) := by
      have hm := (mem_weinerChars_iff.mp hc).2
      rw [weinerTarget_of_lt (by omega)] at hm
      simpa [hy_len] using mem_rtLevel_of_mem_rtNodes hm
    have hcyN := mem_rtNodes_of_mem_rtLevel (by omega) hcy_lvl
    have hint_eq := (not_rtHasSiblings_iff_interval_eq (by omega) hcy_lvl).mp hnosib
    have hL_const : ∀ r : Fin S.length, rtLb S y ≤ r.1 → r.1 ≤ rtRb S y →
        (bwtLast S)[r.1]'(by rw [length_bwtLast]; exact r.2) = c := by
      intro r hlb hrb
      have hmem_wl : (bwtLast S)[r.1]'(by rw [length_bwtLast]; exact r.2) ∈ weinerChars S y :=
        (mem_weinerChars_iff_exists_bwtLast hS hyN _).mpr
          ⟨r.1, hlb, hrb, List.getElem?_eq_getElem (by rw [length_bwtLast]; exact r.2)⟩
      rw [hwl, Finset.mem_singleton] at hmem_wl
      exact hmem_wl
    have hlf_iff : ∀ r : Fin S.length,
        (rtLb S y ≤ r.1 ∧ r.1 ≤ rtRb S y) ↔
        (rtLb S (rtParent (c :: y)) ≤ (lfPerm S hS r).1 ∧
          (lfPerm S hS r).1 ≤ rtRb S (rtParent (c :: y))) := by
      intro r
      rw [← hint_eq.1, ← hint_eq.2]
      have hq_len_M : (lfPerm S hS r).1 < (bwtMatrix S).length := by
        rw [length_bwtMatrix hS.ne_nil]; exact (lfPerm S hS r).2
      have hr_len_M : r.1 < (bwtMatrix S).length := by
        rw [length_bwtMatrix hS.ne_nil]; exact r.2
      rw [← take_getElem_bwtMatrix_eq_iff hcyN hq_len_M, List.length_cons]
      have hrow_len : ((bwtMatrix S)[(lfPerm S hS r).1]'hq_len_M).length = S.length :=
        length_of_mem_bwtMatrix (List.getElem_mem hq_len_M)
      have htr := take_rotate_one_cons
        (r := (bwtMatrix S)[(lfPerm S hS r).1]'hq_len_M) (u := y) (c := c) (by omega)
      rw [rotate_one_bwtMatrix_lfPerm S hS r, take_getElem_bwtMatrix_eq_iff hyN hr_len_M] at htr
      have hlast_r : ((bwtMatrix S)[r.1]'hr_len_M).getLast? =
          some ((bwtLast S)[r.1]'(by rw [length_bwtLast]; exact r.2)) := by
        have h := getElem?_bwtLast S r.1
        rw [List.getElem?_eq_getElem (by rw [length_bwtLast]; exact r.2),
          List.getElem?_eq_getElem hr_len_M, Option.bind_some] at h
        exact h.symm
      rw [htr, hlast_r, Option.some.injEq]
      exact ⟨fun h => ⟨h, hL_const r h.1 h.2⟩, fun h => h.1⟩
    have hsz_x_eq_cy : rtSize S (rtParent (c :: y)) = rtSize S (c :: y) := by
      rw [rtSize_eq_rtRb_sub_rtLb_add_one hxN, rtSize_eq_rtRb_sub_rtLb_add_one hcyN,
        hint_eq.1, hint_eq.2]
    have hsz_cy_eq_y : rtSize S (c :: y) = rtSize S y := by
      have hy_rb : rtRb S y < S.length := by
        rw [← length_bwtMatrix hS.ne_nil]; exact rtRb_lt_length_bwtMatrix hyN
      have hcy_rb : rtRb S (c :: y) < S.length := by
        rw [← length_bwtMatrix hS.ne_nil]; exact rtRb_lt_length_bwtMatrix hcyN
      have h1 := card_fin_Icc (rtLb_le_rtRb hyN) hy_rb
      have h2 := card_fin_Icc (rtLb_le_rtRb hcyN) hcy_rb
      rw [rtSize_eq_rtRb_sub_rtLb_add_one hcyN, rtSize_eq_rtRb_sub_rtLb_add_one hyN, ← h1, ← h2]
      have himg : (Finset.univ.filter fun r : Fin S.length =>
          rtLb S (c :: y) ≤ r.1 ∧ r.1 ≤ rtRb S (c :: y)) =
          (Finset.univ.filter fun r : Fin S.length =>
            rtLb S y ≤ r.1 ∧ r.1 ≤ rtRb S y).image (lfPerm S hS) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hq
          refine ⟨(lfPerm S hS).symm q, ?_, (lfPerm S hS).apply_symm_apply q⟩
          have h := (hlf_iff ((lfPerm S hS).symm q)).mpr
          rw [Equiv.apply_symm_apply, ← hint_eq.1, ← hint_eq.2] at h
          exact h hq
        · rintro ⟨r, hr, rfl⟩
          have h := (hlf_iff r).mp hr
          rwa [← hint_eq.1, ← hint_eq.2] at h
      rw [himg, Finset.card_image_of_injective _ (lfPerm S hS).injective]
    have hcnt : (dbgEdges S k).count (rtParent (c :: y), y) = rtSize S y := by
      have hy_ne : y ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hhead : (rtParent (c :: y)).head? = some c := head?_rtParent_cons c hy_ne
      have hpos : 0 < leafCountWithLastChar S y c := by
        rw [leafCountWithLastChar_eq_rtSize_cons (by omega) c]; exact rtSize_pos hcyN
      have h1 := (lem_edgeWL hS hk1 hklt hx_len hy_len hhead hpos).mpr
        ⟨c :: y, isWeinerLink_iff.mpr ⟨hyN, hcyN, (weinerTarget_of_lt (by omega) c).symm⟩,
          rfl, rfl, rfl⟩
      rwa [leafCountWithLastChar_eq_rtSize_cons (by omega) c, hsz_cy_eq_y] at h1
    refine ⟨hx_lvl, hy_lvl, hsz_x_eq_cy.trans hsz_cy_eq_y, hcnt, ?_, hlf_iff⟩
    intro r₁ r₂ h1l h1r h2l h2r
    rw [hL_const r₁ h1l h1r, hL_const r₂ h2l h2r]
  · -- Case `k = S.length`: every node has `rtSize = 1` and `x.rotate 1 = y`.
    have hsz_x : rtSize S x = 1 := rtSize_eq_one_of_mem_rtLevel_length hS hx_lvl
    have hsz_y : rtSize S y = 1 := rtSize_eq_one_of_mem_rtLevel_length hS hy_lvl
    have hx_eq_b : rtLb S x = rtRb S x := by
      have := rtSize_eq_rtRb_sub_rtLb_add_one hxN
      have := rtLb_le_rtRb hxN; omega
    have hy_eq_b : rtLb S y = rtRb S y := by
      have := rtSize_eq_rtRb_sub_rtLb_add_one hyN
      have := rtLb_le_rtRb hyN; omega
    have hx_lt_M : rtLb S x < (bwtMatrix S).length := by
      have := rtLb_le_rtRb hxN; have := rtRb_lt_length_bwtMatrix hxN; omega
    have hy_lt_M : rtLb S y < (bwtMatrix S).length := by
      have := rtLb_le_rtRb hyN; have := rtRb_lt_length_bwtMatrix hyN; omega
    have hx_lt_S : rtLb S x < S.length := by rwa [length_bwtMatrix hS.ne_nil] at hx_lt_M
    have hy_lt_S : rtLb S y < S.length := by rwa [length_bwtMatrix hS.ne_nil] at hy_lt_M
    have hrow_x : (bwtMatrix S)[rtLb S x]'hx_lt_M = x := by
      have h := (take_getElem_bwtMatrix_eq_iff hxN hx_lt_M).mpr ⟨le_rfl, rtLb_le_rtRb hxN⟩
      have hl : ((bwtMatrix S)[rtLb S x]'hx_lt_M).length = S.length :=
        length_of_mem_bwtMatrix (List.getElem_mem hx_lt_M)
      rwa [hx_len, ← hl, List.take_length] at h
    have hrow_y : (bwtMatrix S)[rtLb S y]'hy_lt_M = y := by
      have h := (take_getElem_bwtMatrix_eq_iff hyN hy_lt_M).mpr ⟨le_rfl, rtLb_le_rtRb hyN⟩
      have hl : ((bwtMatrix S)[rtLb S y]'hy_lt_M).length = S.length :=
        length_of_mem_bwtMatrix (List.getElem_mem hy_lt_M)
      rwa [hy_len, ← hl, List.take_length] at h
    have hrot_xy : x.rotate 1 = y := by
      obtain ⟨i, hi, heq⟩ := mem_dbgEdges_iff.mp hmem
      have hxi : x = S.rotate i := by
        have h1 : x = (S.rotate i).take S.length := by
          rw [← (Prod.mk.inj heq).1, cyclicSlice_take_k hi le_rfl]
        have hl : (S.rotate i).length = S.length := List.length_rotate S i
        rwa [← hl, List.take_length] at h1
      have hyi : y = S.rotate ((i + 1) % S.length) := by
        have h1 : y = (S.rotate ((i + 1) % S.length)).take S.length := by
          rw [← (Prod.mk.inj heq).2, cyclicSlice_drop_one hi le_rfl]
        exact h1.trans (by simp [List.length_rotate])
      rw [hxi, hyi, List.rotate_rotate, List.rotate_mod]
    have hcnt : (dbgEdges S S.length).count (x, y) = 1 := by
      have hpos : 0 < (dbgEdges S S.length).count (x, y) := Multiset.count_pos.mpr hmem
      let z := x ++ [x[0]'(by omega)]
      have hz_len : z.length = S.length + 1 := by simp [z, hx_len]
      have htake : z.take S.length = x := by simp [z, List.take_left' hx_len]
      have hdrop : z.drop 1 = y := by
        rw [← hrot_xy]
        cases hx_c : x with
        | nil => simp [hx_c] at hx_len; have := hS.length_pos; omega
        | cons a t => simp [z, hx_c, List.rotate_cons_succ]
      have h1 := count_dbgEdges_eq_count_kPlusOneMers (S := S) hk1 le_rfl z hz_len
      rw [htake, hdrop] at h1
      have hle : (dbgEdges S S.length).count (x, y) ≤ 1 := by
        rw [h1]
        have hcntP : (cyclicKPlusOneMers S S.length).count z =
            ((List.range S.length).filter fun i =>
              decide (cyclicSlice S S.length i (S.length + 1) = z)).length := by
          rw [cyclicKPlusOneMers_eq, List.count_eq_countP, List.countP_map,
            List.countP_eq_length_filter]
          congr 1; exact List.filter_congr fun i _ => Bool.eq_iff_iff.mpr (by simp)
        rw [hcntP]
        by_contra hgt
        push Not at hgt
        cases hfilt : (List.range S.length).filter (fun i =>
            decide (cyclicSlice S S.length i (S.length + 1) = z)) with
        | nil => simp [hfilt] at hgt
        | cons i₁ rest =>
          cases rest with
          | nil => simp [hfilt] at hgt
          | cons i₂ rest' =>
            have hnd : (i₁ :: i₂ :: rest').Nodup :=
              hfilt ▸ (List.nodup_range (n := S.length)).filter _
            have hne : i₁ ≠ i₂ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
            have hi1_mem : i₁ ∈ (List.range S.length).filter _ := hfilt ▸ List.mem_cons_self
            have hi2_mem : i₂ ∈ (List.range S.length).filter _ :=
              hfilt ▸ List.mem_cons_of_mem i₁ List.mem_cons_self
            rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi1_mem hi2_mem
            have hrot1 : S.rotate i₁ = x := by
              have h := congrArg (·.take S.length) hi1_mem.2
              rw [htake, cyclicSlice_take_k hi1_mem.1 le_rfl] at h
              have hl : (S.rotate i₁).length = S.length := List.length_rotate S i₁
              rwa [← hl, List.take_length] at h
            have hrot2 : S.rotate i₂ = x := by
              have h := congrArg (·.take S.length) hi2_mem.2
              rw [htake, cyclicSlice_take_k hi2_mem.1 le_rfl] at h
              have hl : (S.rotate i₂).length = S.length := List.length_rotate S i₂
              rwa [← hl, List.take_length] at h
            exact hne (hS.rotate_injective hi1_mem.1 hi2_mem.1 (hrot1.trans hrot2.symm))
      omega
    let ry : Fin S.length := ⟨rtLb S y, hy_lt_S⟩
    let rx : Fin S.length := ⟨rtLb S x, hx_lt_S⟩
    have hlf_yx : lfPerm S hS ry = rx := by
      let q := lfPerm S hS ry
      have hq_lt_M : q.1 < (bwtMatrix S).length := by rw [length_bwtMatrix hS.ne_nil]; exact q.2
      have hrot1 : ((bwtMatrix S)[q.1]'hq_lt_M).rotate 1 = y := by
        simpa [q, ry, hrow_y] using rotate_one_bwtMatrix_lfPerm S hS ry
      have hrow_eq : (bwtMatrix S)[q.1]'hq_lt_M = (bwtMatrix S)[rtLb S x]'hx_lt_M := by
        rw [hrow_x]
        have hlen1 : ((bwtMatrix S)[q.1]'hq_lt_M).length = S.length :=
          length_of_mem_bwtMatrix (List.getElem_mem hq_lt_M)
        have hback := congrArg (·.rotate (S.length - 1)) (hrot1.trans hrot_xy.symm)
        rw [List.rotate_rotate, List.rotate_rotate,
          show 1 + (S.length - 1) = S.length by omega] at hback
        simpa [hlen1, hx_len] using hback
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff (bwtMatrix_nodup hS)).mp hrow_eq
    refine ⟨hx_lvl, hy_lvl, by rw [hsz_x, hsz_y], by rw [hcnt, hsz_y], ?_, ?_⟩
    · intro r₁ r₂ h1l h1r h2l h2r
      have heq : r₁.1 = r₂.1 := by omega
      simp [heq]
    · intro r
      have h1 : (rtLb S y ≤ r.1 ∧ r.1 ≤ rtRb S y) ↔ r = ry := by
        constructor
        · intro h; apply Fin.ext; simp only [ry]; omega
        · rintro rfl; simp only [ry]; omega
      have h2 : (rtLb S x ≤ (lfPerm S hS r).1 ∧ (lfPerm S hS r).1 ≤ rtRb S x) ↔
          lfPerm S hS r = rx := by
        constructor
        · intro h; apply Fin.ext; simp only [rx]; omega
        · intro h; rw [h]; simp only [rx]; omega
      rw [h1, h2, ← hlf_yx, Equiv.apply_eq_iff_eq]

/-! ## Fusible paths, acyclicity, and endpoint-maximal vs. inclusion-maximal paths -/

/-- A simple directed path `p = [x_1, …, x_w]` (`w ≥ 2`) in `G_k(S)` all of whose consecutive
edges are fusible (`thm:dbg-fps-bwt-pis`, `main.tex:1243-1245`). -/
def IsFusiblePath (S : List α) (k : ℕ) (p : List (List α)) : Prop :=
  2 ≤ p.length ∧ p.Nodup ∧
    ∀ (i : ℕ) (hi : i + 1 < p.length),
      (deBruijnGraph S k).IsFusibleEdge (p[i]'(by omega)) (p[i + 1]'hi)

/-- An *endpoint-maximal* fusible path in `G_k(S)`: a simple fusible path whose first vertex has
no incoming fusible edge and whose last vertex has no outgoing fusible edge. -/
def IsEndpointMaximalFusiblePath (S : List α) (k : ℕ) (p : List (List α)) : Prop :=
  IsFusiblePath S k p ∧
    (∀ (h : p ≠ []) (x : List α), ¬ (deBruijnGraph S k).IsFusibleEdge x (p.head h)) ∧
    (∀ (h : p ≠ []) (y : List α), ¬ (deBruijnGraph S k).IsFusibleEdge (p.getLast h) y)

/-- An *inclusion-maximal* (longest) simple fusible path in `G_k(S)`: a simple fusible path that
cannot be extended by prepending or appending any vertex. -/
def IsInclusionMaximalFusiblePath (S : List α) (k : ℕ) (p : List (List α)) : Prop :=
  IsFusiblePath S k p ∧
    (∀ x : List α, ¬ IsFusiblePath S k (x :: p)) ∧
    (∀ y : List α, ¬ IsFusiblePath S k (p ++ [y]))

/-- Equation lemma for `IsFusiblePath`. -/
theorem isFusiblePath_iff (S : List α) (k : ℕ) (p : List (List α)) :
    IsFusiblePath S k p ↔
      2 ≤ p.length ∧ p.Nodup ∧
        ∀ (i : ℕ) (hi : i + 1 < p.length),
          (deBruijnGraph S k).IsFusibleEdge (p[i]'(by omega)) (p[i + 1]'hi) := by
  rfl

/-- Equation lemma for `IsEndpointMaximalFusiblePath`. -/
theorem isEndpointMaximalFusiblePath_iff (S : List α) (k : ℕ) (p : List (List α)) :
    IsEndpointMaximalFusiblePath S k p ↔
      IsFusiblePath S k p ∧
        (∀ (h : p ≠ []) (x : List α), ¬ (deBruijnGraph S k).IsFusibleEdge x (p.head h)) ∧
        (∀ (h : p ≠ []) (y : List α), ¬ (deBruijnGraph S k).IsFusibleEdge (p.getLast h) y) := by
  rfl

/-- Equation lemma for `IsInclusionMaximalFusiblePath`. -/
theorem isInclusionMaximalFusiblePath_iff (S : List α) (k : ℕ) (p : List (List α)) :
    IsInclusionMaximalFusiblePath S k p ↔
      IsFusiblePath S k p ∧
        (∀ x : List α, ¬ IsFusiblePath S k (x :: p)) ∧
        (∀ y : List α, ¬ IsFusiblePath S k (p ++ [y])) := by
  rfl

/-- Every vertex on a fusible path lies in `RT_k(S)`. -/
theorem mem_rtLevel_of_mem_isFusiblePath {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k ≤ S.length) {p : List (List α)} (hp : IsFusiblePath S k p)
    {u : List α} (hu : u ∈ p) :
    u ∈ rtLevel S k := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  by_cases hi' : i + 1 < p.length
  · have hmem : (p[i]'(by omega), p[i + 1]'hi') ∈ dbgEdges S k := by
      simpa [deBruijnGraph_edges] using
        ((DirectedMultigraph.isFusibleEdge_iff_eq (G := deBruijnGraph S k)).mp (hp.2.2 i hi')).1
    exact (mem_rtLevel_of_mem_dbgEdges hS hkn hmem).1
  · have hpos : 0 < i := by have := hp.1; omega
    have hmem : (p[i - 1]'(by omega), p[i - 1 + 1]'(by omega)) ∈ dbgEdges S k := by
      simpa [deBruijnGraph_edges] using
        ((DirectedMultigraph.isFusibleEdge_iff_eq (G := deBruijnGraph S k)).mp
          (hp.2.2 (i - 1) (by omega))).1
    have hidx : i - 1 + 1 = i := by omega
    simpa [hidx] using (mem_rtLevel_of_mem_dbgEdges hS hkn hmem).2

/-- Uniqueness of outgoing fusible edges: if `(x, y₁)` and `(x, y₂)` are both fusible, `y₁ = y₂`.
-/
theorem isFusibleEdge_right_unique {S : List α} {k : ℕ} {x y₁ y₂ : List α}
    (h1 : (deBruijnGraph S k).IsFusibleEdge x y₁)
    (h2 : (deBruijnGraph S k).IsFusibleEdge x y₂) :
    y₁ = y₂ := by
  have h1' := (DirectedMultigraph.isFusibleEdge_iff_eq (G := deBruijnGraph S k)).mp h1
  have h2' := (DirectedMultigraph.isFusibleEdge_iff_eq (G := deBruijnGraph S k)).mp h2
  have hm : y₂ ∈ (deBruijnGraph S k).successors x := DirectedMultigraph.mem_successors.mpr h2'.1
  rw [h1'.2.1, Finset.mem_singleton] at hm
  exact hm.symm

/-- Uniqueness of incoming fusible edges: if `(x₁, y)` and `(x₂, y)` are both fusible, `x₁ = x₂`.
-/
theorem isFusibleEdge_left_unique {S : List α} {k : ℕ} {x₁ x₂ y : List α}
    (h1 : (deBruijnGraph S k).IsFusibleEdge x₁ y)
    (h2 : (deBruijnGraph S k).IsFusibleEdge x₂ y) :
    x₁ = x₂ := by
  have h1' := (DirectedMultigraph.isFusibleEdge_iff_eq (G := deBruijnGraph S k)).mp h1
  have h2' := (DirectedMultigraph.isFusibleEdge_iff_eq (G := deBruijnGraph S k)).mp h2
  have hm : x₂ ∈ (deBruijnGraph S k).predecessors y :=
    DirectedMultigraph.mem_predecessors.mpr h2'.1
  rw [h1'.2.2, Finset.mem_singleton] at hm
  exact hm.symm

/-- For `1 ≤ k ≤ |S|`, the `k`-mer starting with the unique sentinel `S[|S| - 1]` has `rtSize = 1`.
-/
theorem exists_rtLevel_rtSize_eq_one {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) :
    ∃ u ∈ rtLevel S k, rtSize S u = 1 := by
  let r₀ := S.rotate (S.length - 1)
  have hr₀_mem : r₀ ∈ bwtMatrix S := rotate_mem_bwtMatrix hS (S.length - 1)
  let u₀ := r₀.take k
  have hu₀_lvl : u₀ ∈ rtLevel S k := mem_rtLevel_iff.mpr ⟨r₀, hr₀_mem, rfl⟩
  have hu₀N := mem_rtNodes_of_mem_rtLevel hkn hu₀_lvl
  have hr₀_len : r₀.length = S.length := List.length_rotate S (S.length - 1)
  have hr₀_0 : r₀[0]'(by omega) = S[S.length - 1]'(by have := hS.length_pos; omega) := by
    simp only [r₀, List.getElem_rotate, Nat.zero_add,
      Nat.mod_eq_of_lt (by have := hS.length_pos; omega : S.length - 1 < S.length)]
  have hu₀_0 : u₀[0]'(by simp [u₀, hr₀_len]; omega) =
      S[S.length - 1]'(by have := hS.length_pos; omega) := by
    simpa [u₀] using hr₀_0
  have huniq : ∀ r ∈ bwtMatrix S, r.take k = u₀ → r = r₀ := by
    intro r hr htake
    obtain ⟨i, hi, rfl⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr
    have hri_len : (S.rotate i).length = S.length := List.length_rotate S i
    have h0 : (S.rotate i)[0]'(by omega) = S[S.length - 1]'(by have := hS.length_pos; omega) := by
      have h := congrArg (fun l => l[0]?) htake
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by simp [u₀, hr₀_len]; omega)] at h
      exact (Option.some.inj h).trans hu₀_0
    simp only [List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hi] at h0
    have hi_eq : i = S.length - 1 :=
      hS.eq_sub_one_of_getElem_eq_getLast hi (by simpa [List.getLast_eq_getElem] using h0)
    rw [hi_eq]
  have hrb_lt : rtRb S u₀ < (bwtMatrix S).length := rtRb_lt_length_bwtMatrix hu₀N
  have hlb_le := rtLb_le_rtRb hu₀N
  have hlb_lt : rtLb S u₀ < (bwtMatrix S).length := by omega
  have hu₀_len : u₀.length = k := length_of_mem_rtLevel hkn hu₀_lvl
  have h1 := (take_getElem_bwtMatrix_eq_iff hu₀N hlb_lt).mpr ⟨le_rfl, hlb_le⟩
  have h2 := (take_getElem_bwtMatrix_eq_iff hu₀N hrb_lt).mpr ⟨hlb_le, le_rfl⟩
  rw [hu₀_len] at h1 h2
  have heq_row : (bwtMatrix S)[rtLb S u₀]'hlb_lt = (bwtMatrix S)[rtRb S u₀]'hrb_lt :=
    (huniq _ (List.getElem_mem hlb_lt) h1).trans (huniq _ (List.getElem_mem hrb_lt) h2).symm
  have hidx := (List.Nodup.getElem_inj_iff (bwtMatrix_nodup hS)).mp heq_row
  refine ⟨u₀, hu₀_lvl, ?_⟩
  rw [rtSize_eq_rtRb_sub_rtLb_add_one hu₀N]; omega

/-- Any nonempty subset `C ⊆ RT_k(S)` closed under all outgoing edges of `G_k(S)` equals `RT_k(S)`
(strong connectivity of `G_k(S)` via the cyclic walk of `S`). -/
private theorem eq_rtLevel_of_closed_under_edges {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k ≤ S.length) {C : Finset (List α)} (hne : C.Nonempty) (hsub : C ⊆ rtLevel S k)
    (hclosed : ∀ x ∈ C, ∀ y, (x, y) ∈ dbgEdges S k → y ∈ C) :
    C = rtLevel S k := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r₀, hr₀, htake₀⟩ := mem_rtLevel_iff.mp (hsub hx₀)
  obtain ⟨i₀, hi₀, rfl⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr₀
  have hstep : ∀ i < S.length,
      ((S.rotate i).take k, (S.rotate ((i + 1) % S.length)).take k) ∈ dbgEdges S k := by
    intro i hi
    exact mem_dbgEdges_iff.mpr
      ⟨i, hi, Prod.ext (cyclicSlice_take_k hi hkn) (cyclicSlice_drop_one hi hkn)⟩
  have hwalk : ∀ t : ℕ, (S.rotate ((i₀ + t) % S.length)).take k ∈ C := by
    intro t
    induction t with
    | zero => simpa [Nat.mod_eq_of_lt hi₀, htake₀] using hx₀
    | succ t ih =>
      have hlt : (i₀ + t) % S.length < S.length := Nat.mod_lt _ hS.length_pos
      have hedge := hstep ((i₀ + t) % S.length) hlt
      have hmod : ((i₀ + t) % S.length + 1) % S.length = (i₀ + (t + 1)) % S.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
      rw [hmod] at hedge
      exact hclosed _ ih _ hedge
  apply Finset.Subset.antisymm hsub
  intro u hu
  obtain ⟨r, hr, rfl⟩ := mem_rtLevel_iff.mp hu
  obtain ⟨j, hj, rfl⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr
  have hhit : (i₀ + (S.length - i₀ + j)) % S.length = j := by
    rw [show i₀ + (S.length - i₀ + j) = j + S.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  simpa [hhit] using hwalk (S.length - i₀ + j)

/-- **Acyclicity of the fusible subgraph (`|RT_k(S)| < |S|`)**: whenever `(rtLevel S k).card <
S.length` (`1 ≤ k ≤ |S|`), `G_k(S)` contains no closed cycle of fusible edges. -/
theorem not_exists_fusibleCycle_of_card_lt {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) (hlt : (rtLevel S k).card < S.length) :
    ¬ ∃ c : List (List α), 1 ≤ c.length ∧
      (∀ (i : ℕ) (hi : i + 1 < c.length),
        (deBruijnGraph S k).IsFusibleEdge (c[i]'(by omega)) (c[i + 1]'hi)) ∧
      (∀ h : c ≠ [], (deBruijnGraph S k).IsFusibleEdge (c.getLast h) (c.head h)) := by
  rintro ⟨c, hc1, hcons, hclose⟩
  have hc_ne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hc_sub : c.toFinset ⊆ rtLevel S k := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
    by_cases hi1 : i + 1 < c.length
    · exact (fusibleEdge_bwt_props hS hk1 hkn (hcons i hi1)).1
    · have hi_last : c[i]'hi = c.getLast hc_ne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hi_last]
      exact (fusibleEdge_bwt_props hS hk1 hkn (hclose hc_ne)).1
  have hc_closed : ∀ x ∈ c.toFinset, ∀ y, (x, y) ∈ dbgEdges S k → y ∈ c.toFinset := by
    intro x hx y hxy
    have hxy_e : (x, y) ∈ (deBruijnGraph S k).edges := by simpa [deBruijnGraph_edges] using hxy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    by_cases hi1 : i + 1 < c.length
    · have hf := (DirectedMultigraph.isFusibleEdge_iff_eq (G := deBruijnGraph S k)).mp
        (hcons i hi1)
      have hy_mem : y ∈ (deBruijnGraph S k).successors (c[i]'hi) :=
        DirectedMultigraph.mem_successors.mpr hxy_e
      rw [hf.2.1, Finset.mem_singleton] at hy_mem
      rw [hy_mem, List.mem_toFinset]
      exact List.getElem_mem hi1
    · have hi_last : c[i]'hi = c.getLast hc_ne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hf := (DirectedMultigraph.isFusibleEdge_iff_eq (G := deBruijnGraph S k)).mp
        (hclose hc_ne)
      rw [hi_last] at hxy_e
      have hy_mem : y ∈ (deBruijnGraph S k).successors (c.getLast hc_ne) :=
        DirectedMultigraph.mem_successors.mpr hxy_e
      rw [hf.2.1, Finset.mem_singleton] at hy_mem
      rw [hy_mem, List.mem_toFinset]
      exact List.head_mem hc_ne
  have hc_eq : c.toFinset = rtLevel S k :=
    eq_rtLevel_of_closed_under_edges hS hkn
      ⟨c.head hc_ne, List.mem_toFinset.mpr (List.head_mem hc_ne)⟩ hc_sub hc_closed
  have hsz_const : ∀ i (hi : i < c.length), rtSize S (c[i]'hi) = rtSize S (c[0]'(by omega)) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have h1 := (fusibleEdge_bwt_props hS hk1 hkn (hcons i hi)).2.2.1
      rw [← h1, ih (by omega)]
  obtain ⟨u₀, hu₀_lvl, hu₀_sz⟩ := exists_rtLevel_rtSize_eq_one hS hk1 hkn
  obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hc_eq.symm ▸ hu₀_lvl))
  have hc0_sz : rtSize S (c[0]'(by omega)) = 1 := by rw [← hsz_const i₀ hi₀, hu₀_sz]
  have hall_one : ∀ u ∈ rtLevel S k, rtSize S u = 1 := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hc_eq.symm ▸ hu))
    rw [hsz_const j hj, hc0_sz]
  have hsum := sum_rtSize_rtLevel hS hkn
  have hsum_card : ∑ u ∈ rtLevel S k, rtSize S u = (rtLevel S k).card := by
    calc ∑ u ∈ rtLevel S k, rtSize S u = ∑ _u ∈ rtLevel S k, 1 := Finset.sum_congr rfl hall_one
      _ = (rtLevel S k).card := by simp
  omega

/-- Every vertex in a `G_k(S)` with `(rtLevel S k).card = S.length` has both an incoming and an
outgoing fusible edge (so `G_k(S)` is a single cycle of multiplicity-1 fusible edges). -/
theorem exists_fusible_of_card_eq {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hkn : k ≤ S.length) (heq : (rtLevel S k).card = S.length)
    {u : List α} (hu : u ∈ rtLevel S k) :
    (∃ x, (deBruijnGraph S k).IsFusibleEdge x u) ∧
    (∃ y, (deBruijnGraph S k).IsFusibleEdge u y) := by
  have hall_one : ∀ v ∈ rtLevel S k, rtSize S v = 1 := by
    intro v hv
    have hpos : ∀ w ∈ rtLevel S k, 1 ≤ rtSize S w := fun w hw =>
      rtSize_pos (mem_rtNodes_of_mem_rtLevel hkn hw)
    have hsum := sum_rtSize_rtLevel hS hkn
    by_contra hne
    have hge2 : 2 ≤ rtSize S v := by have := hpos v hv; omega
    have hsplit := Finset.add_sum_erase (rtLevel S k) (fun w => rtSize S w) hv
    have hrest : ((rtLevel S k).erase v).card ≤ ∑ w ∈ (rtLevel S k).erase v, rtSize S w := by
      calc ((rtLevel S k).erase v).card = ∑ _w ∈ (rtLevel S k).erase v, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun w hw => hpos w (Finset.mem_of_mem_erase hw)
    have herase : ((rtLevel S k).erase v).card + 1 = (rtLevel S k).card :=
      Finset.card_erase_add_one hv
    omega
  have hrot_uniq : ∀ {v : List α}, v ∈ rtLevel S k → ∀ i < S.length, ∀ j < S.length,
      (S.rotate i).take k = v → (S.rotate j).take k = v → i = j := by
    intro v hv i hi j hj hti htj
    have hvN := mem_rtNodes_of_mem_rtLevel hkn hv
    have hsz1 := hall_one v hv
    have hrb_eq : rtLb S v = rtRb S v := by
      have := rtSize_eq_rtRb_sub_rtLb_add_one hvN; have := rtLb_le_rtRb hvN; omega
    obtain ⟨p₁, hp₁, hM₁⟩ := List.getElem_of_mem (rotate_mem_bwtMatrix hS i)
    obtain ⟨p₂, hp₂, hM₂⟩ := List.getElem_of_mem (rotate_mem_bwtMatrix hS j)
    have hv_len : v.length = k := length_of_mem_rtLevel hkn hv
    have h1 := (take_getElem_bwtMatrix_eq_iff hvN hp₁).mp (by rw [hM₁, hv_len, hti])
    have h2 := (take_getElem_bwtMatrix_eq_iff hvN hp₂).mp (by rw [hM₂, hv_len, htj])
    have hp_eq : p₁ = p₂ := by omega
    exact hS.rotate_injective hi hj (hM₁.symm.trans (hp_eq ▸ hM₂))
  have huniq_step : ∀ v ∈ rtLevel S k, ∃! w, (v, w) ∈ dbgEdges S k := by
    intro v hv
    obtain ⟨r, hr, htake⟩ := mem_rtLevel_iff.mp hv
    obtain ⟨i, hi, rfl⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr
    let w₀ := (S.rotate ((i + 1) % S.length)).take k
    have hedge0 : (v, w₀) ∈ dbgEdges S k :=
      mem_dbgEdges_iff.mpr ⟨i, hi, Prod.ext
        ((cyclicSlice_take_k hi hkn).trans htake) (cyclicSlice_drop_one hi hkn)⟩
    refine ⟨w₀, hedge0, fun w hw => ?_⟩
    obtain ⟨j, hj, hjeq⟩ := mem_dbgEdges_iff.mp hw
    have htj : (S.rotate j).take k = v :=
      (cyclicSlice_take_k hj hkn).symm.trans (Prod.mk.inj hjeq).1
    have hji : j = i := hrot_uniq hv j hj i hi htj htake
    subst hji
    exact (Prod.mk.inj hjeq).2.symm.trans (cyclicSlice_drop_one hj hkn)
  have huniq_pred : ∀ v ∈ rtLevel S k, ∃! w, (w, v) ∈ dbgEdges S k := by
    intro v hv
    obtain ⟨r, hr, htake⟩ := mem_rtLevel_iff.mp hv
    obtain ⟨i, hi, rfl⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr
    let i_prev := (i + S.length - 1) % S.length
    have hip_lt : i_prev < S.length := Nat.mod_lt _ hS.length_pos
    have hip_succ : (i_prev + 1) % S.length = i := by
      simp only [i_prev]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i + S.length - 1 + 1 = i + S.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    let w₀ := (S.rotate i_prev).take k
    have hedge0 : (w₀, v) ∈ dbgEdges S k :=
      mem_dbgEdges_iff.mpr ⟨i_prev, hip_lt, Prod.ext
        (cyclicSlice_take_k hip_lt hkn)
        (by rw [cyclicSlice_drop_one hip_lt hkn, hip_succ, htake])⟩
    refine ⟨w₀, hedge0, fun w hw => ?_⟩
    obtain ⟨j, hj, hjeq⟩ := mem_dbgEdges_iff.mp hw
    have hdrop_eq : (S.rotate ((j + 1) % S.length)).take k = v :=
      (cyclicSlice_drop_one hj hkn).symm.trans (Prod.mk.inj hjeq).2
    have hj1 : (j + 1) % S.length = i :=
      hrot_uniq hv _ (Nat.mod_lt _ hS.length_pos) i hi hdrop_eq htake
    have hj_eq : j = i_prev := by
      have hmod : j = (j + 1 + S.length - 1) % S.length := by
        rw [show j + 1 + S.length - 1 = j + S.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]
      have hmod2 : (j + 1 + S.length - 1) % S.length =
          ((j + 1) % S.length + S.length - 1) % S.length := by
        by_cases hjlt : j + 1 < S.length
        · rw [Nat.mod_eq_of_lt hjlt]
        · have hj_last : j + 1 = S.length := by omega
          rw [hj_last, Nat.mod_self, Nat.zero_add,
            show S.length + S.length - 1 = (S.length - 1) + S.length by omega, Nat.add_mod_right]
      rw [hmod, hmod2, hj1]
    subst hj_eq
    exact (Prod.mk.inj hjeq).1.symm.trans (cyclicSlice_take_k hip_lt hkn)
  have hfus_of_mem : ∀ a b, (a, b) ∈ dbgEdges S k → (deBruijnGraph S k).IsFusibleEdge a b := by
    intro a b hab
    obtain ⟨ha, hb⟩ := mem_rtLevel_of_mem_dbgEdges hS hkn hab
    obtain ⟨b₀, _, hbu⟩ := huniq_step a ha
    obtain ⟨a₀, _, hau⟩ := huniq_pred b hb
    rw [DirectedMultigraph.isFusibleEdge_iff_eq]
    refine ⟨by simpa [deBruijnGraph_edges] using hab, ?_, ?_⟩
    · ext z
      simp only [DirectedMultigraph.mem_successors, deBruijnGraph_edges, Finset.mem_singleton]
      exact ⟨fun h => (hbu z h).trans (hbu b hab).symm, fun h => h ▸ hab⟩
    · ext z
      simp only [DirectedMultigraph.mem_predecessors, deBruijnGraph_edges, Finset.mem_singleton]
      exact ⟨fun h => (hau z h).trans (hau a hab).symm, fun h => h ▸ hab⟩
  obtain ⟨x, hx, _⟩ := huniq_pred u hu
  obtain ⟨y, hy, _⟩ := huniq_step u hu
  exact ⟨⟨x, hfus_of_mem x u hx⟩, ⟨y, hfus_of_mem u y hy⟩⟩

/-- **Equivalence of endpoint-maximal and inclusion-maximal fusible paths**:
whenever `(rtLevel S k).card < S.length` (`1 ≤ k ≤ |S|`), a simple fusible path is
endpoint-maximal iff it is inclusion-maximal (cannot be extended at either end). -/
theorem endpointMaximal_iff_inclusionMaximal {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) (hlt : (rtLevel S k).card < S.length)
    {p : List (List α)} :
    IsEndpointMaximalFusiblePath S k p ↔ IsInclusionMaximalFusiblePath S k p := by
  have hno_cyc := not_exists_fusibleCycle_of_card_lt hS hk1 hkn hlt
  constructor
  · rintro ⟨hp, hno_in, hno_out⟩
    have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by have := hp.1; omega)
    refine ⟨hp, fun x hx => ?_, fun y hy => ?_⟩
    · have h0 := hx.2.2 0 (by simp; have := hp.1; omega)
      have hhead : (x :: p)[1]'(by simp; have := hp.1; omega) = p.head hp_ne := by
        cases p with | nil => exact absurd rfl hp_ne | cons a t => rfl
      rw [List.getElem_cons_zero, hhead] at h0
      exact hno_in hp_ne x h0
    · have hlast_idx := hy.2.2 (p.length - 1) (by simp; have := hp.1; omega)
      have hl1 : (p ++ [y])[p.length - 1]'(by simp; have := hp.1; omega) = p.getLast hp_ne := by
        rw [List.getElem_append_left (by have := hp.1; omega), List.getLast_eq_getElem]
      have hl2 : (p ++ [y])[p.length - 1 + 1]'(by simp; have := hp.1; omega) = y := by
        have hidx : p.length - 1 + 1 = p.length := by have := hp.1; omega
        simp only [hidx, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      rw [hl1, hl2] at hlast_idx
      exact hno_out hp_ne y hlast_idx
  · rintro ⟨hp, hno_pre, hno_app⟩
    have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by have := hp.1; omega)
    refine ⟨hp, fun _ x hx => ?_, fun _ y hy => ?_⟩
    · by_cases hxm : x ∈ p
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxm
        refine hno_cyc ⟨p.take (i + 1), by simp; omega, ?_, ?_⟩
        · intro j hj
          rw [List.length_take, Nat.min_eq_left (by omega)] at hj
          simp only [List.getElem_take]
          exact hp.2.2 j (by omega)
        · intro hne
          have hlast_t : (p.take (i + 1)).getLast hne = p[i]'hi := by
            rw [List.getLast_eq_getElem]
            simp [Nat.min_eq_left (by omega : i + 1 ≤ p.length)]
          have hhead_t : (p.take (i + 1)).head hne = p.head hp_ne := by
            cases p with | nil => exact absurd rfl hp_ne | cons a t => rfl
          rwa [hlast_t, hhead_t]
      · refine hno_pre x ⟨by simp; have := hp.1; omega, List.nodup_cons.mpr ⟨hxm, hp.2.1⟩, ?_⟩
        intro i hi
        cases i with
        | zero => simpa [List.head_eq_getElem_zero] using hx
        | succ i' =>
          simp only [List.getElem_cons_succ]
          exact hp.2.2 i' (by simp at hi; omega)
    · by_cases hym : y ∈ p
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hym
        refine hno_cyc ⟨p.drop i, by simp; omega, ?_, ?_⟩
        · intro j hj
          simp only [List.length_drop] at hj
          simp only [List.getElem_drop]
          have hidx : i + (j + 1) = (i + j) + 1 := by omega
          simpa [hidx] using hp.2.2 (i + j) (by omega)
        · intro hne
          have hlast_d : (p.drop i).getLast hne = p.getLast hp_ne := by
            rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
            simp only [List.length_drop, List.getElem_drop]
            congr 1; omega
          have hhead_d : (p.drop i).head hne = p[i]'hi := by
            rw [List.head_eq_getElem_zero]; simp
          rwa [hlast_d, hhead_d]
      · refine hno_app y ⟨by simp; have := hp.1; omega, ?_, ?_⟩
        · rw [List.nodup_append]
          exact ⟨hp.2.1, List.nodup_singleton y, fun a ha b hb =>
            by rw [List.mem_singleton.mp hb]; exact fun h => hym (h ▸ ha)⟩
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt' : i + 1 < p.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt']
            exact hp.2.2 i hlt'
          · have hi_eq : i = p.length - 1 := by omega
            have h1 : (p ++ [y])[i]'(by simp; omega) = p.getLast hp_ne := by
              rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1
            have h2 : (p ++ [y])[i + 1]'(by simp; omega) = y := by
              have hidx : i + 1 = p.length := by omega
              simp only [hidx, List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_singleton]
            rwa [h1, h2]

/-! ## Canonical finite set `maximalFusiblePaths` and path-to-prefix-interval map -/

/-- Walk forward from vertex `x` along unique outgoing fusible edges for at most `fuel` steps. -/
noncomputable def followFusible (S : List α) (k : ℕ) : ℕ → List α → List (List α)
  | 0, x => [x]
  | fuel + 1, x =>
    if h : ∃ y ∈ (deBruijnGraph S k).successors x, (deBruijnGraph S k).IsFusibleEdge x y then
      x :: followFusible S k fuel h.choose
    else
      [x]

/-- The finite set of starting vertices of endpoint-maximal fusible paths in `G_k(S)`:
vertices in `RT_k(S)` with no incoming fusible edge and at least one outgoing fusible edge. -/
def fusiblePathStarts (S : List α) (k : ℕ) : Finset (List α) :=
  (rtLevel S k).filter fun x =>
    (∀ z ∈ (deBruijnGraph S k).predecessors x, ¬ (deBruijnGraph S k).IsFusibleEdge z x) ∧
    (∃ y ∈ (deBruijnGraph S k).successors x, (deBruijnGraph S k).IsFusibleEdge x y)

/-- The finite set of all endpoint-maximal fusible paths in `G_k(S)`. -/
noncomputable def maximalFusiblePaths (S : List α) (k : ℕ) : Finset (List (List α)) :=
  (fusiblePathStarts S k).image (followFusible S k (rtLevel S k).card)

/-- Map a fusible path `p = [x_1, …, x_w]` to its corresponding prefix interval
`⟨w - 1, [rtLb S x_w, rtRb S x_w]⟩` (`thm:dbg-fps-bwt-pis`, `main.tex:1248`). -/
def pathToPrefixInterval (S : List α) (p : List (List α)) : PrefixInterval :=
  ⟨p.length - 1, rtLb S (p.getLastD []), rtRb S (p.getLastD [])⟩

/-- The finite set of prefix intervals corresponding to all endpoint-maximal fusible paths in
`G_k(S)`. -/
noncomputable def maximalFusiblePrefixIntervals (S : List α) (k : ℕ) : Finset PrefixInterval :=
  (maximalFusiblePaths S k).image (pathToPrefixInterval S)

/-- Equation lemma for `pathToPrefixInterval`. -/
theorem pathToPrefixInterval_eq (S : List α) (p : List (List α)) :
    pathToPrefixInterval S p = ⟨p.length - 1, rtLb S (p.getLastD []), rtRb S (p.getLastD [])⟩ := by
  rfl

/-- Equation lemma for `maximalFusiblePrefixIntervals`. -/
theorem maximalFusiblePrefixIntervals_eq (S : List α) (k : ℕ) :
    maximalFusiblePrefixIntervals S k = (maximalFusiblePaths S k).image (pathToPrefixInterval S) :=
  by rfl

/-- `followFusible S k fuel x` always begins with `x` and is nonempty. -/
private theorem followFusible_head (S : List α) (k fuel : ℕ) (x : List α) :
    ∃ t, followFusible S k fuel x = x :: t := by
  cases fuel with
  | zero => exact ⟨[], rfl⟩
  | succ f =>
    unfold followFusible
    split_ifs <;> exact ⟨_, rfl⟩

/-- Consecutive elements of `followFusible S k fuel x` are fusible edges. -/
private theorem followFusible_edges (S : List α) (k fuel : ℕ) (x : List α) :
    ∀ (i : ℕ) (hi : i + 1 < (followFusible S k fuel x).length),
      (deBruijnGraph S k).IsFusibleEdge
        ((followFusible S k fuel x)[i]'(by omega))
        ((followFusible S k fuel x)[i + 1]'hi) := by
  induction fuel generalizing x with
  | zero => intro i hi; simp [followFusible] at hi
  | succ f ih =>
    intro i hi
    unfold followFusible at hi ⊢
    split_ifs at hi ⊢ with h
    · cases i with
      | zero =>
        obtain ⟨t, ht⟩ := followFusible_head S k f h.choose
        simpa [ht] using h.choose_spec.2
      | succ i' =>
        simp only [List.length_cons] at hi
        simpa using ih h.choose i' (by omega)
    · simp at hi

/-- When `G_k(S)` is fusible-acyclic, `followFusible S k fuel x` is duplicate-free. -/
private theorem followFusible_nodup {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) (hlt : (rtLevel S k).card < S.length)
    (fuel : ℕ) (x : List α) :
    (followFusible S k fuel x).Nodup := by
  have hno_cyc := not_exists_fusibleCycle_of_card_lt hS hk1 hkn hlt
  have hedges := followFusible_edges S k fuel x
  by_contra hnd
  rw [List.nodup_iff_injective_getElem] at hnd
  have hex : ∃ (i j : Fin (followFusible S k fuel x).length),
      (followFusible S k fuel x)[i.1]'i.2 = (followFusible S k fuel x)[j.1]'j.2 ∧ i ≠ j := by
    by_contra hall
    exact hnd fun i j h => by
      by_contra hne; exact hall ⟨i, j, h, hne⟩
  obtain ⟨i, j, hij_val, hne⟩ := hex
  wlog hlt_ij : i.1 < j.1 generalizing i j
  · exact this j i hij_val.symm hne.symm (by omega)
  let p := followFusible S k fuel x
  have hp_len : p.length = (followFusible S k fuel x).length := rfl
  let c := (p.drop i.1).take (j.1 - i.1)
  refine hno_cyc ⟨c, ?_, ?_, ?_⟩
  · simp [c]; omega
  · intro m hm
    have hclen : c.length = j.1 - i.1 := by simp [c]; omega
    rw [hclen] at hm
    simp only [c, List.getElem_take, List.getElem_drop]
    have hidx : i.1 + (m + 1) = (i.1 + m) + 1 := by omega
    simpa [hidx] using hedges (i.1 + m) (by omega)
  · intro hcne
    have hclen : c.length = j.1 - i.1 := by simp [c]; omega
    have hlast_c : c.getLast hcne = p[j.1 - 1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      simp only [c, hclen, List.getElem_take, List.getElem_drop]
      congr 1; omega
    have hhead_c : c.head hcne = p[i.1]'i.2 := by
      rw [List.head_eq_getElem_zero]; simp [c]
    rw [hlast_c, hhead_c, hij_val]
    have hidx : j.1 - 1 + 1 = j.1 := by omega
    simpa [hidx] using hedges (j.1 - 1) (by omega)

/-- When `p` is any endpoint-maximal fusible path, `followFusible S k fuel (p.head _)` equals `p`
whenever `p.length ≤ fuel + 1`. -/
private theorem followFusible_eq_of_endpointMaximal {S : List α} {k : ℕ}
    {p : List (List α)} (hp : IsEndpointMaximalFusiblePath S k p) (hp_ne : p ≠ []) :
    ∀ fuel, p.length ≤ fuel + 1 → followFusible S k fuel (p.head hp_ne) = p := by
  have hgen : ∀ (q : List (List α)) (hq_ne : q ≠ []),
      (∀ i (hi : i + 1 < q.length),
        (deBruijnGraph S k).IsFusibleEdge (q[i]'(by omega)) (q[i + 1]'hi)) →
      (∀ y, ¬ (deBruijnGraph S k).IsFusibleEdge (q.getLast hq_ne) y) →
      ∀ fuel, q.length ≤ fuel + 1 → followFusible S k fuel (q.head hq_ne) = q := by
    intro q
    induction q with
    | nil => intro h; exact absurd rfl h
    | cons a rest ih =>
      intro _ hedges hno_out fuel hlen
      cases rest with
      | nil =>
        cases fuel with
        | zero => rfl
        | succ f =>
          unfold followFusible
          have hno : ¬ ∃ y ∈ (deBruijnGraph S k).successors a,
              (deBruijnGraph S k).IsFusibleEdge a y := fun ⟨y, _, hy⟩ => hno_out y hy
          simp [hno]
      | cons b rest' =>
        cases fuel with
        | zero => simp at hlen
        | succ f =>
          have hab : (deBruijnGraph S k).IsFusibleEdge a b := by simpa using hedges 0 (by simp)
          have hb_succ : b ∈ (deBruijnGraph S k).successors a :=
            DirectedMultigraph.mem_successors.mpr
              ((DirectedMultigraph.isFusibleEdge_iff.mp hab).1)
          have hex : ∃ y ∈ (deBruijnGraph S k).successors a,
              (deBruijnGraph S k).IsFusibleEdge a y := ⟨b, hb_succ, hab⟩
          unfold followFusible
          simp only [List.head_cons, hex, ↓reduceDIte]
          have hch : hex.choose = b := isFusibleEdge_right_unique hex.choose_spec.2 hab
          rw [hch]
          congr 1
          refine ih (List.cons_ne_nil b rest')
            (fun i hi => by
              have h := hedges (i + 1)
                (by simp only [List.length_cons, add_lt_add_iff_right] at hi ⊢; exact hi)
              simpa [List.getElem_cons_succ] using h)
            (fun y hy => hno_out y (by simpa using hy)) f (by simp at hlen ⊢; omega)
  exact hgen p hp_ne hp.1.2.2 (hp.2.2 hp_ne)

/-- **Exact membership characterization of `maximalFusiblePaths S k`**:
for ALL `1 ≤ k ≤ |S|`, `p ∈ maximalFusiblePaths S k ↔ IsEndpointMaximalFusiblePath S k p`. -/
theorem mem_maximalFusiblePaths_iff {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) {p : List (List α)} :
    p ∈ maximalFusiblePaths S k ↔ IsEndpointMaximalFusiblePath S k p := by
  by_cases hcard : (rtLevel S k).card < S.length
  · constructor
    · intro hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      simp only [fusiblePathStarts, Finset.mem_filter] at hx
      have hpos_lvl : 1 ≤ (rtLevel S k).card := Finset.card_pos.mpr ⟨x, hx.1⟩
      obtain ⟨f, hf⟩ : ∃ f, (rtLevel S k).card = f + 1 := ⟨(rtLevel S k).card - 1, by omega⟩
      have hlen2 : 2 ≤ (followFusible S k (rtLevel S k).card x).length := by
        rw [hf]; unfold followFusible; simp only [hx.2.2, ↓reduceDIte]
        obtain ⟨t, ht⟩ := followFusible_head S k f hx.2.2.choose
        simp [ht]
      have hnd := followFusible_nodup hS hk1 hkn hcard (rtLevel S k).card x
      have hedges := followFusible_edges S k (rtLevel S k).card x
      have hfp : IsFusiblePath S k (followFusible S k (rtLevel S k).card x) :=
        ⟨hlen2, hnd, hedges⟩
      have hhead_x : ∀ hne, (followFusible S k (rtLevel S k).card x).head hne = x := by
        intro hne
        obtain ⟨t, ht⟩ := followFusible_head S k (rtLevel S k).card x
        simp [ht]
      have hno_out : ∀ hne y, ¬ (deBruijnGraph S k).IsFusibleEdge
          ((followFusible S k (rtLevel S k).card x).getLast hne) y := by
        intro hne y hy
        have hlast_no : ∀ m (u : List α), (followFusible S k m u).length ≤ m →
            ∀ hne' z, ¬ (deBruijnGraph S k).IsFusibleEdge
              ((followFusible S k m u).getLast hne') z := by
          intro m
          induction m with
          | zero => intro u h; simp [followFusible] at h
          | succ m ihm =>
            intro u hlen hne' z hz
            unfold followFusible at hlen hne' hz
            split_ifs at hlen hne' hz with hex
            · obtain ⟨t, ht⟩ := followFusible_head S k m hex.choose
              have hne_sub : followFusible S k m hex.choose ≠ [] := by rw [ht]; simp
              have hgl : (u :: followFusible S k m hex.choose).getLast hne' =
                  (followFusible S k m hex.choose).getLast hne_sub :=
                List.getLast_cons hne_sub
              rw [hgl] at hz
              exact ihm hex.choose (by simp at hlen; omega) hne_sub z hz
            · have hz' : (deBruijnGraph S k).IsFusibleEdge u z := by simpa using hz
              exact hex ⟨z, DirectedMultigraph.mem_successors.mpr
                (DirectedMultigraph.isFusibleEdge_iff.mp hz').1, hz'⟩
        have hsub_lvl : (followFusible S k (rtLevel S k).card x).toFinset ⊆ rtLevel S k :=
          fun u hu => mem_rtLevel_of_mem_isFusiblePath hS hkn hfp (List.mem_toFinset.mp hu)
        have hlen_le : (followFusible S k (rtLevel S k).card x).length ≤ (rtLevel S k).card := by
          rw [← List.toFinset_card_of_nodup hnd]
          exact Finset.card_le_card hsub_lvl
        exact hlast_no (rtLevel S k).card x hlen_le hne y hy
      exact ⟨hfp, fun hne z hz => by
        rw [hhead_x hne] at hz
        exact hx.2.1 z (DirectedMultigraph.mem_predecessors.mpr
          (DirectedMultigraph.isFusibleEdge_iff.mp hz).1) hz, hno_out⟩
    · intro hp
      have hne : p ≠ [] := List.ne_nil_of_length_pos (by have := hp.1.1; omega)
      have hhead_lvl := mem_rtLevel_of_mem_isFusiblePath hS hkn hp.1 (List.head_mem hne)
      have hhead_edge : (deBruijnGraph S k).IsFusibleEdge (p.head hne)
          (p[1]'(by have := hp.1.1; omega)) := by
        simpa [List.head_eq_getElem_zero] using hp.1.2.2 0 (by have := hp.1.1; omega)
      have hhead_out : ∃ y ∈ (deBruijnGraph S k).successors (p.head hne),
          (deBruijnGraph S k).IsFusibleEdge (p.head hne) y :=
        ⟨p[1]'(by have := hp.1.1; omega), DirectedMultigraph.mem_successors.mpr
          (DirectedMultigraph.isFusibleEdge_iff.mp hhead_edge).1, hhead_edge⟩
      have hstart : p.head hne ∈ fusiblePathStarts S k := by
        simp only [fusiblePathStarts, Finset.mem_filter]
        exact ⟨hhead_lvl, fun z _ => hp.2.1 hne z, hhead_out⟩
      have hsub : p.toFinset ⊆ rtLevel S k := fun u hu =>
        mem_rtLevel_of_mem_isFusiblePath hS hkn hp.1 (List.mem_toFinset.mp hu)
      have hlen_le : p.length ≤ (rtLevel S k).card := by
        rw [← List.toFinset_card_of_nodup hp.1.2.1]
        exact Finset.card_le_card hsub
      exact Finset.mem_image.mpr
        ⟨p.head hne, hstart, followFusible_eq_of_endpointMaximal hp hne _ (by omega)⟩
  · have hcard_eq : (rtLevel S k).card = S.length := by
      have := card_rtLevel_le_length hS hkn; omega
    constructor
    · intro hp
      obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hp
      simp only [fusiblePathStarts, Finset.mem_filter] at hx
      obtain ⟨⟨z, hz⟩, _⟩ := exists_fusible_of_card_eq hS hkn hcard_eq hx.1
      exact absurd hz (hx.2.1 z (DirectedMultigraph.mem_predecessors.mpr
        (DirectedMultigraph.isFusibleEdge_iff.mp hz).1))
    · intro hp
      have hne : p ≠ [] := List.ne_nil_of_length_pos (by have := hp.1.1; omega)
      have hh_lvl := mem_rtLevel_of_mem_isFusiblePath hS hkn hp.1 (List.head_mem hne)
      obtain ⟨⟨z, hz⟩, _⟩ := exists_fusible_of_card_eq hS hkn hcard_eq hh_lvl
      exact absurd hz (hp.2.1 hne z)

/-- Distinct endpoint-maximal fusible paths are vertex-disjoint (`main.tex:1263`). -/
theorem disjoint_of_mem_maximalFusiblePaths {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) {p₁ p₂ : List (List α)}
    (hp₁ : p₁ ∈ maximalFusiblePaths S k) (hp₂ : p₂ ∈ maximalFusiblePaths S k) (hne : p₁ ≠ p₂) :
    ∀ u ∈ p₁, u ∉ p₂ := by
  have he1 := (mem_maximalFusiblePaths_iff hS hk1 hkn).mp hp₁
  have he2 := (mem_maximalFusiblePaths_iff hS hk1 hkn).mp hp₂
  intro u hu1 hu2
  obtain ⟨i₁, hi₁, h1⟩ := List.getElem_of_mem hu1
  obtain ⟨i₂, hi₂, h2⟩ := List.getElem_of_mem hu2
  have hback : ∀ d, d ≤ i₁ → d ≤ i₂ →
      p₁[i₁ - d]'(by omega) = p₂[i₂ - d]'(by omega) := by
    intro d
    induction d with
    | zero => intro _ _; simpa using h1.trans h2.symm
    | succ d ih =>
      intro hd1 hd2
      have heq := ih (by omega) (by omega)
      have hf1 := he1.1.2.2 (i₁ - (d + 1)) (by omega)
      have hf2 := he2.1.2.2 (i₂ - (d + 1)) (by omega)
      have ha1 : i₁ - (d + 1) + 1 = i₁ - d := by omega
      have ha2 : i₂ - (d + 1) + 1 = i₂ - d := by omega
      simp only [ha1] at hf1; simp only [ha2] at hf2
      rw [heq] at hf1
      exact isFusibleEdge_left_unique hf1 hf2
  have hp1_ne : p₁ ≠ [] := List.ne_nil_of_length_pos (by have := he1.1.1; omega)
  have hp2_ne : p₂ ≠ [] := List.ne_nil_of_length_pos (by have := he2.1.1; omega)
  have hi_eq : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · have h0 := hback i₁ le_rfl (by omega)
      have hf := he2.1.2.2 (i₂ - i₁ - 1) (by omega)
      have ha : i₂ - i₁ - 1 + 1 = i₂ - i₁ := by omega
      simp only [ha] at hf
      have hhead1 : p₁[i₁ - i₁]'(by omega) = p₁.head hp1_ne := by
        simp [List.head_eq_getElem_zero]
      rw [← h0, hhead1] at hf
      exact absurd hf (he1.2.1 hp1_ne _)
    · exact heq
    · have h0 := hback i₂ (by omega) le_rfl
      have hf := he1.1.2.2 (i₁ - i₂ - 1) (by omega)
      have ha : i₁ - i₂ - 1 + 1 = i₁ - i₂ := by omega
      simp only [ha] at hf
      have hhead2 : p₂[i₂ - i₂]'(by omega) = p₂.head hp2_ne := by
        simp [List.head_eq_getElem_zero]
      rw [h0, hhead2] at hf
      exact absurd hf (he2.2.1 hp2_ne _)
  have hhead_eq : p₁.head hp1_ne = p₂.head hp2_ne := by
    have h0 := hback i₁ le_rfl (by omega)
    simpa [hi_eq, List.head_eq_getElem_zero] using h0
  have hsub1 : p₁.toFinset ⊆ rtLevel S k := fun w hw =>
    mem_rtLevel_of_mem_isFusiblePath hS hkn he1.1 (List.mem_toFinset.mp hw)
  have hsub2 : p₂.toFinset ⊆ rtLevel S k := fun w hw =>
    mem_rtLevel_of_mem_isFusiblePath hS hkn he2.1 (List.mem_toFinset.mp hw)
  have hl1 : p₁.length ≤ (rtLevel S k).card := by
    rw [← List.toFinset_card_of_nodup he1.1.2.1]; exact Finset.card_le_card hsub1
  have hl2 : p₂.length ≤ (rtLevel S k).card := by
    rw [← List.toFinset_card_of_nodup he2.1.2.1]; exact Finset.card_le_card hsub2
  have hf1 := followFusible_eq_of_endpointMaximal he1 hp1_ne (rtLevel S k).card (by omega)
  have hf2 := followFusible_eq_of_endpointMaximal he2 hp2_ne (rtLevel S k).card (by omega)
  exact hne (hf1.symm.trans (hhead_eq ▸ hf2))

/-- Whenever `(rtLevel S k).card < S.length`, every fusible edge `(x, y)` in `G_k(S)` occurs as a
consecutive pair `(p[i], p[i + 1])` on a unique `p ∈ maximalFusiblePaths S k`. -/
theorem exists_mem_maximalFusiblePaths_of_isFusibleEdge {S : List α} (hS : IsNullTerminated S)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ S.length) (hlt : (rtLevel S k).card < S.length)
    {x y : List α} (hfus : (deBruijnGraph S k).IsFusibleEdge x y) :
    ∃ p ∈ maximalFusiblePaths S k, ∃ (i : ℕ) (hi : i + 1 < p.length),
      p[i]'(by omega) = x ∧ p[i + 1]'hi = y := by
  have hback : ∀ fuel (v : List α), v ∈ rtLevel S k →
      (∃ u, (deBruijnGraph S k).IsFusibleEdge v u) →
      ∃ q : List (List α), 1 ≤ q.length ∧ q.Nodup ∧
        (∀ i (hi : i + 1 < q.length),
          (deBruijnGraph S k).IsFusibleEdge (q[i]'(by omega)) (q[i + 1]'hi)) ∧
        (∀ hne, q.getLast hne = v) ∧
        (q.length = fuel + 1 ∨ ∀ hne z, ¬ (deBruijnGraph S k).IsFusibleEdge z (q.head hne)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro v _ _
      exact ⟨[v], le_rfl, List.nodup_singleton v, fun _ hi => by simp at hi,
        fun _ => rfl, Or.inl rfl⟩
    | succ f ih =>
      intro v hv hout
      obtain ⟨q, hq1, hq_nd, hq_e, hq_last, hq_end⟩ := ih v hv hout
      have hq_ne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
      rcases hq_end with hlen_f | hno_in
      · by_cases hin : ∃ z, (deBruijnGraph S k).IsFusibleEdge z (q.head hq_ne)
        · obtain ⟨z, hz⟩ := hin
          have hz_not_mem : z ∉ q := by
            intro hzm
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzm
            refine not_exists_fusibleCycle_of_card_lt hS hk1 hkn hlt
              ⟨q.take (i + 1), by simp; omega, ?_, ?_⟩
            · intro j hj
              rw [List.length_take, Nat.min_eq_left (by omega)] at hj
              simp only [List.getElem_take]; exact hq_e j (by omega)
            · intro hne
              have hlt1 : (q.take (i + 1)).getLast hne = q[i]'hi := by
                rw [List.getLast_eq_getElem]; simp [Nat.min_eq_left (by omega : i + 1 ≤ q.length)]
              have hhd1 : (q.take (i + 1)).head hne = q.head hq_ne := by
                cases q with | nil => exact absurd rfl hq_ne | cons a t => rfl
              rwa [hlt1, hhd1]
          refine ⟨z :: q, by simp, List.nodup_cons.mpr ⟨hz_not_mem, hq_nd⟩, ?_, ?_,
            Or.inl (by simp [hlen_f])⟩
          · intro i hi
            cases i with
            | zero => simpa [List.head_eq_getElem_zero] using hz
            | succ i' => simpa using hq_e i' (by simp at hi; omega)
          · intro _; rw [List.getLast_cons hq_ne, hq_last hq_ne]
        · push Not at hin
          exact ⟨q, hq1, hq_nd, hq_e, hq_last, Or.inr fun _ => hin⟩
      · exact ⟨q, hq1, hq_nd, hq_e, hq_last, Or.inr hno_in⟩
  have hx_lvl := (fusibleEdge_bwt_props hS hk1 hkn hfus).1
  obtain ⟨q, hq1, hq_nd, hq_e, hq_last, hq_end⟩ :=
    hback (rtLevel S k).card x hx_lvl ⟨y, hfus⟩
  have hq_ne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hq_sub : q.toFinset ⊆ rtLevel S k := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw)
    by_cases hi1 : i + 1 < q.length
    · exact (fusibleEdge_bwt_props hS hk1 hkn (hq_e i hi1)).1
    · have : q[i]'hi = x := by
        rw [← hq_last hq_ne, List.getLast_eq_getElem]; congr 1; omega
      rwa [this]
  have hq_len_le : q.length ≤ (rtLevel S k).card := by
    rw [← List.toFinset_card_of_nodup hq_nd]; exact Finset.card_le_card hq_sub
  have hno_in : ∀ z, ¬ (deBruijnGraph S k).IsFusibleEdge z (q.head hq_ne) := by
    rcases hq_end with hlen | hno
    · omega
    · exact hno hq_ne
  have hhead_out : ∃ u, (deBruijnGraph S k).IsFusibleEdge (q.head hq_ne) u := by
    by_cases hq_one : q.length = 1
    · have hhead_eq : q.head hq_ne = x := by
        rw [List.head_eq_getElem_zero, ← hq_last hq_ne, List.getLast_eq_getElem]
        congr 1; omega
      exact ⟨y, hhead_eq ▸ hfus⟩
    · refine ⟨q[1]'(by omega), ?_⟩
      simpa [List.head_eq_getElem_zero] using hq_e 0 (by omega)
  have hstart : q.head hq_ne ∈ fusiblePathStarts S k := by
    simp only [fusiblePathStarts, Finset.mem_filter]
    obtain ⟨u, hu⟩ := hhead_out
    exact ⟨hq_sub (List.mem_toFinset.mpr (List.head_mem hq_ne)), fun z _ => hno_in z,
      ⟨u, DirectedMultigraph.mem_successors.mpr (DirectedMultigraph.isFusibleEdge_iff.mp hu).1, hu⟩⟩
  let p := followFusible S k (rtLevel S k).card (q.head hq_ne)
  have hp_mem : p ∈ maximalFusiblePaths S k := Finset.mem_image_of_mem _ hstart
  have hp_max := (mem_maximalFusiblePaths_iff hS hk1 hkn).mp hp_mem
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by have := hp_max.1.1; omega)
  have hp_head : p.head hp_ne = q.head hq_ne := by
    obtain ⟨t, ht⟩ := followFusible_head S k (rtLevel S k).card (q.head hq_ne)
    simp [p, ht]
  have hprefix : ∀ i (hi : i < q.length), ∃ hip : i < p.length, p[i]'hip = q[i]'hi := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact ⟨by have := hp_max.1.1; omega, by simpa [List.head_eq_getElem_zero] using hp_head⟩
    | succ i ih =>
      intro hi
      obtain ⟨hip, hpi⟩ := ih (by omega)
      have hedge_q : (deBruijnGraph S k).IsFusibleEdge (p[i]'hip) (q[i + 1]'hi) := by
        rw [hpi]; exact hq_e i hi
      have hlt_p : i + 1 < p.length := by
        by_contra hge
        have hlast_p : p[i]'hip = p.getLast hp_ne := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hlast_p] at hedge_q
        exact hp_max.2.2 hp_ne _ hedge_q
      have hnext := isFusibleEdge_right_unique (hp_max.1.2.2 i hlt_p) hedge_q
      exact ⟨hlt_p, hnext⟩
  obtain ⟨hlast_lt, hlast_eq⟩ := hprefix (q.length - 1) (by omega)
  have hpx : p[q.length - 1]'hlast_lt = x := by
    rw [hlast_eq, ← List.getLast_eq_getElem hq_ne, hq_last hq_ne]
  have hnext_lt : (q.length - 1) + 1 < p.length := by
    by_contra hge
    have hlast_p : p[q.length - 1]'hlast_lt = p.getLast hp_ne := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    exact hp_max.2.2 hp_ne y (hlast_p ▸ hpx.symm ▸ hfus)
  have hpy : p[(q.length - 1) + 1]'hnext_lt = y :=
    isFusibleEdge_right_unique (hpx ▸ hp_max.1.2.2 (q.length - 1) hnext_lt) hfus
  exact ⟨p, hp_mem, q.length - 1, hnext_lt, hpx, hpy⟩

end Papers.arxiv_1911_00044
