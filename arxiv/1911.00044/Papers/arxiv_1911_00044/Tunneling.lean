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

public import Papers.arxiv_1911_00044.TunnelingPaths
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Theorem 3 and Corollary 1: Fusible Paths and Tunneled BWT Size (`arXiv:1911.00044`, Section 5)

This module proves Theorem 3 (`thm:dbg-fps-bwt-pis`, `main.tex:1241-1266`) and Corollary 1
(`cor:erdbgedgecnttbwtlength`, `main.tex:1415-1431`) of Baier, Büchler, Ohlebusch, and Weber,
*Edge minimization in de Bruijn graphs* (`arXiv:1911.00044`).

## Main results

* `prefixIntervalCol_pathToPrefixInterval`: column-to-node correspondence between a fusible path
  `p = (x_1, …, x_w)` and the prefix interval `⟨w - 1, [rtLb S x_w, rtRb S x_w]⟩`.
* `thm_dbg_fps_bwt_pis`: **Theorem 3** (`thm:dbg-fps-bwt-pis`, `main.tex:1241-1266`) — every
  maximal fusible path corresponds to a positive-width self-disjoint prefix interval containing
  `(w - 1) * (j - i + 1)` edges, and distinct paths yield pairwise disjoint prefix intervals.
* `cor_erdbgedgecnttbwtlength`: **Corollary 1** (`cor:erdbgedgecnttbwtlength`, `main.tex:1415-1431`)
  — tunneling all maximal fusible prefix intervals yields a tunneled BWT of exact length
  `reducedEdgeCount S k`.

## References

* Uwe Baier, Thomas Büchler, Enno Ohlebusch, and Pascal Weber, *Edge minimization in de Bruijn
  graphs*, `arXiv:1911.00044` (2019), Section 5.
-/

public section

namespace Papers.arxiv_1911_00044

open Cslib.Algorithms.Lean.BurrowsWheeler List

variable {α : Type*} [LinearOrder α]

/-! ## Theorem 3 (`thm:dbg-fps-bwt-pis`, `main.tex:1241-1266`) -/

/-- Exact column characterization of `pathToPrefixInterval S p` for any simple fusible path `p`:
for `0 ≤ m < p.length`, `prefixIntervalCol S hS (pathToPrefixInterval S p) m` is precisely the BWT
interval of `p[p.length - 1 - m]`. -/
theorem prefixIntervalCol_pathToPrefixInterval {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) {p : List (List α)} (hp : IsFusiblePath S k p)
    {m : ℕ} (hm : m < p.length) (q : Fin S.length) :
    q ∈ prefixIntervalCol S hS (pathToPrefixInterval S p) m ↔
      rtLb S (p[p.length - 1 - m]'(by omega)) ≤ q.1 ∧
      q.1 ≤ rtRb S (p[p.length - 1 - m]'(by omega)) := by
  have hp' := (isFusiblePath_iff S k p).mp hp
  have hp_pos : 0 < p.length := by have := hp'.1; omega
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos hp_pos
  have hlastD : p.getLastD [] = p[p.length - 1]'(Nat.sub_lt hp_pos Nat.one_pos) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hp_ne, Option.getD_some,
      List.getLast_eq_getElem]
  rw [mem_prefixIntervalCol_iff]
  induction m generalizing q with
  | zero =>
    simp only [pathToPrefixInterval_eq, hlastD, Nat.sub_zero, Int.natCast_zero, lfIter_zero]
    exact ⟨fun ⟨y, h1, h2, hy⟩ => hy ▸ ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨q, h1, h2, rfl⟩⟩
  | succ m ih =>
    have hf_step := hp'.2.2 (p.length - 1 - (m + 1)) (by omega)
    have hidx : p.length - 1 - (m + 1) + 1 = p.length - 1 - m := by omega
    simp only [hidx] at hf_step
    have hprops := fusibleEdge_bwt_props hS hk1 hkn hf_step
    constructor
    · rintro ⟨y, hlb, hrb, rfl⟩
      rw [lfIter_natCast_succ]
      have hprev := (ih (by omega) (lfIter S hS (m : ℤ) y)).mp ⟨y, hlb, hrb, rfl⟩
      exact (hprops.2.2.2.2.2 (lfIter S hS (m : ℤ) y)).mp hprev
    · intro hq
      let r := (lfPerm S hS).symm q
      have hr_lf : lfPerm S hS r = q := (lfPerm S hS).apply_symm_apply q
      have hr_in : rtLb S (p[p.length - 1 - m]'(by omega)) ≤ r.1 ∧
          r.1 ≤ rtRb S (p[p.length - 1 - m]'(by omega)) :=
        (hprops.2.2.2.2.2 r).mpr (by rwa [hr_lf])
      obtain ⟨y, hlb, hrb, hy⟩ := (ih (by omega) r).mpr hr_in
      exact ⟨y, hlb, hrb, by rw [lfIter_natCast_succ, hy, hr_lf]⟩

/-- **Theorem 3 (`thm:dbg-fps-bwt-pis`, `main.tex:1241-1266`)**:
Let `G_k(S)` (`1 ≤ k ≤ |S|`) be the order-`k` de Bruijn graph of `S` and let `P =
maximalFusiblePaths S k` be all endpoint-maximal fusible paths in `G_k(S)` (which coincides with
all longest / inclusion-maximal simple fusible paths whenever `(rtLevel S k).card < S.length`).
1. Each path `p = (x_1, …, x_w) ∈ P` corresponds to a positive-width self-disjoint prefix interval
   `pi = ⟨w - 1, [rtLb S x_w, rtRb S x_w]⟩` in `bwtLast S`, and the total number of edges (with
   multiplicity) between consecutive nodes of `p` equals `(w - 1) * (pi.rb - pi.lb + 1)`.
2. The correspondence `pathToPrefixInterval S` is injective on `P`, and the resulting prefix
   intervals `maximalFusiblePrefixIntervals S k` are pairwise disjoint. -/
theorem thm_dbg_fps_bwt_pis {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) :
    (∀ p ∈ maximalFusiblePaths S k,
      let pi := pathToPrefixInterval S p
      1 ≤ pi.width ∧
      IsSelfDisjointPrefixInterval S hS pi ∧
      (∑ i : Fin (p.length - 1),
          (dbgEdges S k).count (p[i.1]'(by omega), p[i.1 + 1]'(by omega))) =
        (p.length - 1) * (pi.rb - pi.lb + 1)) ∧
    Set.InjOn (pathToPrefixInterval S) (maximalFusiblePaths S k : Set (List (List α))) ∧
    AreDisjointPrefixIntervals S hS (maximalFusiblePrefixIntervals S k) := by
  have hsingle : ∀ p ∈ maximalFusiblePaths S k,
      let pi := pathToPrefixInterval S p
      1 ≤ pi.width ∧
      IsSelfDisjointPrefixInterval S hS pi ∧
      (∑ i : Fin (p.length - 1),
          (dbgEdges S k).count (p[i.1]'(by omega), p[i.1 + 1]'(by omega))) =
        (p.length - 1) * (pi.rb - pi.lb + 1) := by
    intro p hp
    have hmax := (isEndpointMaximalFusiblePath_iff S k p).mp
      ((mem_maximalFusiblePaths_iff hS hk1 hkn).mp hp)
    have hfp := hmax.1
    have hfp' := (isFusiblePath_iff S k p).mp hfp
    have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlastD : p.getLastD [] = p[p.length - 1]'(by omega) := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hp_ne, Option.getD_some,
        List.getLast_eq_getElem]
    let pi := pathToPrefixInterval S p
    have hpi_w : pi.width = p.length - 1 := by simp only [pi, pathToPrefixInterval_eq]
    have hpi_lb : pi.lb = rtLb S (p[p.length - 1]'(by omega)) := by
      simp only [pi, pathToPrefixInterval_eq, hlastD]
    have hpi_rb : pi.rb = rtRb S (p[p.length - 1]'(by omega)) := by
      simp only [pi, pathToPrefixInterval_eq, hlastD]
    have hlast_lvl : p[p.length - 1]'(by omega) ∈ rtLevel S k :=
      mem_rtLevel_of_mem_isFusiblePath hS hkn hfp (List.getElem_mem _)
    have hlastN := mem_rtNodes_of_mem_rtLevel hkn hlast_lvl
    have hpi_is : IsPrefixInterval S hS pi := by
      rw [isPrefixInterval_iff]
      refine ⟨by rw [hpi_lb, hpi_rb]; exact rtLb_le_rtRb hlastN,
        by
          have h := rtRb_lt_length_bwtMatrix hlastN
          rw [length_bwtMatrix hS.ne_nil] at h
          rwa [hpi_rb], ?_⟩
      intro x hx1 hx2 y₁ y₂ h1l h1r h2l h2r
      rw [hpi_w] at hx2
      by_cases hxm1 : x = -1
      · subst hxm1
        have hlen_last : (p[p.length - 1]'(by omega)).length = k :=
          length_of_mem_rtLevel hkn hlast_lvl
        have hy1_take :
            ((bwtMatrix S)[y₁.1]'(by rw [length_bwtMatrix hS.ne_nil]; exact y₁.2)).take k =
              p[p.length - 1]'(by omega) := by
          have h := (take_getElem_bwtMatrix_eq_iff hlastN
            (by rw [length_bwtMatrix hS.ne_nil]; exact y₁.2)).mpr
            ⟨by rwa [← hpi_lb], by rwa [← hpi_rb]⟩
          rwa [hlen_last] at h
        have hy2_take :
            ((bwtMatrix S)[y₂.1]'(by rw [length_bwtMatrix hS.ne_nil]; exact y₂.2)).take k =
              p[p.length - 1]'(by omega) := by
          have h := (take_getElem_bwtMatrix_eq_iff hlastN
            (by rw [length_bwtMatrix hS.ne_nil]; exact y₂.2)).mpr
            ⟨by rwa [← hpi_lb], by rwa [← hpi_rb]⟩
          rwa [hlen_last] at h
        have hhead_eq :
            ((bwtMatrix S)[y₁.1]'(by rw [length_bwtMatrix hS.ne_nil]; exact y₁.2)).head? =
            ((bwtMatrix S)[y₂.1]'(by rw [length_bwtMatrix hS.ne_nil]; exact y₂.2)).head? := by
          have hh1 := congrArg (·.head?) hy1_take
          have hh2 := congrArg (·.head?) hy2_take
          simp only [List.head?_take, show k ≠ 0 by omega, ↓reduceIte] at hh1 hh2
          exact hh1.trans hh2.symm
        exact Option.some.inj ((bwtLast_lfIter_neg_one_eq_head? S hS y₁).trans
          (hhead_eq.trans (bwtLast_lfIter_neg_one_eq_head? S hS y₂).symm))
      · have hx0 : 0 ≤ x := by omega
        let m : ℕ := x.toNat
        have hm_eq : (m : ℤ) = x := Int.toNat_of_nonneg hx0
        have hm_lt : m < p.length - 1 := by omega
        rw [← hm_eq]
        have h1_in := (prefixIntervalCol_pathToPrefixInterval hS hk1 hkn hfp (by omega)
          (lfIter S hS (m : ℤ) y₁)).mp (mem_prefixIntervalCol_iff.mpr ⟨y₁, h1l, h1r, rfl⟩)
        have h2_in := (prefixIntervalCol_pathToPrefixInterval hS hk1 hkn hfp (by omega)
          (lfIter S hS (m : ℤ) y₂)).mp (mem_prefixIntervalCol_iff.mpr ⟨y₂, h2l, h2r, rfl⟩)
        have hfus_m := hfp'.2.2 (p.length - 1 - (m + 1)) (by omega)
        have hidx : p.length - 1 - (m + 1) + 1 = p.length - 1 - m := by omega
        simp only [hidx] at hfus_m
        exact (fusibleEdge_bwt_props hS hk1 hkn hfus_m).2.2.2.2.1 _ _
          h1_in.1 h1_in.2 h2_in.1 h2_in.2
    have hself : IsSelfDisjointPrefixInterval S hS pi := by
      rw [isSelfDisjointPrefixInterval_iff]
      refine ⟨hpi_is, fun x₁ hx₁ x₂ hx₂ hne => Finset.disjoint_left.mpr fun q hq1 hq2 => ?_⟩
      have hx1' : x₁ < p.length := by omega
      have hx2' : x₂ < p.length := by omega
      have h1 := (prefixIntervalCol_pathToPrefixInterval hS hk1 hkn hfp hx1' q).mp hq1
      have h2 := (prefixIntervalCol_pathToPrefixInterval hS hk1 hkn hfp hx2' q).mp hq2
      have hu1 : p[p.length - 1 - x₁]'(by omega) ∈ rtLevel S k :=
        mem_rtLevel_of_mem_isFusiblePath hS hkn hfp (List.getElem_mem _)
      have hu2 : p[p.length - 1 - x₂]'(by omega) ∈ rtLevel S k :=
        mem_rtLevel_of_mem_isFusiblePath hS hkn hfp (List.getElem_mem _)
      have heq_u : p[p.length - 1 - x₁]'(by omega) = p[p.length - 1 - x₂]'(by omega) := by
        have hq_M : q.1 < (bwtMatrix S).length := by rw [length_bwtMatrix hS.ne_nil]; exact q.2
        have ht1 :=
          (take_getElem_bwtMatrix_eq_iff (mem_rtNodes_of_mem_rtLevel hkn hu1) hq_M).mpr h1
        have ht2 :=
          (take_getElem_bwtMatrix_eq_iff (mem_rtNodes_of_mem_rtLevel hkn hu2) hq_M).mpr h2
        rw [length_of_mem_rtLevel hkn hu1] at ht1
        rw [length_of_mem_rtLevel hkn hu2] at ht2
        exact ht1.symm.trans ht2
      have hidx_eq := (List.Nodup.getElem_inj_iff hfp'.2.1).mp heq_u
      omega
    have hsz_const : ∀ i (hi : i < p.length),
        rtSize S (p[i]'hi) = rtSize S (p[p.length - 1]'(by omega)) := by
      have hdesc : ∀ d (hd : d < p.length),
          rtSize S (p[p.length - 1 - d]'(by omega)) = rtSize S (p[p.length - 1]'(by omega)) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hf := hfp'.2.2 (p.length - 1 - (d + 1)) (by omega)
          have hidx : p.length - 1 - (d + 1) + 1 = p.length - 1 - d := by omega
          simp only [hidx] at hf
          rw [(fusibleEdge_bwt_props hS hk1 hkn hf).2.2.1, ih (by omega)]
      intro i hi
      simpa [show p.length - 1 - (p.length - 1 - i) = i by omega] using
        hdesc (p.length - 1 - i) (by omega)
    have hsum_edges : (∑ i : Fin (p.length - 1),
        (dbgEdges S k).count (p[i.1]'(by omega), p[i.1 + 1]'(by omega))) =
        (p.length - 1) * (pi.rb - pi.lb + 1) := by
      have hterm : ∀ i : Fin (p.length - 1),
          (dbgEdges S k).count (p[i.1]'(by omega), p[i.1 + 1]'(by omega)) =
            pi.rb - pi.lb + 1 := by
        intro i
        rw [(fusibleEdge_bwt_props hS hk1 hkn (hfp'.2.2 i.1 (by omega))).2.2.2.1,
          hsz_const (i.1 + 1) (by omega), rtSize_eq_rtRb_sub_rtLb_add_one hlastN, hpi_lb, hpi_rb]
      calc ∑ i : Fin (p.length - 1),
            (dbgEdges S k).count (p[i.1]'(by omega), p[i.1 + 1]'(by omega))
          = ∑ _i : Fin (p.length - 1), (pi.rb - pi.lb + 1) :=
            Finset.sum_congr rfl fun i _ => hterm i
        _ = (p.length - 1) * (pi.rb - pi.lb + 1) := by simp
    exact ⟨by rw [hpi_w]; have := hfp'.1; omega, hself, hsum_edges⟩
  have hdisj_paths : ∀ p₁ ∈ maximalFusiblePaths S k, ∀ p₂ ∈ maximalFusiblePaths S k, p₁ ≠ p₂ →
      Disjoint (prefixIntervalCells S hS (pathToPrefixInterval S p₁))
        (prefixIntervalCells S hS (pathToPrefixInterval S p₂)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hfp1 := ((isEndpointMaximalFusiblePath_iff S k p₁).mp
      ((mem_maximalFusiblePaths_iff hS hk1 hkn).mp hp₁)).1
    have hfp2 := ((isEndpointMaximalFusiblePath_iff S k p₂).mp
      ((mem_maximalFusiblePaths_iff hS hk1 hkn).mp hp₂)).1
    have hfp1' := (isFusiblePath_iff S k p₁).mp hfp1
    have hfp2' := (isFusiblePath_iff S k p₂).mp hfp2
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨y₁, x₁, h1l, h1r, hx₁, rfl⟩ := mem_prefixIntervalCells_iff.mp hq1
    obtain ⟨y₂, x₂, h2l, h2r, hx₂, heq⟩ := mem_prefixIntervalCells_iff.mp hq2
    have hw1 : (pathToPrefixInterval S p₁).width = p₁.length - 1 := by
      simp [pathToPrefixInterval_eq]
    have hw2 : (pathToPrefixInterval S p₂).width = p₂.length - 1 := by
      simp [pathToPrefixInterval_eq]
    have hx1' : x₁ < p₁.length := by omega
    have hx2' : x₂ < p₂.length := by omega
    have hq_in1 := (prefixIntervalCol_pathToPrefixInterval hS hk1 hkn hfp1 hx1'
      (lfIter S hS (x₁ : ℤ) y₁)).mp (mem_prefixIntervalCol_iff.mpr ⟨y₁, h1l, h1r, rfl⟩)
    have hq_in2 := (prefixIntervalCol_pathToPrefixInterval hS hk1 hkn hfp2 hx2'
      (lfIter S hS (x₁ : ℤ) y₁)).mp (mem_prefixIntervalCol_iff.mpr ⟨y₂, h2l, h2r, heq⟩)
    have hu1 : p₁[p₁.length - 1 - x₁]'(by omega) ∈ rtLevel S k :=
      mem_rtLevel_of_mem_isFusiblePath hS hkn hfp1 (List.getElem_mem _)
    have hu2 : p₂[p₂.length - 1 - x₂]'(by omega) ∈ rtLevel S k :=
      mem_rtLevel_of_mem_isFusiblePath hS hkn hfp2 (List.getElem_mem _)
    have hq_M : (lfIter S hS (x₁ : ℤ) y₁).1 < (bwtMatrix S).length := by
      rw [length_bwtMatrix hS.ne_nil]; exact (lfIter S hS (x₁ : ℤ) y₁).2
    have ht1 :=
      (take_getElem_bwtMatrix_eq_iff (mem_rtNodes_of_mem_rtLevel hkn hu1) hq_M).mpr hq_in1
    have ht2 :=
      (take_getElem_bwtMatrix_eq_iff (mem_rtNodes_of_mem_rtLevel hkn hu2) hq_M).mpr hq_in2
    rw [length_of_mem_rtLevel hkn hu1] at ht1
    rw [length_of_mem_rtLevel hkn hu2] at ht2
    have hmem2 : p₁[p₁.length - 1 - x₁]'(by omega) ∈ p₂ := by
      rw [ht1.symm.trans ht2]; exact List.getElem_mem _
    exact disjoint_of_mem_maximalFusiblePaths hS hk1 hkn hp₁ hp₂ hne _ (List.getElem_mem _) hmem2
  have hinj :
      Set.InjOn (pathToPrefixInterval S) (maximalFusiblePaths S k : Set (List (List α))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hdisj := hdisj_paths p₁ hp₁ p₂ hp₂ hne
    rw [heq] at hdisj
    have hpi2 := (isPrefixInterval_iff S hS _).mp
      ((isSelfDisjointPrefixInterval_iff S hS _).mp (hsingle p₂ hp₂).2.1).1
    let y₀ : Fin S.length := ⟨(pathToPrefixInterval S p₂).lb, by omega⟩
    have hy₀_mem : y₀ ∈ prefixIntervalCells S hS (pathToPrefixInterval S p₂) :=
      mem_prefixIntervalCells_iff.mpr ⟨y₀, 0, le_rfl, hpi2.1, Nat.zero_le _, by simp⟩
    exact Finset.disjoint_left.mp hdisj hy₀_mem hy₀_mem
  refine ⟨hsingle, hinj, (areDisjointPrefixIntervals_iff S hS _).mpr ⟨?_, ?_⟩⟩
  · intro pi hpi
    rw [maximalFusiblePrefixIntervals_eq] at hpi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hpi
    exact ((isSelfDisjointPrefixInterval_iff S hS _).mp (hsingle p hp).2.1).1
  · intro pi₁ hpi₁ pi₂ hpi₂ hne
    rw [Finset.mem_coe, maximalFusiblePrefixIntervals_eq] at hpi₁ hpi₂
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hpi₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hpi₂
    exact hdisj_paths p₁ hp₁ p₂ hp₂ fun h => hne (h ▸ rfl)

/-! ## Corollary 1 (`cor:erdbgedgecnttbwtlength`, `main.tex:1415-1431`) -/

/-- **Corollary 1 (`cor:erdbgedgecnttbwtlength`, `main.tex:1415-1431`)**:
for every `1 ≤ k ≤ |S|`, the tunneled BWT obtained by tunneling all prefix intervals corresponding
to maximal fusible paths in `G_k(S)` has exact size equal to `reducedEdgeCount S k` (the number
of edges in the edge-reduced de Bruijn graph `G̃_k(S)`). -/
theorem cor_erdbgedgecnttbwtlength {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ S.length) :
    let tbwt := tunnelBWT S hS (maximalFusiblePrefixIntervals S k)
    tbwt.bwtL.length = reducedEdgeCount S k ∧
    tbwt.dOut.length = reducedEdgeCount S k ∧
    tbwt.dIn.length = reducedEdgeCount S k := by
  classical
  dsimp only
  have hthm := thm_dbg_fps_bwt_pis hS hk1 hkn
  have hself : ∀ pi ∈ maximalFusiblePrefixIntervals S k, IsSelfDisjointPrefixInterval S hS pi := by
    intro pi hpi
    rw [maximalFusiblePrefixIntervals_eq] at hpi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hpi
    exact (hthm.1 p hp).2.1
  have hlen := length_tunnelBWT hself hthm.2.2
  have hsum_img : (∑ pi ∈ maximalFusiblePrefixIntervals S k, pi.width * (pi.rb - pi.lb)) =
      ∑ p ∈ maximalFusiblePaths S k,
        (p.length - 1) * ((pathToPrefixInterval S p).rb - (pathToPrefixInterval S p).lb) := by
    rw [maximalFusiblePrefixIntervals_eq, Finset.sum_image hthm.2.1]
    exact Finset.sum_congr rfl fun p _ => by simp [pathToPrefixInterval_eq]
  suffices hred : S.length -
      ∑ p ∈ maximalFusiblePaths S k,
        (p.length - 1) * ((pathToPrefixInterval S p).rb - (pathToPrefixInterval S p).lb) =
      reducedEdgeCount S k by
    rw [hlen.2.1, hlen.2.2.1, hlen.2.2.2, hsum_img, hred]
    exact ⟨rfl, rfl, rfl⟩
  by_cases hcard : (rtLevel S k).card < S.length
  · have hklt : k < S.length := by
      by_contra hge
      have hkeq : k = S.length := by omega
      subst hkeq
      have h1 := sum_rtSize_rtLevel hS le_rfl
      have h2 : ∑ u ∈ rtLevel S S.length, rtSize S u = (rtLevel S S.length).card := by
        calc ∑ u ∈ rtLevel S S.length, rtSize S u = ∑ _u ∈ rtLevel S S.length, 1 :=
              Finset.sum_congr rfl fun u hu => rtSize_eq_one_of_mem_rtLevel_length hS hu
          _ = (rtLevel S S.length).card := by simp
      omega
    have hred_eq : reducedEdgeCount S k =
        S.length - ∑ y ∈ (rtLevel S k).filter (fun y => ∃ x, (deBruijnGraph S k).IsFusibleEdge x y),
          (rtSize S y - 1) := by
      rw [lem_sumOfWeights hS hk1 hkn]
      have hsum_all := sum_rtSize_rtLevel hS hkn
      have hnw : ∀ y ∈ rtLevel S k,
          nodeWeight S y +
            (if ∃ x, (deBruijnGraph S k).IsFusibleEdge x y then rtSize S y - 1 else 0) =
            rtSize S y := by
        intro y hy
        have hy_pos := rtSize_pos (mem_rtNodes_of_mem_rtLevel hkn hy)
        by_cases hfus : ∃ x, (deBruijnGraph S k).IsFusibleEdge x y
        · obtain ⟨c, hc, huniq, hns⟩ := (lem_key_exists hS hk1 hklt hy).mpr hfus
          have hnw1 : nodeWeight S y = 1 := nodeWeight_eq_one_of_unique hc huniq hns
          simp only [hfus, ↓reduceIte, hnw1]; omega
        · have hnot : ¬ ∃ c ∈ weinerChars S y,
              HasUniqueWeinerLink S y ∧ ¬ rtHasSiblings S (weinerTarget S y c) := fun h =>
            hfus ((lem_key_exists hS hk1 hklt hy).mp h)
          have hnw_sz : nodeWeight S y = rtSize S y := nodeWeight_eq_rtSize_of_not hnot
          simp only [hfus, ↓reduceIte, hnw_sz, add_zero]
      have htot : (∑ y ∈ rtLevel S k, nodeWeight S y) +
          (∑ y ∈ (rtLevel S k).filter (fun y => ∃ x, (deBruijnGraph S k).IsFusibleEdge x y),
            (rtSize S y - 1)) = S.length := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← hsum_all]
        exact Finset.sum_congr rfl hnw
      omega
    let targetsOf : List (List α) → Finset (List α) := fun p => p.tail.toFinset
    have hpart_disj :
        (maximalFusiblePaths S k : Set (List (List α))).PairwiseDisjoint targetsOf := by
      intro p₁ hp₁ p₂ hp₂ hne
      refine Finset.disjoint_left.mpr fun y hy₁ hy₂ => ?_
      exact disjoint_of_mem_maximalFusiblePaths hS hk1 hkn hp₁ hp₂ hne y
        (List.mem_of_mem_tail (List.mem_toFinset.mp hy₁))
        (List.mem_of_mem_tail (List.mem_toFinset.mp hy₂))
    have hbiU_eq : (maximalFusiblePaths S k).biUnion targetsOf =
        (rtLevel S k).filter (fun y => ∃ x, (deBruijnGraph S k).IsFusibleEdge x y) := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_filter, targetsOf, List.mem_toFinset]
      constructor
      · rintro ⟨p, hp, hy_tail⟩
        have hfp := ((isEndpointMaximalFusiblePath_iff S k p).mp
          ((mem_maximalFusiblePaths_iff hS hk1 hkn).mp hp)).1
        have hfp' := (isFusiblePath_iff S k p).mp hfp
        have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hy_lvl := mem_rtLevel_of_mem_isFusiblePath hS hkn hfp (List.mem_of_mem_tail hy_tail)
        cases hp_c : p with
        | nil => exact absurd hp_c hp_ne
        | cons a rest =>
          rw [hp_c, List.tail_cons] at hy_tail
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy_tail
          have hf := hfp'.2.2 i
            (by rw [hp_c]; simp only [List.length_cons, add_lt_add_iff_right]; exact hi)
          refine ⟨hy_lvl, (a :: rest)[i]'(by simp; omega), ?_⟩
          simpa [hp_c] using hf
      · rintro ⟨_, x, hfus⟩
        obtain ⟨p, hp, i, hi, _, hpy⟩ :=
          exists_mem_maximalFusiblePaths_of_isFusibleEdge hS hk1 hkn hcard hfus
        refine ⟨p, hp, ?_⟩
        cases hp_c : p with
        | nil => simp [hp_c] at hi
        | cons a rest =>
          rw [List.tail_cons, ← hpy]
          have hmem : rest[i]'(by
              simp only [hp_c, List.length_cons, add_lt_add_iff_right] at hi; exact hi) ∈ rest :=
            List.getElem_mem _
          simp [hp_c, hmem]
    have hsum_eq : (∑ y ∈ (rtLevel S k).filter
        (fun y => ∃ x, (deBruijnGraph S k).IsFusibleEdge x y), (rtSize S y - 1)) =
        ∑ p ∈ maximalFusiblePaths S k,
          (p.length - 1) * ((pathToPrefixInterval S p).rb - (pathToPrefixInterval S p).lb) := by
      rw [← hbiU_eq, Finset.sum_biUnion hpart_disj]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hfp := ((isEndpointMaximalFusiblePath_iff S k p).mp
        ((mem_maximalFusiblePaths_iff hS hk1 hkn).mp hp)).1
      have hfp' := (isFusiblePath_iff S k p).mp hfp
      have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlastD : p.getLastD [] = p[p.length - 1]'(by omega) := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hp_ne, Option.getD_some,
          List.getLast_eq_getElem]
      have hlast_lvl : p[p.length - 1]'(by omega) ∈ rtLevel S k :=
        mem_rtLevel_of_mem_isFusiblePath hS hkn hfp (List.getElem_mem _)
      have hlastN := mem_rtNodes_of_mem_rtLevel hkn hlast_lvl
      have hsz_const : ∀ y ∈ p, rtSize S y = rtSize S (p[p.length - 1]'(by omega)) := by
        have hdesc : ∀ d (hd : d < p.length),
            rtSize S (p[p.length - 1 - d]'(by omega)) =
              rtSize S (p[p.length - 1]'(by omega)) := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hd
            have hf := hfp'.2.2 (p.length - 1 - (d + 1)) (by omega)
            have hidx : p.length - 1 - (d + 1) + 1 = p.length - 1 - d := by omega
            simp only [hidx] at hf
            rw [(fusibleEdge_bwt_props hS hk1 hkn hf).2.2.1, ih (by omega)]
        intro y hy
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        simpa [show p.length - 1 - (p.length - 1 - i) = i by omega] using
          hdesc (p.length - 1 - i) (by omega)
      have htail_nd : p.tail.Nodup := by
        cases hp_c : p with
        | nil => exact absurd hp_c hp_ne
        | cons a rest => rw [hp_c] at hfp'; exact (List.nodup_cons.mp hfp'.2.1).2
      have hcard_tail : (targetsOf p).card = p.length - 1 := by
        simp [targetsOf, List.toFinset_card_of_nodup htail_nd]
      have hrb_sub : rtSize S (p[p.length - 1]'(by omega)) - 1 =
          (pathToPrefixInterval S p).rb - (pathToPrefixInterval S p).lb := by
        rw [rtSize_eq_rtRb_sub_rtLb_add_one hlastN]
        simp only [pathToPrefixInterval_eq, hlastD, Nat.add_sub_cancel]
      calc ∑ y ∈ targetsOf p, (rtSize S y - 1)
          = ∑ _y ∈ targetsOf p,
              ((pathToPrefixInterval S p).rb - (pathToPrefixInterval S p).lb) :=
            Finset.sum_congr rfl fun y hy => by
              rw [hsz_const y (List.mem_of_mem_tail (List.mem_toFinset.mp hy)), hrb_sub]
        _ = (p.length - 1) * ((pathToPrefixInterval S p).rb - (pathToPrefixInterval S p).lb) := by
            simp [hcard_tail]
    rw [hred_eq, hsum_eq]
  · have hcard_eq : (rtLevel S k).card = S.length := by
      have := card_rtLevel_le_length hS hkn; omega
    have hempty : maximalFusiblePaths S k = ∅ := by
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
    have hred_n : reducedEdgeCount S k = S.length := by
      have hle := reducedEdgeCount_le_length hS hk1 hkn
      have hge := card_rtLevel_le_reducedEdgeCount hS hk1 hkn
      omega
    rw [hempty, Finset.sum_empty, Nat.sub_zero, hred_n]

end Papers.arxiv_1911_00044
