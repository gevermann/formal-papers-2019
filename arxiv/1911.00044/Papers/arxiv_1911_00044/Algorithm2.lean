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

public import Papers.arxiv_1911_00044.Algorithm2Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Correctness, Optimality, and Boundary Retention of Algorithm 2 (`arXiv:1911.00044`, Section 4)

This module proves the full loop invariant (`alg2RunUpToFrom_inv`), optimality
(`alg2Order_isOptimalOrder`), exact agreement with Algorithm 1 (`alg2Order_eq_alg1Order`),
node-boundary retention via the external buffer (`alg2RetainBounds_eq_of_lt`,
`alg2RetainBounds_eq_zero_of_eq`, `alg2RetainBounds_repaired_eq`), and the `O(m* log σ)`
interval/buffer bounds (`alg2Run_complexity`) for Algorithm 2 (`alg:edgemin-fm`).
-/

public section

namespace Papers.arxiv_1911_00044

open Cslib.Algorithms.Lean.BurrowsWheeler

variable {α : Type*} [LinearOrder α]

/-- Full loop invariant maintained by Algorithm 2 at the end of iteration `k`
(`0 ≤ k < |S|`, when `st.halted = false`). -/
structure Alg2Inv (S : List α) (mStarInit k : ℕ) (st : Alg2State α) : Prop where
  /-- Boundary bitvector invariant (`main.tex:998-1000`): `B` marks all nodes of level `k`. -/
  b_eq : ∀ p, st.B p = levelBoundBitvec S k p
  /-- Lexicographic `σ`-queue invariant (`main.tex:1031-1035`). -/
  q_eq : ∀ c, st.Q c = (rtSibLevelByChar S (k + 1) c).map fun u => (rtLb S u, rtRb S u)
  /-- Parent left-boundary pointer `last` is reset to `none` between iterations. -/
  last_none : st.last = none
  /-- `n_T = |RT_{k+1}(S)|`. -/
  nT_eq : st.nT = (rtLevel S (k + 1)).card
  /-- `m = m_k` (or `|S|` for `k = 0`). -/
  m_eq : if k = 0 then st.m = S.length else st.m = reducedEdgeCount S k
  /-- `fusible` sums `|z| - 1` over `fusibleNodes S k` (and is `0` for `k = 0`). -/
  fusible_eq : if k = 0 then st.fusible = 0 else
    st.fusible = ∑ z ∈ fusibleNodes S k, (rtSize S z - 1)
  /-- `F[p] = true` iff `p = rb(z)` for some `z ∈ RT_k(S)` with a unique Weiner link. -/
  f_eq : ∀ p, st.F p = true ↔
    k ≠ 0 ∧ ∃ z ∈ rtLevel S k, rtRb S z = p ∧ HasUniqueWeinerLink S z
  /-- `k*` and `m*` track the minimum edge count over `1, …, k` (starting from `mStarInit`),
  and `k*` is the smallest order achieving `m*`. -/
  best_eq : if k = 0 then st.kStar = 1 ∧ st.mStar = mStarInit else
    1 ≤ st.kStar ∧ st.kStar ≤ k ∧ st.mStar = reducedEdgeCount S st.kStar ∧
      (∀ j, 1 ≤ j → j ≤ k → st.mStar ≤ reducedEdgeCount S j) ∧
      (∀ j, 1 ≤ j → j < st.kStar → st.mStar < reducedEdgeCount S j)
  /-- Node counter never exceeds `m*` while non-halted. -/
  nT_le_mStar : st.nT ≤ st.mStar
  /-- External buffer is duplicate-free, marks only true positions of `B`, and is bounded by
  level `k` right boundaries. -/
  buf_nd : st.extBuf.Nodup
  /-- Every position in `extBuf` is currently marked `1` in `B`. -/
  buf_B : ∀ p ∈ st.extBuf, st.B p = true
  /-- Every position in `extBuf` is `rtRb S u + 1` for some `u ∈ RT_k(S)`. -/
  buf_sub : ∀ p ∈ st.extBuf, ∃ u ∈ rtLevel S k, rtRb S u + 1 = p
  /-- Exact boundary-retention invariant (`main.tex:1166-1169`): once `m* < mStarInit`,
  clearing `extBuf` recovers `levelBoundBitvec S st.kStar`; while `m* = mStarInit`, clearing
  `extBuf` recovers `levelBoundBitvec S 0`. -/
  retain_eq : ∀ p, alg2RetainBounds st p =
    if st.mStar < mStarInit then levelBoundBitvec S st.kStar p else levelBoundBitvec S 0 p
  /-- Exact generated-interval count matching the generated Weiner-link set of levels `1, …, k`. -/
  gen_exists : ∃ G : Finset (List α),
    st.generatedIntervals = G.card ∧
    st.nT = (rtLevel S 1).card + (G.filter fun v => rtHasRightSibling S v).card ∧
    (∀ v, v ∈ G ↔ ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ u ∈ rtLevel S j, rtHasSiblings S u ∧
      ∃ c ∈ weinerChars S u, v = weinerTarget S u c)
  /-- `termLevel` equals `k`. -/
  termLevel_eq : st.termLevel = k

/-- Initial state `alg2InitFrom S mStarInit` satisfies `Alg2Inv S mStarInit 0` whenever
`|S| ≤ mStarInit`. -/
theorem alg2InitFrom_inv {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length)
    {mStarInit : ℕ} (hm : S.length ≤ mStarInit) :
    Alg2Inv S mStarInit 0 (alg2InitFrom S mStarInit) := by
  have hQ0 : ∀ c, (alg2InitFrom S mStarInit).Q c =
      (rtSibLevelByChar S 1 c).map fun u => (rtLb S u, rtRb S u) := by
    have hfold : ∀ (l : List α) (q : α → List (ℕ × ℕ)), l.Nodup →
        ∀ c, (l.map fun a => (a, rtLb S [a], rtRb S [a])).foldl
          (fun (acc : α → List (ℕ × ℕ)) (e : α × ℕ × ℕ) =>
            Function.update acc e.1 [(e.2.1, e.2.2)]) q c =
          if c ∈ l then [(rtLb S [c], rtRb S [c])] else q c := by
      intro l
      induction l with
      | nil => intro q _ c; simp
      | cons a rest ih =>
        intro q hnd c
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.foldl_cons]
        rw [ih _ hnd.2 c]
        by_cases hcr : c ∈ rest
        · have hcons : c ∈ a :: rest := List.mem_cons_of_mem a hcr
          simp [hcr, hcons]
        · by_cases hca : c = a
          · subst hca; simp [hcr]
          · simp [hcr, hca]
    intro c
    rw [alg2InitFrom_Q, getIntervals_root hS, hfold _ _ (alphabetList_nodup S) c]
    by_cases hc : c ∈ alphabetList S
    · simp only [hc, ↓reduceIte]
      have hc_lvl : [c] ∈ rtLevel S 1 := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_alphabetList_iff.mp hc)
        refine mem_rtLevel_iff.mpr ⟨S.rotate i, rotate_mem_bwtMatrix hS i, ?_⟩
        have hpos : 0 < (S.rotate i).length := by rw [List.length_rotate]; exact hS.length_pos
        have h0 : (S.rotate i)[0]'hpos = S[i]'hi := by
          rw [List.getElem_rotate]; simp [Nat.mod_eq_of_lt hi]
        cases hr : S.rotate i with
        | nil => simp [hr] at hpos
        | cons a rest => simp only [hr, List.getElem_cons_zero] at h0; simp [h0]
      have hset : (rtLevel S 1).filter (fun u => rtHasSiblings S u ∧ u.head? = some c) = {[c]} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, _, hhd⟩
          have hlen := length_of_mem_rtLevel (by omega) hu
          cases u with
          | nil => simp at hlen
          | cons a rest =>
            simp only [List.length_cons] at hlen
            have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp only [List.head?_cons, Option.some.injEq] at hhd
            rw [hr, hhd]
        · rintro rfl
          exact ⟨hc_lvl, rtHasSiblings_of_mem_rtLevel_one hS h2 hc_lvl, rfl⟩
      rw [rtSibLevelByChar_eq, hset]; simp
    · simp only [hc, ↓reduceIte]
      have hset : (rtLevel S 1).filter (fun u => rtHasSiblings S u ∧ u.head? = some c) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hu _ hhd
        have hlen := length_of_mem_rtLevel (by omega) hu
        cases hu_eq : u with
        | nil => simp [hu_eq] at hlen
        | cons a rest =>
          simp only [hu_eq, List.head?_cons, Option.some.injEq] at hhd
          obtain ⟨r, hr, htake⟩ := mem_rtLevel_iff.mp hu
          have hc_r : c ∈ r := by
            have h1 : c ∈ r.take 1 := by rw [htake, hu_eq, hhd]; exact List.mem_cons_self
            exact List.mem_of_mem_take h1
          obtain ⟨i, _, hi⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr
          rw [← hi] at hc_r
          exact hc (mem_alphabetList_iff.mpr (List.mem_rotate.mp hc_r))
      rw [rtSibLevelByChar_eq, hset]; simp
  obtain ⟨hfB, hfF, hfnT, hfm, hfkS, hfmS, hffus, hflast, hfbuf, hfgen, _, hftl⟩ :=
    alg2InitFrom_fields S mStarInit
  exact
    { b_eq := fun p => by rw [hfB]; exact (levelBoundBitvec_zero hS p).symm
      q_eq := hQ0
      last_none := hflast
      nT_eq := hfnT.trans (length_alphabetList_eq_card_rtLevel_one hS)
      m_eq := by simp [hfm]
      fusible_eq := by simp [hffus]
      f_eq := fun p => by simp [hfF]
      best_eq := by simp [hfkS, hfmS]
      nT_le_mStar := by
        rw [hfnT, hfmS, length_alphabetList_eq_card_rtLevel_one hS]
        exact (card_rtLevel_le_length hS (by omega)).trans hm
      buf_nd := hfbuf.symm ▸ List.nodup_nil
      buf_B := fun _ h => by rw [hfbuf] at h; exact absurd h List.not_mem_nil
      buf_sub := fun _ h => by rw [hfbuf] at h; exact absurd h List.not_mem_nil
      retain_eq := fun p => by
        rw [alg2RetainBounds_eq, hfbuf, hfB, hfmS]
        simp only [List.not_mem_nil, ↓reduceIte, lt_irrefl]
        exact (levelBoundBitvec_zero hS p).symm
      gen_exists := ⟨∅, hfgen, by
        rw [hfnT, length_alphabetList_eq_card_rtLevel_one hS]; simp,
        fun v => by
          simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
          intro j hj1 hj0; omega⟩
      termLevel_eq := hftl }

/-- One iteration of Algorithm 2 preserves `Alg2Inv` if it does not halt, and otherwise satisfies
the halting postconditions (including `extBuf` retention and `generatedIntervals ≤ 4 * m*`). -/
theorem alg2Iter_step {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length)
    {mStarInit k : ℕ} (hm_lo : S.length ≤ mStarInit)
    (hk1 : 1 ≤ k) (hkn : k < S.length) {st : Alg2State α}
    (hinv : Alg2Inv S mStarInit (k - 1) st) (hnh0 : st.halted = false) :
    let st' := alg2Iter S k st
    (st'.halted = false → Alg2Inv S mStarInit k st') ∧
    (st'.halted = true →
      st'.kStar = st.kStar ∧ st'.mStar = st.mStar ∧ st'.termLevel = k ∧
      st'.mStar ≤ st'.nT ∧ st'.nT ≤ st'.mStar + 1 ∧
      (rtLevel S k).card ≤ st'.mStar ∧
      st'.nT ≤ (rtLevel S (k + 1)).card ∧
      st'.extBuf.length ≤ (rtLevel S k).card ∧
      (∀ p, alg2RetainBounds st' p =
        if st'.mStar < mStarInit then levelBoundBitvec S st'.kStar p
        else levelBoundBitvec S 0 p) ∧
      st'.generatedIntervals ≤ 4 * st'.mStar) := by
  have hk_eq : (k - 1) + 1 = k := by omega
  have hold_eq : (alphabetList S).flatMap st.Q =
      (rtSibLevel S k).map fun u => (rtLb S u, rtRb S u) := by
    have h1 : (alphabetList S).flatMap st.Q =
        ((alphabetList S).flatMap (rtSibLevelByChar S k)).map fun u => (rtLb S u, rtRb S u) := by
      rw [List.map_flatMap]
      congr 1; funext c; exact hk_eq ▸ hinv.q_eq c
    rw [h1, flatMap_rtSibLevelByChar hS hk1 (by omega)]
  have hsib_sub : ∀ u ∈ rtSibLevel S k, u ∈ rtLevel S k ∧ rtHasSiblings S u := fun u hu =>
    mem_rtSibLevel_iff.mp hu
  have hsib_nd : (rtSibLevel S k).Nodup := rtSibLevel_nodup S k
  have hsib_lt : (rtSibLevel S k).Pairwise (· < ·) := rtSibLevel_pairwise_lt S k
  have hsib_closed : ∀ u ∈ rtSibLevel S k, ∀ w ∈ rtLevel S k, rtHasSiblings S w → u < w →
      w ∈ rtSibLevel S k := fun _ _ w hw hs _ => mem_rtSibLevel_iff.mpr ⟨hw, hs⟩
  have hsib_toFinset : (rtSibLevel S k).toFinset =
      (rtLevel S k).filter (fun u => rtHasSiblings S u) := by
    ext u; simp [mem_rtSibLevel_iff]
  let st0 : Alg2State α := { st with m := st.m - st.fusible, fusible := 0 }
  have hlast0 : Alg2LastInv S st0 (rtSibLevel S k) := by
    cases h : rtSibLevel S k with
    | nil => rw [alg2LastInv_nil]; exact hinv.last_none
    | cons u rest =>
      rw [alg2LastInv_cons]
      left; refine ⟨hinv.last_none, ?_⟩
      have hu := hsib_sub u (h ▸ List.mem_cons_self)
      rw [rtIsLeftmostSibling_iff]
      intro w hw_ch
      have hw_lvl : w ∈ rtLevel S k := by
        have hm := (mem_rtChildren_iff.mp hw_ch).1
        rw [length_rtParent, length_of_mem_rtLevel (by omega) hu.1, hk_eq] at hm; exact hm
      have hw_par : rtParent w = rtParent u :=
        rtParent_of_mem_rtChildren (S := S)
          (by rw [length_rtParent, length_of_mem_rtLevel (by omega) hu.1]; omega) hw_ch
      have hw_sib : rtHasSiblings S w := by
        rw [rtHasSiblings_iff, hw_par]; exact (rtHasSiblings_iff S u).mp hu.2
      have hw_mem : w ∈ u :: rest := by rw [← h]; exact mem_rtSibLevel_iff.mpr ⟨hw_lvl, hw_sib⟩
      rcases List.mem_cons.mp hw_mem with rfl | hwr
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp (h ▸ hsib_lt)).1 w hwr)
  have hrev := alg2ReverseList_spec hS hk1 (by omega) st0 (rtSibLevel S k)
    hsib_sub hsib_lt hsib_closed (fun u _ => hinv.b_eq _) hinv.buf_nd hinv.buf_B hlast0
  let st1 := alg2Phase1 S st
  have hst1_eq :
      st1 = alg2ReverseList st0 ((rtSibLevel S k).map fun u => (rtLb S u, rtRb S u)) := by
    rw [show st1 = alg2Phase1 S st from rfl, alg2Phase1_eq, hold_eq]
  rw [← hst1_eq] at hrev
  have hB1 : ∀ p, st1.B p = levelBoundBitvec S k p := by
    intro p
    apply Bool.eq_iff_iff.mpr
    rw [hrev.2.2.2.2.2.2.2.2.2.2.2.1 p,
      show st0.B p = levelBoundBitvec S (k - 1) p from hinv.b_eq p,
      ← hk_eq, levelBoundBitvec_succ_iff hS (by omega)]
    constructor
    · rintro (h | ⟨u, hu, _, hrb⟩)
      · exact Or.inl h
      · have hu' : u ∈ rtSibLevel S k := hk_eq ▸ hu
        exact Or.inr ⟨u, hk_eq.symm ▸ (hsib_sub u hu').1, (hsib_sub u hu').2, hrb⟩
    · rintro (h | ⟨u, hu, hsib, hrb⟩)
      · exact Or.inl h
      · by_cases hrs : rtHasRightSibling S u
        · exact Or.inr ⟨u, mem_rtSibLevel_iff.mpr ⟨hk_eq ▸ hu, hsib⟩, hrs, hrb⟩
        · left
          have hrm := not_not.mp
            ((rtHasRightSibling_iff_not_rightmost (S := S) (v := u)).not.mp hrs)
          rw [← hrb]; exact (levelBoundBitvec_rightmost_iff hS (by omega) hu).mp hrm
  have hbuf1_sub : ∀ p ∈ st1.extBuf, ∃ u ∈ rtLevel S k, rtRb S u + 1 = p := by
    intro p hp
    rcases (hrev.2.2.2.2.2.2.2.2.2.2.2.2.1 p).mp hp with hp0 | ⟨u, hu, _, hrb⟩
    · obtain ⟨z, hz, hrb⟩ := hinv.buf_sub p hp0
      have hne := rtChildren_nonempty (by omega) hz
      let u := (rtChildren S z).max' hne
      have hu_ch : u ∈ rtChildren S z := Finset.max'_mem _ hne
      have hz_len : z.length = k - 1 := length_of_mem_rtLevel (by omega) hz
      have hu_lvl : u ∈ rtLevel S k := by
        have hm := (mem_rtChildren_iff.mp hu_ch).1
        rw [hz_len, hk_eq] at hm; exact hm
      have hu_par : rtParent u = z := rtParent_of_mem_rtChildren (by omega) hu_ch
      have hu_rm : rtIsRightmostSibling S u := by
        rw [rtIsRightmostSibling_iff, hu_par]; exact fun w hw => Finset.le_max' _ w hw
      have hu_rb : rtRb S u = rtRb S z := by
        rw [← hu_par]
        exact (rtIsRightmostSibling_iff_rtRb_eq (by omega) (hk_eq.symm ▸ hu_lvl)).mp hu_rm
      exact ⟨u, hu_lvl, by rw [hu_rb]; exact hrb⟩
    · exact ⟨u, (hsib_sub u hu).1, hrb⟩
  have hbuf1_len : st1.extBuf.length ≤ (rtLevel S k).card := by
    rw [← List.toFinset_card_of_nodup hrev.2.2.2.2.2.2.2.2.2.1]
    have hsub : st1.extBuf.toFinset ⊆ (rtLevel S k).image (fun u => rtRb S u + 1) := by
      intro p hp
      obtain ⟨u, hu, hrb⟩ := hbuf1_sub p (List.mem_toFinset.mp hp)
      exact Finset.mem_image.mpr ⟨u, hu, hrb⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- Mirror Phase 1 against `alg1Phase1_spec`!
  obtain ⟨G0, hG0_cnt, hnT0_m1, hG0⟩ := hinv.gen_exists
  have hF_implies_nrs : ∀ u ∈ rtSibLevel S k, st.F (rtRb S u) = true → ¬ rtHasRightSibling S u := by
    intro u hu hfu
    obtain ⟨_, z, hz, hrb, _⟩ := (hinv.f_eq (rtRb S u)).mp hfu
    have ⟨_, hrm⟩ := (rtRb_eq_prev_level_iff hk1 (by omega) (hsib_sub u hu).1 hz).mp hrb.symm
    exact (rtHasRightSibling_iff_not_rightmost (S := S) (v := u)).not.mpr (not_not.mpr hrm)
  let a1 : Alg1State α :=
    { nT := st.nT, m := st.m, kStar := st.kStar,
      mStar := if k - 1 = 0 then S.length else st.mStar,
      fusible := st.fusible, F := st.F, Q := rtSibLevel S k, generated := G0,
      steps := 0, halted := false, termLevel := k - 1 }
  have ha1_inv : Alg1Inv S (k - 1) a1 :=
    { q_nodup := hsib_nd
      q_mem := fun u => by simp [a1, mem_rtSibLevel_iff, hk_eq]
      nT_eq := hinv.nT_eq
      m_eq := hinv.m_eq
      fusible_eq := hinv.fusible_eq
      f_eq := hinv.f_eq
      best_eq := by
        dsimp only [a1]
        by_cases hk0 : k - 1 = 0
        · have hb := hinv.best_eq
          simp only [hk0, ↓reduceIte] at hb ⊢
          exact ⟨hb.1, trivial⟩
        · have hb := hinv.best_eq
          simp only [hk0, ↓reduceIte] at hb ⊢
          exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
      nT_le_mStar := by
        by_cases hk0 : k - 1 = 0
        · simp only [a1, hk0, ↓reduceIte, hinv.nT_eq]
          exact card_rtLevel_le_length hS (by omega)
        · simp only [a1, hk0, ↓reduceIte]; exact hinv.nT_le_mStar
      gen_eq := hG0
      nT_eq_sigma_add_m1 := hnT0_m1
      steps_le := Nat.zero_le _
      termLevel_eq := rfl }
  have ha1_p1 := alg1Phase1_spec hS hk1 hkn ha1_inv
  have ha1_rev := alg1ReverseLoop_spec (by omega)
    { a1 with m := a1.m - a1.fusible, fusible := 0 } a1.Q hsib_nd (fun u hu => (hsib_sub u hu).1)
  have hst1_m : st1.m =
      (∑ u ∈ (rtLevel S k).filter (fun u => ¬ rtHasSiblings S u), nodeWeight S u) +
      (∑ u ∈ (rtLevel S k).filter (fun u => rtHasSiblings S u), rtSize S u) := by
    have h1 := ha1_p1.2.2.2.2.2.2.2.2.2.1
    have h2' := ha1_rev.2.2.2.2.2.2.2.2.2.1
    rw [alg1Phase1_eq] at h1
    have hfilt : (rtSibLevel S k).toFinset.filter
        (fun u => ¬ rtHasRightSibling S u ∧ st0.F (rtRb S u) = true) =
        (rtSibLevel S k).toFinset.filter (fun u => st.F (rtRb S u) = true) := by
      ext u; simp only [Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun ⟨hu, _, hf⟩ => ⟨hu, hf⟩, fun ⟨hu, hf⟩ => ⟨hu, hF_implies_nrs u hu hf, hf⟩⟩
    rw [hrev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfilt]
    simpa [a1, st0] using h2'.symm.trans h1
  have hst1_F : ∀ p, st1.F p = true ↔
      ∃ u ∈ rtLevel S k, ¬ rtHasSiblings S u ∧ rtRb S u = p ∧ HasUniqueWeinerLink S u := by
    intro p
    have h1 := ha1_p1.2.2.2.2.2.2.2.2.2.2 p
    have h2' := ha1_rev.2.2.2.2.2.2.2.2.2.2 p
    have hsame : st1.F p = (alg1Phase1 S a1).F p := by
      rw [hrev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p, alg1Phase1_eq, h2']
      by_cases hex1 : ∃ u ∈ rtSibLevel S k, ¬ rtHasRightSibling S u ∧ rtRb S u = p
      · have ⟨u, hu, _, hrb⟩ := hex1
        have hex2 : ∃ u ∈ a1.Q, rtRb S u = p := ⟨u, hu, hrb⟩
        simp [hex1, hex2]
      · simp only [hex1, ↓reduceIte]
        by_cases hex2 : ∃ u ∈ a1.Q, rtRb S u = p
        · simp only [hex2, ↓reduceIte]
          obtain ⟨u, hu, hrb⟩ := hex2
          have hff : st.F p = false := Bool.eq_false_iff.mpr fun hf =>
            hex1 ⟨u, hu, hF_implies_nrs u hu (hrb ▸ hf), hrb⟩
          exact hff
        · simp [hex2, st0, a1]
    rw [hsame]; exact h1
  -- Now run Phase 2 (`alg2ProcessList_spec`)!
  have hgen_fresh : ∀ u ∈ rtSibLevel S k, ∀ c ∈ weinerChars S u, weinerTarget S u c ∉ G0 := by
    intro u hu c _ hmem
    obtain ⟨j, hj1, hjk, w, hw, _, d, _, hveq⟩ := (hG0 _).mp hmem
    have hu_len : u.length = k := length_of_mem_rtLevel (by omega) (hsib_sub u hu).1
    have hw_len : w.length = j := length_of_mem_rtLevel (by omega) hw
    have h1 : (weinerTarget S u c).length = k + 1 := by
      rw [weinerTarget_of_lt (by omega), List.length_cons, hu_len]
    have h2' : (weinerTarget S w d).length = j + 1 := by
      rw [weinerTarget_of_lt (by omega), List.length_cons, hw_len]
    have hlen_eq := congrArg List.length hveq
    omega
  have hm_ge : ∑ u ∈ (rtSibLevel S k).toFinset.filter (fun u => ∃ c ∈ weinerChars S u,
      HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)),
      (rtSize S u - 1) ≤ st1.m := by
    rw [hst1_m]
    have hle : ∑ u ∈ (rtSibLevel S k).toFinset.filter (fun u => ∃ c ∈ weinerChars S u,
        HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)),
        (rtSize S u - 1) ≤ ∑ u ∈ (rtSibLevel S k).toFinset, rtSize S u := by
      calc _ ≤ ∑ u ∈ (rtSibLevel S k).toFinset.filter (fun u => ∃ c ∈ weinerChars S u,
              HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)),
              rtSize S u := Finset.sum_le_sum fun u _ => Nat.sub_le _ _
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [hsib_toFinset] at hle ⊢; omega
  let st1_empty : Alg2State α := { st1 with Q := fun _ => [] }
  obtain ⟨G2, hpq⟩ := alg2ProcessList_spec hS hkn st1_empty G0 (rtSibLevel S k) hsib_nd
    (fun u hu => (hsib_sub u hu).1) hB1 hgen_fresh
    (hrev.2.2.2.2.2.1.trans hG0_cnt) (hrev.2.2.2.2.2.2.1.trans hnh0)
    (by rw [hrev.1, hrev.2.2.1]; exact hinv.nT_le_mStar)
    (by rw [hrev.1]; exact hnT0_m1) hm_ge
  let st2 := alg2ProcessList S st1_empty ((rtSibLevel S k).map fun u => (rtLb S u, rtRb S u))
  have hretain_st2 : ∀ p, alg2RetainBounds st2 p =
      if st2.mStar < mStarInit then levelBoundBitvec S st2.kStar p else levelBoundBitvec S 0 p := by
    intro p
    have h1 : alg2RetainBounds st2 p = alg2RetainBounds st1 p := by
      rw [alg2RetainBounds_eq, alg2RetainBounds_eq, hpq.1, hpq.2.2.2.2.1]
    have h0 : alg2RetainBounds st0 p = alg2RetainBounds st p := by
      rw [alg2RetainBounds_eq, alg2RetainBounds_eq]
    rw [h1, hrev.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p, h0, hpq.2.1, hrev.2.1, hpq.2.2.1, hrev.2.2.1]
    exact hinv.retain_eq p
  have hst2_def : alg2ProcessList S { alg2Phase1 S st with Q := fun _ => [] }
      ((alphabetList S).flatMap st.Q) = st2 := by
    rw [hold_eq]
  by_cases hhalt2 : st2.halted = true
  · rw [alg2Iter_of_halted S k st (hst2_def.symm ▸ hhalt2), hst2_def]
    change ({ st2 with termLevel := k }.halted = false → _) ∧
      ({ st2 with termLevel := k }.halted = true → _)
    constructor
    · intro h; simp [hhalt2] at h
    · intro _
      obtain ⟨hh1, hh2⟩ := hpq.2.2.2.2.2.2.2.2.2.2.2 hhalt2
      have hcard_le : (rtLevel S k).card ≤ st2.mStar := by
        rw [hpq.2.2.1, hrev.2.2.1, ← hk_eq, ← hinv.nT_eq]; exact hinv.nT_le_mStar
      have hnT_le_lvl : st2.nT ≤ (rtLevel S (k + 1)).card := by
        rw [hpq.2.2.2.2.2.2.2.2.2.1]
        have hsub : G2.filter (fun v => rtHasRightSibling S v) ⊆
            G0.filter (fun v => rtHasRightSibling S v) ∪
            (rtLevel S (k + 1)).filter (fun v => rtHasRightSibling S v) := by
          intro v hv
          rw [Finset.mem_filter] at hv
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases hpq.2.2.2.2.2.2.2.1 v hv.1 with h0 | ⟨u, hu, c, hc, rfl⟩
          · exact Or.inl ⟨h0, hv.2⟩
          · right
            have hu_len : u.length = k := length_of_mem_rtLevel (by omega) (hsib_sub u hu).1
            have hvN := (mem_weinerChars_iff.mp hc).2
            have hv_len : (weinerTarget S u c).length = k + 1 := by
              rw [weinerTarget_of_lt (by omega), List.length_cons, hu_len]
            exact ⟨hv_len ▸ mem_rtLevel_of_mem_rtNodes hvN, hv.2⟩
        have h1 := Finset.card_le_card hsub
        have h2' := Finset.card_union_le
          (G0.filter (fun v => rtHasRightSibling S v))
          ((rtLevel S (k + 1)).filter (fun v => rtHasRightSibling S v))
        have hcard_succ := card_rtLevel_succ_eq_add_hasRightSibling (S := S) hkn
        rw [hinv.nT_eq, hk_eq] at hnT0_m1
        omega
      have hgen_bound : st2.generatedIntervals ≤ 4 * st2.mStar := by
        rw [hpq.2.2.2.2.2.2.2.2.1]
        refine card_weinerGenerated_le_four_mul hS h2 hkn hcard_le ?_ ?_ ?_
        · intro v hv
          rcases hpq.2.2.2.2.2.2.2.1 v hv with h0 | ⟨u, hu, c, hc, rfl⟩
          · obtain ⟨j, hj1, hjk, u, hu, hs, c, hc, rfl⟩ := (hG0 v).mp h0
            exact ⟨j, hj1, by omega, u, hu, hs, c, hc, rfl⟩
          · exact ⟨k, hk1, le_rfl, u, (hsib_sub u hu).1, (hsib_sub u hu).2, c, hc, rfl⟩
        · intro j hj2 hjk v hv hsib
          apply hpq.2.2.2.2.2.2.1
          have hjeq : (j - 1) + 1 = j := by omega
          obtain ⟨u, hu, c, hc, hveq⟩ :=
            exists_incoming_weinerLink hS (by omega : 1 ≤ j - 1) (by omega) (hjeq.symm ▸ hv)
          have hu_len : u.length = j - 1 := length_of_mem_rtLevel (by omega) hu
          have hcy : c :: u ∈ rtLevel S ((j - 1) + 1) := by
            rw [weinerTarget_of_lt (by omega)] at hveq; exact hveq ▸ (hjeq.symm ▸ hv)
          have hu_sib : rtHasSiblings S u := by
            rw [weinerTarget_of_lt (by omega)] at hveq
            exact rtHasSiblings_of_weinerTarget (by omega) (by omega) hu hcy (hveq ▸ hsib)
          exact (hG0 v).mpr ⟨j - 1, by omega, by omega, u, hu, hu_sib, c, hc, hveq⟩
        · rw [← hpq.2.2.2.2.2.2.2.2.2.1]; exact hh2
      refine ⟨hpq.2.1.trans hrev.2.1, hpq.2.2.1.trans hrev.2.2.1, rfl, hh1, hh2, hcard_le,
        hnT_le_lvl, hpq.2.2.2.2.1 ▸ hbuf1_len, fun p => ?_, hgen_bound⟩
      rw [alg2RetainBounds_eq]; dsimp only; rw [← alg2RetainBounds_eq]; exact hretain_st2 p
  · have hnh2 : st2.halted = false := Bool.eq_false_iff.mpr hhalt2
    obtain ⟨r_nT, r_m, r_fus, r_F, r_G, r_Q⟩ := hpq.2.2.2.2.2.2.2.2.2.2.1 hnh2
    have hm_eq_k : st2.m = reducedEdgeCount S k := by
      rw [r_m, show st1_empty.m = st1.m from rfl, hst1_m, lem_sumOfWeights hS hk1 (by omega)]
      have hsplit : ∑ u ∈ rtLevel S k, nodeWeight S u =
          (∑ u ∈ (rtLevel S k).filter (fun u => ¬ rtHasSiblings S u), nodeWeight S u) +
          (∑ u ∈ (rtLevel S k).filter (fun u => rtHasSiblings S u), nodeWeight S u) := by
        rw [add_comm, Finset.sum_filter_add_sum_filter_not]
      rw [hsplit, hsib_toFinset]
      have hsub_sib :
          (∑ u ∈ (rtLevel S k).filter (fun u => rtHasSiblings S u), nodeWeight S u) +
          (∑ u ∈ ((rtLevel S k).filter (fun u => rtHasSiblings S u)).filter
              (fun u => ∃ c ∈ weinerChars S u,
                HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)),
              (rtSize S u - 1)) =
          ∑ u ∈ (rtLevel S k).filter (fun u => rtHasSiblings S u), rtSize S u := by
        conv_lhs => rhs; rw [Finset.sum_filter]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu_lvl := (Finset.mem_filter.mp hu).1
        have hsz_pos := rtSize_pos (mem_rtNodes_of_mem_rtLevel (by omega) hu_lvl)
        by_cases hcond : ∃ c ∈ weinerChars S u,
            HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)
        · obtain ⟨c, hc, h1, h2'⟩ := hcond
          have hex : ∃ c ∈ weinerChars S u,
              HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c) := ⟨c, hc, h1, h2'⟩
          simp only [hex, ↓reduceIte, nodeWeight_eq_one_of_unique hc h1 h2']; omega
        · simp only [hcond, ↓reduceIte, nodeWeight_eq_rtSize_of_not hcond, Nat.add_zero]
      omega
    have hQ_eq_k : ∀ d, st2.Q d =
        (rtSibLevelByChar S (k + 1) d).map fun v => (rtLb S v, rtRb S v) := by
      intro d
      rw [r_Q d]
      simp only [st1_empty, List.nil_append]
      let L1 : List (List α) :=
        ((rtSibLevel S k).filter fun u =>
          decide (d ∈ weinerChars S u ∧ rtHasSiblings S (weinerTarget S u d))).map
          fun u => weinerTarget S u d
      have hmap_eq : ((rtSibLevel S k).filter fun u =>
          decide (d ∈ weinerChars S u ∧ rtHasSiblings S (weinerTarget S u d))).map
            (fun u => (rtLb S (weinerTarget S u d), rtRb S (weinerTarget S u d))) =
          L1.map fun v => (rtLb S v, rtRb S v) := by
        simp [L1, List.map_map, Function.comp_def]
      rw [hmap_eq]; congr 1
      have hL1_lt : L1.Pairwise (· < ·) := by
        refine List.Pairwise.map _ ?_ (List.Pairwise.and_mem.mp (hsib_lt.filter _))
        rintro u₁ u₂ ⟨hu₁, hu₂, hlt⟩
        have h1_len : u₁.length = k :=
          length_of_mem_rtLevel (by omega) (hsib_sub u₁ (List.mem_filter.mp hu₁).1).1
        have h2_len : u₂.length = k :=
          length_of_mem_rtLevel (by omega) (hsib_sub u₂ (List.mem_filter.mp hu₂).1).1
        rw [weinerTarget_of_lt (by omega), weinerTarget_of_lt (by omega)]
        exact List.Lex.cons hlt
      have hL1_nd : L1.Nodup := hL1_lt.imp ne_of_lt
      rw [rtSibLevelByChar_eq]
      apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (hL1_lt.imp le_of_lt)
        (Finset.pairwise_sort _ (· ≤ ·))
      rw [List.perm_ext_iff_of_nodup hL1_nd (Finset.sort_nodup _ (· ≤ ·))]
      intro v
      simp only [L1, List.mem_map, List.mem_filter, decide_eq_true_eq,
        Finset.mem_sort, Finset.mem_filter]
      constructor
      · rintro ⟨u, ⟨hu, hd, hsib⟩, rfl⟩
        have hu_lvl := (hsib_sub u hu).1
        have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu_lvl
        have hvN := (mem_weinerChars_iff.mp hd).2
        have hwt : weinerTarget S u d = d :: u := weinerTarget_of_lt (by omega) d
        have hv_len : (weinerTarget S u d).length = k + 1 := by rw [hwt, List.length_cons, hu_len]
        exact ⟨hv_len ▸ mem_rtLevel_of_mem_rtNodes hvN, hsib, by rw [hwt]; rfl⟩
      · rintro ⟨hv_lvl, hv_sib, hhd⟩
        obtain ⟨u, hu_lvl, c, hc, hveq⟩ := exists_incoming_weinerLink hS hk1 hkn hv_lvl
        have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu_lvl
        have hwt : weinerTarget S u c = c :: u := weinerTarget_of_lt (by omega) c
        have hcd : c = d := by
          rw [hveq, hwt, List.head?_cons, Option.some.injEq] at hhd; exact hhd
        subst hcd
        have hcy : c :: u ∈ rtLevel S (k + 1) := by rw [← hwt, ← hveq]; exact hv_lvl
        have hu_sib : rtHasSiblings S u :=
          rtHasSiblings_of_weinerTarget hk1 hkn hu_lvl hcy (by rw [← hwt, ← hveq]; exact hv_sib)
        exact ⟨u, ⟨mem_rtSibLevel_iff.mpr ⟨hu_lvl, hu_sib⟩, hc, hveq ▸ hv_sib⟩, hveq.symm⟩
    have hG2_eq : ∀ v, v ∈ G2 ↔
        ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ u ∈ rtLevel S j, rtHasSiblings S u ∧
          ∃ c ∈ weinerChars S u, v = weinerTarget S u c := by
      intro v; rw [r_G v, hG0 v]
      constructor
      · rintro (⟨j, hj1, hjk, u, hu, hs, c, hc, hveq⟩ | ⟨u, hu, c, hc, hveq⟩)
        · exact ⟨j, hj1, by omega, u, hu, hs, c, hc, hveq⟩
        · exact ⟨k, hk1, le_rfl, u, (hsib_sub u hu).1, (hsib_sub u hu).2, c, hc, hveq⟩
      · rintro ⟨j, hj1, hjk, u, hu, hs, c, hc, hveq⟩
        rcases eq_or_lt_of_le hjk with rfl | hlt
        · exact Or.inr ⟨u, mem_rtSibLevel_iff.mpr ⟨hu, hs⟩, c, hc, hveq⟩
        · exact Or.inl ⟨j, hj1, by omega, u, hu, hs, c, hc, hveq⟩
    have hnT_eq_k : st2.nT = (rtLevel S (k + 1)).card := by
      rw [hpq.2.2.2.2.2.2.2.2.2.1]
      have hsplit_m1 : G2.filter (fun v => rtHasRightSibling S v) =
          G0.filter (fun v => rtHasRightSibling S v) ∪
          (rtLevel S (k + 1)).filter (fun v => rtHasRightSibling S v) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_union, hG2_eq v, hG0 v]
        constructor
        · rintro ⟨⟨j, hj1, hjk, u, hu, hs, c, hc, rfl⟩, hrs⟩
          rcases eq_or_lt_of_le hjk with hjeq | hlt
          · right
            have hu_k : u ∈ rtLevel S k := hjeq ▸ hu
            have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu_k
            have hvN := (mem_weinerChars_iff.mp hc).2
            have hv_len : (weinerTarget S u c).length = k + 1 := by
              rw [weinerTarget_of_lt (by omega), List.length_cons, hu_len]
            exact ⟨hv_len ▸ mem_rtLevel_of_mem_rtNodes hvN, hrs⟩
          · left; exact ⟨⟨j, hj1, by omega, u, hu, hs, c, hc, rfl⟩, hrs⟩
        · rintro (⟨⟨j, hj1, hjk, u, hu, hs, c, hc, rfl⟩, hrs⟩ | ⟨hv_lvl, hrs⟩)
          · exact ⟨⟨j, hj1, by omega, u, hu, hs, c, hc, rfl⟩, hrs⟩
          · obtain ⟨u, hu, c, hc, hveq⟩ := exists_incoming_weinerLink hS hk1 hkn hv_lvl
            have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu
            have hv_sib : rtHasSiblings S v := by
              obtain ⟨w, hw, hlt⟩ := (rtHasRightSibling_iff S v).mp hrs
              have hv_ch := mem_rtChildren_rtParent (by omega) hv_lvl
              have hsub : ({v, w} : Finset (List α)) ⊆ rtChildren S (rtParent v) := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              exact (rtHasSiblings_iff S v).mpr
                (by calc 1 < 2 := by omega
                      _ = ({v, w} : Finset (List α)).card := (Finset.card_pair hlt.ne).symm
                      _ ≤ _ := Finset.card_le_card hsub)
            have hcy : c :: u ∈ rtLevel S (k + 1) := by
              rw [weinerTarget_of_lt (by omega)] at hveq; exact hveq ▸ hv_lvl
            have hu_sib : rtHasSiblings S u := by
              rw [weinerTarget_of_lt (by omega)] at hveq
              exact rtHasSiblings_of_weinerTarget hk1 hkn hu hcy (hveq ▸ hv_sib)
            exact ⟨⟨k, hk1, le_rfl, u, hu, hu_sib, c, hc, hveq⟩, hrs⟩
      have hdisj_m1 : Disjoint (G0.filter fun v => rtHasRightSibling S v)
          ((rtLevel S (k + 1)).filter fun v => rtHasRightSibling S v) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        obtain ⟨j, _, hjk, u, hu, _, c, _, rfl⟩ := (hG0 v).mp (Finset.mem_filter.mp hv1).1
        have hu_len : u.length = j := length_of_mem_rtLevel (by omega) hu
        have hl1 : (weinerTarget S u c).length = j + 1 := by
          rw [weinerTarget_of_lt (by omega), List.length_cons, hu_len]
        have hl2 : (weinerTarget S u c).length = k + 1 :=
          length_of_mem_rtLevel (by omega) (Finset.mem_filter.mp hv2).1
        omega
      rw [hsplit_m1, Finset.card_union_of_disjoint hdisj_m1, ← Nat.add_assoc,
        ← hnT0_m1, hinv.nT_eq, hk_eq, card_rtLevel_succ_eq_add_hasRightSibling hkn]
    have hfus_eq_k : st2.fusible = ∑ z ∈ fusibleNodes S k, (rtSize S z - 1) := by
      rw [r_fus, show st1_empty.fusible = 0 from hrev.2.2.2.1, zero_add, hsib_toFinset]
      congr 1; ext u; simp only [mem_fusibleNodes_iff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hu, _⟩, h⟩; exact ⟨hu, h⟩
      · rintro ⟨hu, c, hc, huniq, hsib⟩
        refine ⟨⟨hu, ?_⟩, c, hc, huniq, hsib⟩
        have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu
        rw [weinerTarget_of_lt (by omega)] at hsib
        have hcy_mem := (mem_weinerChars_iff.mp hc).2
        rw [weinerTarget_of_lt (by omega)] at hcy_mem
        have hcy_lvl : c :: u ∈ rtLevel S (k + 1) := by
          simpa [hu_len] using mem_rtLevel_of_mem_rtNodes hcy_mem
        exact rtHasSiblings_of_weinerTarget hk1 hkn hu hcy_lvl hsib
    have hF_eq_k : ∀ p, st2.F p = true ↔
        k ≠ 0 ∧ ∃ z ∈ rtLevel S k, rtRb S z = p ∧ HasUniqueWeinerLink S z := by
      intro p; rw [r_F p]
      have hk_ne : k ≠ 0 := by omega
      by_cases hq : ∃ u ∈ rtSibLevel S k, rtRb S u = p ∧ HasUniqueWeinerLink S u
      · simp only [hq, ↓reduceIte, true_iff]
        obtain ⟨u, hu, hrb, hu_wl⟩ := hq
        exact ⟨hk_ne, u, (hsib_sub u hu).1, hrb, hu_wl⟩
      · simp only [hq, ↓reduceIte]
        change st1.F p = true ↔ _
        rw [hst1_F p]
        exact ⟨fun ⟨u, hu, _, hrb, hu_wl⟩ => ⟨hk_ne, u, hu, hrb, hu_wl⟩,
          fun ⟨_, u, hu, hrb, hu_wl⟩ => ⟨u, hu,
            fun hs => hq ⟨u, mem_rtSibLevel_iff.mpr ⟨hu, hs⟩, hrb, hu_wl⟩, hrb, hu_wl⟩⟩
    have hk_ne : k ≠ 0 := by omega
    have hnT_le_mk : st2.nT ≤ reducedEdgeCount S k :=
      hnT_eq_k ▸ card_rtLevel_succ_le_reducedEdgeCount hS hk1 hkn
    have hst2_kS : st2.kStar = st.kStar := hpq.2.1.trans hrev.2.1
    have hst2_mS : st2.mStar = st.mStar := hpq.2.2.1.trans hrev.2.2.1
    have hB_st2 : ∀ p, st2.B p = levelBoundBitvec S k p := fun p => by rw [hpq.1, hB1 p]
    by_cases hlt : st2.m < st2.mStar
    · rw [alg2Iter_of_not_halted_lt S k st (hst2_def.symm ▸ hnh2) (hst2_def.symm ▸ hlt), hst2_def]
      let st3 : Alg2State α := { st2 with termLevel := k, kStar := k, mStar := st2.m, extBuf := [] }
      change (st3.halted = false → Alg2Inv S mStarInit k st3) ∧ (st3.halted = true → _)
      constructor
      · intro _
        refine
          { b_eq := hB_st2
            q_eq := hQ_eq_k
            last_none := hpq.2.2.2.1.trans hrev.2.2.2.2.2.2.2.2.1
            nT_eq := hnT_eq_k
            m_eq := by simp [st3, hk_ne, hm_eq_k]
            fusible_eq := by simp [st3, hk_ne, hfus_eq_k]
            f_eq := hF_eq_k
            best_eq := ?_
            nT_le_mStar := by dsimp only [st3]; rw [hm_eq_k]; exact hnT_le_mk
            buf_nd := List.nodup_nil
            buf_B := fun _ h => absurd h List.not_mem_nil
            buf_sub := fun _ h => absurd h List.not_mem_nil
            retain_eq := fun p => ?_
            gen_exists := ⟨G2, hpq.2.2.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.2.2.1, hG2_eq⟩
            termLevel_eq := rfl }
        · simp only [st3, hk_ne, ↓reduceIte]
          refine ⟨hk1, le_rfl, hm_eq_k, fun j hj1 hjk => ?_, fun j hj1 hjlt => ?_⟩
          · rcases eq_or_lt_of_le hjk with rfl | hjlt
            · exact le_of_eq hm_eq_k
            · have hkm1_ne : k - 1 ≠ 0 := by omega
              have hb := hinv.best_eq; simp only [hkm1_ne, ↓reduceIte] at hb
              exact (le_of_lt hlt).trans (hst2_mS ▸ hb.2.2.2.1 j hj1 (by omega))
          · have hkm1_ne : k - 1 ≠ 0 := by omega
            have hb := hinv.best_eq; simp only [hkm1_ne, ↓reduceIte] at hb
            exact lt_of_lt_of_le hlt (hst2_mS ▸ hb.2.2.2.1 j hj1 (by omega))
        · have hm_lt_init : st2.m < mStarInit := by
            by_cases hk0 : k - 1 = 0
            · have hb := hinv.best_eq; simp only [hk0, ↓reduceIte] at hb; omega
            · have hb := hinv.best_eq; simp only [hk0, ↓reduceIte] at hb
              have := reducedEdgeCount_le_length hS hb.1 (by omega : st.kStar ≤ S.length)
              omega
          rw [alg2RetainBounds_eq]
          simp only [st3, List.not_mem_nil, ↓reduceIte, hm_lt_init]
          exact hB_st2 p
      · intro hh; simp [st3, hnh2] at hh
    · rw [alg2Iter_of_not_halted_ge S k st (hst2_def.symm ▸ hnh2) (hst2_def.symm ▸ hlt), hst2_def]
      let st3 : Alg2State α := { st2 with termLevel := k }
      change (st3.halted = false → Alg2Inv S mStarInit k st3) ∧ (st3.halted = true → _)
      constructor
      · intro _
        refine
          { b_eq := hB_st2
            q_eq := hQ_eq_k
            last_none := hpq.2.2.2.1.trans hrev.2.2.2.2.2.2.2.2.1
            nT_eq := hnT_eq_k
            m_eq := by simp [st3, hk_ne, hm_eq_k]
            fusible_eq := by simp [st3, hk_ne, hfus_eq_k]
            f_eq := hF_eq_k
            best_eq := ?_
            nT_le_mStar := r_nT
            buf_nd := hpq.2.2.2.2.1 ▸ hrev.2.2.2.2.2.2.2.2.2.1
            buf_B := fun p hp => by
              rw [show st3.B p = st2.B p from rfl, hpq.1]
              exact hrev.2.2.2.2.2.2.2.2.2.2.1 p (hpq.2.2.2.2.1 ▸ hp)
            buf_sub := fun p hp => hbuf1_sub p (hpq.2.2.2.2.1 ▸ hp)
            retain_eq := fun p => by
              rw [alg2RetainBounds_eq]; dsimp only [st3]; rw [← alg2RetainBounds_eq]
              exact hretain_st2 p
            gen_exists := ⟨G2, hpq.2.2.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.2.2.1, hG2_eq⟩
            termLevel_eq := rfl }
        simp only [st3, hk_ne, ↓reduceIte]
        by_cases hk0 : k - 1 = 0
        · have hk1' : k = 1 := by omega
          subst hk1'
          have hb := hinv.best_eq; simp only [Nat.sub_self, ↓reduceIte] at hb
          have hm1_le := reducedEdgeCount_le_length hS le_rfl (by omega : 1 ≤ S.length)
          have hm1_eq : reducedEdgeCount S 1 = S.length := by omega
          have hinit_eq : mStarInit = S.length := by omega
          refine ⟨by omega, by omega, by rw [hst2_kS, hst2_mS, hb.1, hb.2, hinit_eq, hm1_eq],
            fun j hj1 hj2 => ?_, fun j hj1 hjlt => by omega⟩
          have hj_eq : j = 1 := by omega
          subst hj_eq; omega
        · have hb := hinv.best_eq; simp only [hk0, ↓reduceIte] at hb
          rw [hst2_kS, hst2_mS]
          refine ⟨hb.1, by omega, hb.2.2.1, fun j hj1 hjk => ?_, hb.2.2.2.2⟩
          rcases eq_or_lt_of_le hjk with rfl | hjlt
          · omega
          · exact hb.2.2.2.1 j hj1 (by omega)
      · intro hh; simp [st3, hnh2] at hh

/-- Inductive invariant for `alg2RunUpToFrom S mStarInit k` whenever not halted (`k < |S|`). -/
theorem alg2RunUpToFrom_inv {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length)
    {mStarInit : ℕ} (hm : S.length ≤ mStarInit)
    {k : ℕ} (hk : k < S.length) (hnh : (alg2RunUpToFrom S mStarInit k).halted = false) :
    Alg2Inv S mStarInit k (alg2RunUpToFrom S mStarInit k) := by
  induction k with
  | zero => rw [alg2RunUpToFrom_zero]; exact alg2InitFrom_inv hS h2 hm
  | succ k ih =>
    have hprev_nh : (alg2RunUpToFrom S mStarInit k).halted = false := by
      cases h' : (alg2RunUpToFrom S mStarInit k).halted
      · rfl
      · have : (alg2RunUpToFrom S mStarInit (k + 1)).halted = true := by
          rw [alg2RunUpToFrom_succ_of_halted S mStarInit k h', h']
        rw [this] at hnh; simp at hnh
    rw [alg2RunUpToFrom_succ_of_not_halted S mStarInit k hprev_nh] at hnh ⊢
    exact (alg2Iter_step hS h2 hm (by omega) hk (ih (by omega) hprev_nh) hprev_nh).1 hnh

/-- Unified specification of `alg2RunFrom S mStarInit` (`2 ≤ |S|`, `|S| ≤ mStarInit`): global
optimality, smallest optimal order, exact retained boundaries, external buffer size `≤ m*`, and
`generatedIntervals ≤ 4 * m*`. -/
theorem alg2RunFrom_spec {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length)
    {mStarInit : ℕ} (hm : S.length ≤ mStarInit) :
    let st := alg2RunFrom S mStarInit
    IsOptimalOrder S st.kStar ∧
    st.mStar = reducedEdgeCount S st.kStar ∧
    (∀ j, 1 ≤ j → j < st.kStar → st.mStar < reducedEdgeCount S j) ∧
    (∀ p, alg2RetainBounds st p =
      if st.mStar < mStarInit then levelBoundBitvec S st.kStar p else levelBoundBitvec S 0 p) ∧
    st.extBuf.length ≤ st.mStar ∧
    st.generatedIntervals ≤ 4 * st.mStar := by
  have hhalted_spec : ∀ k < S.length, (alg2RunUpToFrom S mStarInit k).halted = true →
      let st := alg2RunUpToFrom S mStarInit k
      IsOptimalOrder S st.kStar ∧
      st.mStar = reducedEdgeCount S st.kStar ∧
      (∀ j, 1 ≤ j → j < st.kStar → st.mStar < reducedEdgeCount S j) ∧
      (∀ p, alg2RetainBounds st p =
        if st.mStar < mStarInit then levelBoundBitvec S st.kStar p
        else levelBoundBitvec S 0 p) ∧
      st.extBuf.length ≤ st.mStar ∧
      st.generatedIntervals ≤ 4 * st.mStar := by
    intro k hk hh
    induction k with
    | zero =>
      rw [alg2RunUpToFrom_zero, (alg2InitFrom_fields S mStarInit).2.2.2.2.2.2.2.2.2.2.1] at hh
      simp at hh
    | succ k ih =>
      by_cases hprev : (alg2RunUpToFrom S mStarInit k).halted = true
      · rw [alg2RunUpToFrom_succ_of_halted S mStarInit k hprev]
        exact ih (by omega) hprev
      · have hprev_nh : (alg2RunUpToFrom S mStarInit k).halted = false :=
          Bool.eq_false_iff.mpr hprev
        have hinv := alg2RunUpToFrom_inv hS h2 hm (by omega) hprev_nh
        rw [alg2RunUpToFrom_succ_of_not_halted S mStarInit k hprev_nh] at hh ⊢
        obtain ⟨hkS, hmS, _, hmS_le_nT, _, hcard_le, hnT_le_lvl, hbuf_le, hret, hgen_le⟩ :=
          (alg2Iter_step hS h2 hm (by omega) hk hinv hprev_nh).2 hh
        have hge_tail : ∀ j, k + 1 ≤ j → j ≤ S.length →
            (alg2Iter S (k + 1) (alg2RunUpToFrom S mStarInit k)).mStar ≤ reducedEdgeCount S j := by
          intro j hj1 hjn
          rcases eq_or_lt_of_le hj1 with rfl | hjlt
          · exact hmS_le_nT.trans (hnT_le_lvl.trans
              (card_rtLevel_succ_le_reducedEdgeCount hS (by omega) hk))
          · exact hmS_le_nT.trans (hnT_le_lvl.trans
              ((card_rtLevel_le_of_le (by omega) hjn).trans
                (card_rtLevel_le_reducedEdgeCount hS (by omega) hjn)))
        refine ⟨?_, ?_, ?_, hret, hbuf_le.trans hcard_le, hgen_le⟩
        · rw [hkS, isOptimalOrder_iff]
          by_cases hk0 : k = 0
          · subst hk0
            have hb := hinv.best_eq; simp only [↓reduceIte] at hb
            have hm1_le := reducedEdgeCount_le_length hS le_rfl (by omega)
            rw [hb.1]
            exact ⟨le_rfl, by omega, fun j hj1 hjn => by
              have := hge_tail j hj1 hjn; rw [hmS, hb.2] at this; omega⟩
          · have hb := hinv.best_eq; simp only [hk0, ↓reduceIte] at hb
            refine ⟨hb.1, by omega, fun j hj1 hjn => ?_⟩
            rw [← hb.2.2.1]
            by_cases hjk : j ≤ k
            · exact hb.2.2.2.1 j hj1 hjk
            · rw [← hmS]; exact hge_tail j (by omega) hjn
        · rw [hkS, hmS]
          by_cases hk0 : k = 0
          · subst hk0
            have hb := hinv.best_eq; simp only [↓reduceIte] at hb
            have hm1_le := reducedEdgeCount_le_length hS le_rfl (by omega)
            have hm1_ge := hge_tail 1 le_rfl (by omega)
            rw [hb.1, hb.2]; rw [hmS, hb.2] at hm1_ge; omega
          · have hb := hinv.best_eq; simp only [hk0, ↓reduceIte] at hb; exact hb.2.2.1
        · rw [hkS, hmS]
          by_cases hk0 : k = 0
          · subst hk0
            have hb := hinv.best_eq; simp only [↓reduceIte] at hb
            intro j hj1 hjlt; omega
          · have hb := hinv.best_eq; simp only [hk0, ↓reduceIte] at hb; exact hb.2.2.2.2
  rw [alg2RunFrom_eq]
  by_cases hh : (alg2RunUpToFrom S mStarInit (S.length - 1)).halted = true
  · exact hhalted_spec (S.length - 1) (by omega) hh
  · have hnh : (alg2RunUpToFrom S mStarInit (S.length - 1)).halted = false :=
      Bool.eq_false_iff.mpr hh
    have hinv := alg2RunUpToFrom_inv hS h2 hm (by omega) hnh
    have hne0 : S.length - 1 ≠ 0 := by omega
    have hb := hinv.best_eq; simp only [hne0, ↓reduceIte] at hb
    obtain ⟨G, hG_cnt, hnT_m1, hG⟩ := hinv.gen_exists
    have hcard_le : (rtLevel S (S.length - 1)).card ≤
        (alg2RunUpToFrom S mStarInit (S.length - 1)).mStar :=
      (card_rtLevel_le_of_le (by omega) (by omega : S.length - 1 + 1 ≤ S.length)).trans
        (hinv.nT_eq ▸ hinv.nT_le_mStar)
    have hbuf_le : (alg2RunUpToFrom S mStarInit (S.length - 1)).extBuf.length ≤
        (alg2RunUpToFrom S mStarInit (S.length - 1)).mStar := by
      rw [← List.toFinset_card_of_nodup hinv.buf_nd]
      have hsub : (alg2RunUpToFrom S mStarInit (S.length - 1)).extBuf.toFinset ⊆
          (rtLevel S (S.length - 1)).image (fun u => rtRb S u + 1) := by
        intro p hp
        obtain ⟨u, hu, hrb⟩ := hinv.buf_sub p (List.mem_toFinset.mp hp)
        exact Finset.mem_image.mpr ⟨u, hu, hrb⟩
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hcard_le
    have hgen_le : (alg2RunUpToFrom S mStarInit (S.length - 1)).generatedIntervals ≤
        4 * (alg2RunUpToFrom S mStarInit (S.length - 1)).mStar := by
      rw [hG_cnt]
      refine card_weinerGenerated_le_four_mul hS h2 (by omega) hcard_le
        (fun v hv => (hG v).mp hv) (fun j hj2 hjk v hv hsib => ?_)
        (by rw [← hnT_m1]; exact Nat.le_succ_of_le hinv.nT_le_mStar)
      have hjeq : (j - 1) + 1 = j := by omega
      obtain ⟨u, hu, c, hc, hveq⟩ :=
        exists_incoming_weinerLink hS (by omega : 1 ≤ j - 1) (by omega) (hjeq.symm ▸ hv)
      have hu_len : u.length = j - 1 := length_of_mem_rtLevel (by omega) hu
      have hcy : c :: u ∈ rtLevel S ((j - 1) + 1) := by
        rw [weinerTarget_of_lt (by omega)] at hveq; exact hveq ▸ (hjeq.symm ▸ hv)
      have hu_sib : rtHasSiblings S u := by
        rw [weinerTarget_of_lt (by omega)] at hveq
        exact rtHasSiblings_of_weinerTarget (by omega) (by omega) hu hcy (hveq ▸ hsib)
      exact (hG v).mpr ⟨j - 1, by omega, by omega, u, hu, hu_sib, c, hc, hveq⟩
    refine ⟨?_, hb.2.2.1, hb.2.2.2.2, hinv.retain_eq, hbuf_le, hgen_le⟩
    rw [isOptimalOrder_iff]
    refine ⟨hb.1, by omega, fun j hj1 hjn => ?_⟩
    rcases eq_or_lt_of_le hjn with rfl | hjlt
    · rw [← hb.2.2.1, reducedEdgeCount_length hS, hb.2.2.1]
      exact reducedEdgeCount_le_length hS hb.1 (by omega)
    · rw [← hb.2.2.1]; exact hb.2.2.2.1 j hj1 (by omega)

/-! ## Headline theorems for Algorithm 2 and node-boundary retention -/

/-- **Optimality of Algorithm 2 (`main.tex:1064-1148`)**: `alg2Order S` solves the de Bruijn graph
edge minimization problem for every null-terminated string `S`. -/
theorem alg2Order_isOptimalOrder {S : List α} (hS : IsNullTerminated S) :
    IsOptimalOrder S (alg2Order S) := by
  by_cases h2 : 2 ≤ S.length
  · rw [alg2Order_eq, alg2Run_eq]; exact (alg2RunFrom_spec hS h2 le_rfl).1
  · have hlen1 : S.length = 1 := by have := hS.length_pos; omega
    rw [alg2Order_eq, alg2Run_eq, alg2RunFrom_eq, hlen1, Nat.sub_self, alg2RunUpToFrom_zero,
      (alg2InitFrom_fields S 1).2.2.2.2.1, isOptimalOrder_iff]
    exact ⟨le_rfl, by omega, fun j hj1 hjn => by
      have : j = 1 := by omega
      subst this; exact le_rfl⟩

/-- Algorithm 1 also returns the smallest optimal order `k*`. -/
private theorem alg1Order_strict_lt_of_lt {S : List α} (hS : IsNullTerminated S) :
    ∀ j, 1 ≤ j → j < alg1Order S →
      reducedEdgeCount S (alg1Order S) < reducedEdgeCount S j := by
  by_cases h2 : 2 ≤ S.length
  · have hrun : ∀ k < S.length,
        ∀ j, 1 ≤ j → j < (alg1RunUpTo S k).kStar →
          (alg1RunUpTo S k).mStar < reducedEdgeCount S j := by
      intro k hk
      induction k with
      | zero =>
        rw [alg1RunUpTo_zero, alg1Init_kStar]; intro j hj1 hjlt; omega
      | succ k ih =>
        by_cases hprev : (alg1RunUpTo S k).halted = true
        · rw [alg1RunUpTo_succ_of_halted S k hprev]; exact ih (by omega)
        · have hprev_nh : (alg1RunUpTo S k).halted = false := Bool.eq_false_iff.mpr hprev
          have hinv := alg1RunUpTo_inv hS h2 (by omega) hprev_nh
          rw [alg1RunUpTo_succ_of_not_halted S k hprev_nh]
          let st := alg1RunUpTo S k
          let st2 := alg1ProcessQueue S { alg1Phase1 S st with Q := [] } st.Q
          by_cases hh2 : st2.halted = true
          · rw [alg1Iter_of_halted S (k + 1) st hh2]
            have hst := (alg1Iter_step hS (by omega) hk hinv hprev_nh).2
              (by rw [alg1Iter_of_halted S (k + 1) st hh2]; exact hh2)
            rw [alg1Iter_of_halted S (k + 1) st hh2] at hst
            change ∀ j, 1 ≤ j → j < st2.kStar → st2.mStar < reducedEdgeCount S j
            rw [hst.1, hst.2.1]; exact ih (by omega)
          · have hnh2 : st2.halted = false := Bool.eq_false_iff.mpr hh2
            have hinv' := (alg1Iter_step hS (by omega) hk hinv hprev_nh).1
            by_cases hlt : st2.m < st2.mStar
            · rw [alg1Iter_of_not_halted_lt S (k + 1) st hnh2 hlt]
              have hinv_k1 := hinv'
                (by rw [alg1Iter_of_not_halted_lt S (k + 1) st hnh2 hlt]; exact hnh2)
              rw [alg1Iter_of_not_halted_lt S (k + 1) st hnh2 hlt] at hinv_k1
              intro j hj1 hjlt
              change j < k + 1 at hjlt
              change st2.m < reducedEdgeCount S j
              by_cases hk0 : k = 0
              · omega
              · have hb := hinv.best_eq; simp only [hk0, ↓reduceIte] at hb
                have hmS_eq : st2.mStar = st.mStar := by
                  have hst1 := alg1Phase1_spec hS (by omega) hk hinv
                  have hproc : ∀ l (s : Alg1State α),
                      (alg1ProcessQueue S s l).mStar = s.mStar := by
                    intro l; induction l with
                    | nil => intro s; simp
                    | cons u rest ihr =>
                      intro s; by_cases hs : s.halted = true
                      · rw [alg1ProcessQueue_of_halted S hs]
                      · rw [alg1ProcessQueue_cons_of_not_halted S (Bool.eq_false_iff.mpr hs), ihr]
                        have hrec := alg1Reclassify_spec (S := S) s u
                        have henq : ∀ cs (s' : Alg1State α),
                            (alg1EnqueueLoop S u s' cs).mStar = s'.mStar := by
                          intro cs; induction cs with
                          | nil => intro s'; simp
                          | cons c r ihc =>
                            intro s'; by_cases hs' : s'.halted = true
                            · rw [alg1EnqueueLoop_of_halted S u hs']
                            · rw [alg1EnqueueLoop_cons_of_not_halted S u
                                (Bool.eq_false_iff.mpr hs'), ihc]
                              exact (alg1EnqueueOne_kStar_mStar S u s' c).2
                        rw [henq, hrec.2.2.1]
                  rw [hproc, show ({ alg1Phase1 S st with Q := [] } : Alg1State α).mStar =
                    (alg1Phase1 S st).mStar from rfl, hst1.2.2.1]
                exact lt_of_lt_of_le (hmS_eq ▸ hlt) (hb.2.2.2 j hj1 (by omega))
            · rw [alg1Iter_of_not_halted_ge S (k + 1) st hnh2 hlt]
              have hst1 := alg1Phase1_spec hS (by omega) hk hinv
              have hpres : ∀ l (s : Alg1State α),
                  (alg1ProcessQueue S s l).kStar = s.kStar ∧
                  (alg1ProcessQueue S s l).mStar = s.mStar := by
                intro l; induction l with
                | nil => intro s; simp
                | cons u rest ihr =>
                  intro s; by_cases hs : s.halted = true
                  · rw [alg1ProcessQueue_of_halted S hs]; exact ⟨rfl, rfl⟩
                  · rw [alg1ProcessQueue_cons_of_not_halted S (Bool.eq_false_iff.mpr hs)]
                    have h1 := ihr (alg1EnqueueLoop S u (alg1Reclassify S s u)
                      ((weinerChars S u).sort (· ≤ ·)))
                    have hrec := alg1Reclassify_spec (S := S) s u
                    have henq : ∀ cs (s' : Alg1State α),
                        (alg1EnqueueLoop S u s' cs).kStar = s'.kStar ∧
                        (alg1EnqueueLoop S u s' cs).mStar = s'.mStar := by
                      intro cs; induction cs with
                      | nil => intro s'; simp
                      | cons c r ihc =>
                        intro s'; by_cases hs' : s'.halted = true
                        · rw [alg1EnqueueLoop_of_halted S u hs']; exact ⟨rfl, rfl⟩
                        · rw [alg1EnqueueLoop_cons_of_not_halted S u (Bool.eq_false_iff.mpr hs')]
                          have h2' := ihc (alg1EnqueueOne S u s' c)
                          have h3 := alg1EnqueueOne_kStar_mStar S u s' c
                          exact ⟨h2'.1.trans h3.1, h2'.2.trans h3.2⟩
                    exact ⟨h1.1.trans ((henq _ _).1.trans hrec.2.1),
                      h1.2.trans ((henq _ _).2.trans hrec.2.2.1)⟩
              have hkm := hpres st.Q { alg1Phase1 S st with Q := [] }
              change ∀ j, 1 ≤ j → j < st2.kStar → st2.mStar < reducedEdgeCount S j
              rw [hkm.1, hkm.2, show ({ alg1Phase1 S st with Q := [] } : Alg1State α).kStar =
                (alg1Phase1 S st).kStar from rfl,
                show ({ alg1Phase1 S st with Q := [] } : Alg1State α).mStar =
                (alg1Phase1 S st).mStar from rfl, hst1.2.1, hst1.2.2.1]
              exact ih (by omega)
    have hms_eq := (thm_time_complexity_steps hS).2
    intro j hj1 hjlt
    rw [← hms_eq, alg1Run_eq_runUpTo]
    rw [alg1Order_eq_kStar, alg1Run_eq_runUpTo] at hjlt
    exact hrun (S.length - 1) (by omega) j hj1 hjlt
  · have hlen1 : S.length = 1 := by have := hS.length_pos; omega
    have hord : alg1Order S = 1 := by rw [alg1Order_eq_kStar, alg1Run_eq_runUpTo, hlen1]; simp
    intro j hj1 hjlt; omega

/-- **Exact equivalence of Algorithm 2 and Algorithm 1 (`main.tex:1027-1060`)**: both algorithms
return the exact same (smallest) optimal de Bruijn graph order `k*`. -/
theorem alg2Order_eq_alg1Order {S : List α} (hS : IsNullTerminated S) :
    alg2Order S = alg1Order S := by
  by_cases h2 : 2 ≤ S.length
  · have hopt1 := isOptimalOrder_iff.mp (alg1Order_isOptimalOrder hS)
    have hopt2 := isOptimalOrder_iff.mp (alg2Order_isOptimalOrder hS)
    have hspec2 := alg2RunFrom_spec hS h2 le_rfl
    have hlt1 := alg1Order_strict_lt_of_lt hS
    have hlt2 : ∀ j, 1 ≤ j → j < alg2Order S →
        reducedEdgeCount S (alg2Order S) < reducedEdgeCount S j := by
      rw [alg2Order_eq, alg2Run_eq]
      intro j hj1 hjlt
      rw [← hspec2.2.1]; exact hspec2.2.2.1 j hj1 hjlt
    rcases lt_trichotomy (alg2Order S) (alg1Order S) with hlt | heq | hgt
    · have h1 := hlt1 (alg2Order S) hopt2.1 hlt
      have h2' := hopt2.2.2 (alg1Order S) hopt1.1 hopt1.2.1
      omega
    · exact heq
    · have h1 := hlt2 (alg1Order S) hopt1.1 hgt
      have h2' := hopt1.2.2 (alg2Order S) hopt2.1 hopt2.2.1
      omega
  · have hlen1 : S.length = 1 := by have := hS.length_pos; omega
    have h1 : alg1Order S = 1 := by rw [alg1Order_eq_kStar, alg1Run_eq_runUpTo, hlen1]; simp
    have h2' : alg2Order S = 1 := by
      rw [alg2Order_eq, alg2Run_eq, alg2RunFrom_eq, hlen1, Nat.sub_self, alg2RunUpToFrom_zero,
        (alg2InitFrom_fields S 1).2.2.2.2.1]
    exact h2'.trans h1.symm

/-- **Node-boundary retention for literal Algorithm 2 (`main.tex:1152-1172`)**: whenever at least
one edge is fused (`m* < |S|`), clearing the external buffer from `B` after `alg2Run S` yields the
exact level-`k*` boundary bitvector `levelBoundBitvec S (alg2Order S)`. -/
theorem alg2RetainBounds_eq_of_lt {S : List α} (hS : IsNullTerminated S)
    (hlt : reducedEdgeCount S (alg2Order S) < S.length) (p : ℕ) :
    alg2RetainBounds (alg2Run S) p = levelBoundBitvec S (alg2Order S) p := by
  have h2 : 2 ≤ S.length := by
    by_contra hlt2
    have hlen1 : S.length = 1 := by have := hS.length_pos; omega
    have hord : alg2Order S = 1 := by
      rw [alg2Order_eq, alg2Run_eq, alg2RunFrom_eq, hlen1, Nat.sub_self, alg2RunUpToFrom_zero,
        (alg2InitFrom_fields S 1).2.2.2.2.1]
    have hm1 : reducedEdgeCount S 1 = 1 := by
      have := reducedEdgeCount_length hS; rwa [hlen1] at this
    rw [hord, hm1, hlen1] at hlt; omega
  have hspec := alg2RunFrom_spec hS h2 le_rfl
  have hret := hspec.2.2.2.1 p
  have hlt' : (alg2Run S).mStar < S.length := by
    rw [alg2Run_eq, hspec.2.1]; rw [alg2Order_eq, alg2Run_eq] at hlt; exact hlt
  rw [alg2Run_eq, alg2Order_eq, alg2Run_eq]
  rw [alg2Run_eq] at hlt'
  simpa [hlt'] using hret

/-- **Boundary-retention edge case when `m* = |S|`** (documented in `## Formalization Notes`):
under literal initialization `m* ← |S|`, when `reducedEdgeCount S (alg2Order S) = |S|`, the
condition `m < m*` never triggers, so clearing the external buffer clears all level-1 markings
and yields `levelBoundBitvec S 0` instead of `levelBoundBitvec S 1`. -/
theorem alg2RetainBounds_eq_zero_of_eq {S : List α} (hS : IsNullTerminated S)
    (heq : reducedEdgeCount S (alg2Order S) = S.length) (p : ℕ) :
    alg2RetainBounds (alg2Run S) p = levelBoundBitvec S 0 p := by
  by_cases h2 : 2 ≤ S.length
  · have hspec := alg2RunFrom_spec hS h2 le_rfl
    have hret := hspec.2.2.2.1 p
    have hnot : ¬ (alg2RunFrom S S.length).mStar < S.length := by
      rw [hspec.2.1]; rw [alg2Order_eq, alg2Run_eq] at heq; omega
    rw [alg2Run_eq]; simpa [hnot] using hret
  · have hlen1 : S.length = 1 := by have := hS.length_pos; omega
    obtain ⟨hfB, _, _, _, _, _, _, _, hfbuf, _, _, _⟩ := alg2InitFrom_fields S 1
    rw [alg2Run_eq, alg2RunFrom_eq, hlen1, Nat.sub_self, alg2RunUpToFrom_zero, alg2RetainBounds_eq,
      hfbuf, hfB]
    simp only [List.not_mem_nil, ↓reduceIte]
    simpa [hlen1] using (levelBoundBitvec_zero hS p).symm

/-- **Repaired unconditional node-boundary retention (`m* ← |S| + 1`)**: for every null-terminated
string `S` with `2 ≤ |S|`, initializing `m* ← |S| + 1` makes Algorithm 2 return the exact optimal
order `alg2Order S` AND retain the exact level-`k*` boundaries `levelBoundBitvec S k*` upon clearing
`extBuf`, with `extBuf.length ≤ m*` and `generatedIntervals ≤ 4 * m*`. -/
theorem alg2RetainBounds_repaired_eq {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length) :
    let st := alg2RunFrom S (S.length + 1)
    IsOptimalOrder S st.kStar ∧
    st.kStar = alg2Order S ∧
    (∀ p, alg2RetainBounds st p = levelBoundBitvec S st.kStar p) ∧
    st.extBuf.length ≤ st.mStar ∧
    st.generatedIntervals ≤ 4 * st.mStar := by
  have hspec := alg2RunFrom_spec hS h2 (Nat.le_succ S.length)
  have hspec0 := alg2RunFrom_spec hS h2 le_rfl
  have hlt : (alg2RunFrom S (S.length + 1)).mStar < S.length + 1 := by
    rw [hspec.2.1]
    have hopt := isOptimalOrder_iff.mp hspec.1
    have := reducedEdgeCount_le_length hS hopt.1 hopt.2.1
    omega
  have hk_eq : (alg2RunFrom S (S.length + 1)).kStar = alg2Order S := by
    have hopt1 := isOptimalOrder_iff.mp hspec.1
    have hopt2 := isOptimalOrder_iff.mp hspec0.1
    rw [alg2Order_eq, alg2Run_eq]
    rcases lt_trichotomy (alg2RunFrom S (S.length + 1)).kStar (alg2RunFrom S S.length).kStar with
      h1 | heq | h3
    · have ha := hspec0.2.2.1 _ hopt1.1 h1
      have hb := hopt1.2.2 _ hopt2.1 hopt2.2.1
      rw [hspec0.2.1] at ha; omega
    · exact heq
    · have ha := hspec.2.2.1 _ hopt2.1 h3
      have hb := hopt2.2.2 _ hopt1.1 hopt1.2.1
      rw [hspec.2.1] at ha; omega
  exact ⟨hspec.1, hk_eq, fun p => by simpa [hlt] using hspec.2.2.2.1 p,
    hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩

/-- **FM-index interval and external-buffer complexity of Algorithm 2
(`main.tex:1057-1060, 1170-1171`)**: Algorithm 2 processes at most `4 * m*` intervals from
`getIntervals` calls and stores at most `m*` positions in the external buffer. -/
theorem alg2Run_complexity {S : List α} (hS : IsNullTerminated S) :
    (alg2Run S).generatedIntervals ≤ 4 * (alg2Run S).mStar ∧
    (alg2Run S).extBuf.length ≤ (alg2Run S).mStar ∧
    (alg2Run S).mStar = reducedEdgeCount S (alg2Order S) := by
  by_cases h2 : 2 ≤ S.length
  · have hspec := alg2RunFrom_spec hS h2 le_rfl
    rw [alg2Run_eq, alg2Order_eq, alg2Run_eq]
    exact ⟨hspec.2.2.2.2.2, hspec.2.2.2.2.1, hspec.2.1⟩
  · have hlen1 : S.length = 1 := by have := hS.length_pos; omega
    have hm1 : reducedEdgeCount S 1 = 1 := by
      have := reducedEdgeCount_length hS; rwa [hlen1] at this
    obtain ⟨_, _, _, _, hfkS, hfmS, _, _, hfbuf, hfgen, _, _⟩ := alg2InitFrom_fields S 1
    rw [alg2Order_eq, alg2Run_eq, alg2RunFrom_eq, hlen1, Nat.sub_self, alg2RunUpToFrom_zero,
      hfkS, hfmS, hfbuf, hfgen, hm1]
    simp

end Papers.arxiv_1911_00044

