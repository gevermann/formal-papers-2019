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

public import Papers.arxiv_1911_00044.Algorithm1Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Correctness and Optimality of Algorithm 1 (Theorem 1, `arXiv:1911.00044`)

This module proves Phase 2, the full loop invariant (`alg1RunUpTo_inv`), Theorem 1
(`thm_correctness`, `main.tex:734-745`), and global optimality (`alg1Order_isOptimalOrder`,
`main.tex:831-840`) for Algorithm 1 (`alg:edgemin-st`).
-/

public section

namespace Papers.arxiv_1911_00044

open Cslib.Algorithms.Lean.BurrowsWheeler

variable {α : Type*} [LinearOrder α]

/-! ## Phase 2 specification (`alg1EnqueueLoop`, `alg1ProcessQueue`) -/

/-- Exact effect of `alg1EnqueueLoop` on a duplicate-free list `cs ⊆ weinerChars S u`. -/
private theorem alg1EnqueueLoop_spec {S : List α} {k : ℕ} (hkn : k < S.length)
    {u : List α} (hu : u ∈ rtLevel S k)
    (st : Alg1State α) (cs : List α) (hcs_nd : cs.Nodup)
    (hcs_wl : ∀ c ∈ cs, c ∈ weinerChars S u)
    (hfresh : ∀ c ∈ cs, weinerTarget S u c ∉ st.generated)
    (hQ_fresh : ∀ c ∈ cs, weinerTarget S u c ∉ st.Q)
    (hQ_nd : st.Q.Nodup) (hhalt0 : st.halted = false) (hnT_le : st.nT ≤ st.mStar)
    (hnT_m1 : st.nT = (rtLevel S 1).card +
      (st.generated.filter fun v => rtHasRightSibling S v).card) :
    let st' := alg1EnqueueLoop S u st cs
    st'.m = st.m ∧ st'.kStar = st.kStar ∧ st'.mStar = st.mStar ∧
    st'.fusible = st.fusible ∧ st'.F = st.F ∧ st'.termLevel = st.termLevel ∧
    st.generated ⊆ st'.generated ∧
    (∀ v ∈ st'.generated, v ∈ st.generated ∨ ∃ c ∈ cs, v = weinerTarget S u c) ∧
    st'.steps = st.steps + (st'.generated.card - st.generated.card) ∧
    st'.nT = (rtLevel S 1).card +
      (st'.generated.filter fun v => rtHasRightSibling S v).card ∧
    st'.Q.Nodup ∧
    (st'.halted = false →
      st'.nT ≤ st'.mStar ∧
      st'.generated = st.generated ∪ (cs.map (weinerTarget S u)).toFinset ∧
      (∀ v, v ∈ st'.Q ↔ v ∈ st.Q ∨
        ∃ c ∈ cs, v = weinerTarget S u c ∧ rtHasSiblings S v)) ∧
    (st'.halted = true → st'.mStar ≤ st'.nT ∧ st'.nT ≤ st'.mStar + 1) := by
  have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu
  have hwt_inj : Function.Injective (weinerTarget S u) := by
    intro c₁ c₂ h
    rw [weinerTarget_of_lt (by omega), weinerTarget_of_lt (by omega)] at h
    exact (List.cons.inj h).1
  induction cs generalizing st with
  | nil =>
    rw [alg1EnqueueLoop_nil]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Finset.Subset.refl _, fun _ h => Or.inl h,
      by simp, hnT_m1, hQ_nd, fun _ => ⟨hnT_le, by simp, by simp⟩,
      fun h => by simp [hhalt0] at h⟩
  | cons c rest ih =>
    rw [List.nodup_cons] at hcs_nd
    let v := weinerTarget S u c
    have hv_not_gen : v ∉ st.generated := hfresh c List.mem_cons_self
    have hv_ne_rest : ∀ d ∈ rest, weinerTarget S u d ≠ v := fun d hd heq =>
      hcs_nd.1 (hwt_inj heq ▸ hd)
    rw [alg1EnqueueLoop_cons_of_not_halted S u hhalt0]
    let st1 := alg1EnqueueOne S u st c
    have h1 := alg1EnqueueOne_spec hkn hu st (hcs_wl c List.mem_cons_self) hv_not_gen
      (hQ_fresh c List.mem_cons_self) hQ_nd hhalt0 hnT_le hnT_m1
    have hcard_st1 : st1.generated.card = st.generated.card + 1 := by
      rw [h1.2.2.2.2.2.2.1]; exact Finset.card_insert_of_notMem hv_not_gen
    by_cases hh1 : st1.halted = true
    · rw [alg1EnqueueLoop_of_halted S u hh1]
      refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
        by rw [h1.2.2.2.2.2.2.1]; exact Finset.subset_insert v st.generated,
        fun w hw => by
          rw [h1.2.2.2.2.2.2.1] at hw
          exact (Finset.mem_insert.mp hw).elim (fun h => Or.inr ⟨c, List.mem_cons_self, h⟩) Or.inl,
        by rw [h1.2.2.2.2.2.2.2.1, hcard_st1]; omega,
        h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1,
        fun h => by rw [hh1] at h; simp at h,
        fun _ => h1.2.2.2.2.2.2.2.2.2.2.2 hh1⟩
    · have hnh1 : st1.halted = false := Bool.eq_false_iff.mpr hh1
      obtain ⟨hnT1, hQ1⟩ := h1.2.2.2.2.2.2.2.2.2.2.1 hnh1
      have hih := ih st1 hcs_nd.2 (fun d hd => hcs_wl d (List.mem_cons_of_mem c hd))
        (fun d hd hmem => by
          rw [h1.2.2.2.2.2.2.1, Finset.mem_insert] at hmem
          exact hmem.elim (hv_ne_rest d hd) (hfresh d (List.mem_cons_of_mem c hd)))
        (fun d hd hmem => by
          rcases (hQ1 _).mp hmem with hQ0 | ⟨heq, _⟩
          · exact hQ_fresh d (List.mem_cons_of_mem c hd) hQ0
          · exact hv_ne_rest d hd heq)
        h1.2.2.2.2.2.2.2.2.2.1 hnh1 hnT1 h1.2.2.2.2.2.2.2.2.1
      have hsub_gen : st.generated ⊆ (alg1EnqueueLoop S u st1 rest).generated :=
        (h1.2.2.2.2.2.2.1 ▸ Finset.subset_insert v st.generated).trans hih.2.2.2.2.2.2.1
      have hcard_le : st1.generated.card ≤ (alg1EnqueueLoop S u st1 rest).generated.card :=
        Finset.card_le_card hih.2.2.2.2.2.2.1
      refine ⟨hih.1.trans h1.1, hih.2.1.trans h1.2.1, hih.2.2.1.trans h1.2.2.1,
        hih.2.2.2.1.trans h1.2.2.2.1, hih.2.2.2.2.1.trans h1.2.2.2.2.1,
        hih.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, hsub_gen,
        fun w hw => (hih.2.2.2.2.2.2.2.1 w hw).elim
          (fun h => by
            rw [h1.2.2.2.2.2.2.1, Finset.mem_insert] at h
            exact h.elim (fun heq => Or.inr ⟨c, List.mem_cons_self, heq⟩) Or.inl)
          (fun ⟨d, hd, heq⟩ => Or.inr ⟨d, List.mem_cons_of_mem c hd, heq⟩),
        by change (alg1EnqueueLoop S u st1 rest).steps =
             st.steps + ((alg1EnqueueLoop S u st1 rest).generated.card - st.generated.card)
           rw [hih.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1]; omega,
        hih.2.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2.2.1,
        fun hnh => ?_, hih.2.2.2.2.2.2.2.2.2.2.2.2⟩
      obtain ⟨r_nT, r_gen, r_Q⟩ := hih.2.2.2.2.2.2.2.2.2.2.2.1 hnh
      refine ⟨r_nT, ?_, fun w => ?_⟩
      · rw [r_gen, h1.2.2.2.2.2.2.1]
        ext x; simp [or_left_comm]
      · rw [r_Q w, hQ1 w]
        constructor
        · rintro ((hwQ | ⟨rfl, hs⟩) | ⟨d, hd, rfl, hsd⟩)
          · exact Or.inl hwQ
          · exact Or.inr ⟨c, List.mem_cons_self, rfl, hs⟩
          · exact Or.inr ⟨d, List.mem_cons_of_mem c hd, rfl, hsd⟩
        · rintro (hwQ | ⟨d, hd, rfl, hsd⟩)
          · exact Or.inl (Or.inl hwQ)
          · rcases List.mem_cons.mp hd with rfl | hd'
            · exact Or.inl (Or.inr ⟨rfl, hsd⟩)
            · exact Or.inr ⟨d, hd', rfl, hsd⟩

/-- Exact effect of `alg1ProcessQueue` on a duplicate-free list `l ⊆ RT_k(S)` (`k < |S|`). -/
private theorem alg1ProcessQueue_spec {S : List α} {k : ℕ} (hkn : k < S.length)
    (st : Alg1State α) (l : List (List α))
    (hl_nd : l.Nodup) (hl_sub : ∀ u ∈ l, u ∈ rtLevel S k)
    (hgen_fresh : ∀ u ∈ l, ∀ c ∈ weinerChars S u, weinerTarget S u c ∉ st.generated)
    (hQ_fresh : ∀ u ∈ l, ∀ c ∈ weinerChars S u, weinerTarget S u c ∉ st.Q)
    (hQ_nd : st.Q.Nodup) (hhalt0 : st.halted = false) (hnT_le : st.nT ≤ st.mStar)
    (hnT_m1 : st.nT = (rtLevel S 1).card +
      (st.generated.filter fun v => rtHasRightSibling S v).card)
    (hm_ge : ∑ u ∈ l.toFinset.filter (fun u => ∃ c ∈ weinerChars S u,
        HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)),
        (rtSize S u - 1) ≤ st.m) :
    let st' := alg1ProcessQueue S st l
    st'.kStar = st.kStar ∧ st'.mStar = st.mStar ∧ st'.termLevel = st.termLevel ∧
    st.generated ⊆ st'.generated ∧
    (∀ v ∈ st'.generated, v ∈ st.generated ∨
      ∃ u ∈ l, ∃ c ∈ weinerChars S u, v = weinerTarget S u c) ∧
    st'.steps = st.steps + (st'.generated.card - st.generated.card) ∧
    st'.nT = (rtLevel S 1).card +
      (st'.generated.filter fun v => rtHasRightSibling S v).card ∧
    st'.Q.Nodup ∧
    (st'.halted = false →
      st'.nT ≤ st'.mStar ∧
      st'.m = st.m - ∑ u ∈ l.toFinset.filter (fun u => ∃ c ∈ weinerChars S u,
          HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)),
          (rtSize S u - 1) ∧
      st'.fusible = st.fusible + ∑ u ∈ l.toFinset.filter (fun u => ∃ c ∈ weinerChars S u,
          HasUniqueWeinerLink S u ∧ rtHasSiblings S (weinerTarget S u c)),
          (rtSize S u - 1) ∧
      (∀ p, st'.F p = if ∃ u ∈ l, rtRb S u = p ∧ HasUniqueWeinerLink S u then true else st.F p) ∧
      (∀ v, v ∈ st'.generated ↔ v ∈ st.generated ∨
        ∃ u ∈ l, ∃ c ∈ weinerChars S u, v = weinerTarget S u c) ∧
      (∀ v, v ∈ st'.Q ↔ v ∈ st.Q ∨
        ∃ u ∈ l, ∃ c ∈ weinerChars S u, v = weinerTarget S u c ∧ rtHasSiblings S v)) ∧
    (st'.halted = true → st'.mStar ≤ st'.nT ∧ st'.nT ≤ st'.mStar + 1) := by
  induction l generalizing st with
  | nil =>
    rw [alg1ProcessQueue_nil]
    refine ⟨rfl, rfl, rfl, Finset.Subset.refl _, fun _ h => Or.inl h,
      by simp, hnT_m1, hQ_nd, fun _ => ⟨hnT_le, by simp, by simp, by simp, by simp, by simp⟩,
      fun h => by simp [hhalt0] at h⟩
  | cons u rest ih =>
    rw [List.nodup_cons] at hl_nd
    have hu_lvl : u ∈ rtLevel S k := hl_sub u List.mem_cons_self
    have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu_lvl
    have hrest_sub : ∀ w ∈ rest, w ∈ rtLevel S k := fun w hw => hl_sub w (List.mem_cons_of_mem u hw)
    rw [alg1ProcessQueue_cons_of_not_halted S hhalt0]
    let st1 := alg1Reclassify S st u
    have hrec := alg1Reclassify_spec (S := S) st u
    let cs := (weinerChars S u).sort (· ≤ ·)
    have hcs_nd : cs.Nodup := Finset.sort_nodup (weinerChars S u) (· ≤ ·)
    have hcs_wl : ∀ c ∈ cs, c ∈ weinerChars S u := fun c hc => (Finset.mem_sort (· ≤ ·)).mp hc
    let st2 := alg1EnqueueLoop S u st1 cs
    have henq := alg1EnqueueLoop_spec hkn hu_lvl st1 cs hcs_nd hcs_wl
      (fun c hc => hrec.2.2.2.2.1.symm ▸ hgen_fresh u List.mem_cons_self c (hcs_wl c hc))
      (fun c hc => hrec.2.2.2.1.symm ▸ hQ_fresh u List.mem_cons_self c (hcs_wl c hc))
      (hrec.2.2.2.1.symm ▸ hQ_nd) (hrec.2.2.2.2.2.2.1.trans hhalt0)
      (by rw [hrec.1, hrec.2.2.1]; exact hnT_le)
      (by rw [hrec.1, hrec.2.2.2.2.1]; exact hnT_m1)
    have hdisj_wt : ∀ w ∈ rest, ∀ d ∈ weinerChars S w, ∀ c ∈ cs,
        weinerTarget S w d ≠ weinerTarget S u c := by
      intro w hw d _ c _ heq
      have hw_len : w.length = k := length_of_mem_rtLevel (by omega) (hrest_sub w hw)
      rw [weinerTarget_of_lt (by omega), weinerTarget_of_lt (by omega)] at heq
      exact hl_nd.1 ((List.cons.inj heq).2 ▸ hw)
    let P_ns : List α → Prop := fun x => ∃ c ∈ weinerChars S x,
      HasUniqueWeinerLink S x ∧ ¬ rtHasSiblings S (weinerTarget S x c)
    let P_s : List α → Prop := fun x => ∃ c ∈ weinerChars S x,
      HasUniqueWeinerLink S x ∧ rtHasSiblings S (weinerTarget S x c)
    have hu_not_rest : u ∉ rest.toFinset := by simpa using hl_nd.1
    have hsum_split (P : List α → Prop) [DecidablePred P] :
        ∑ x ∈ (u :: rest).toFinset.filter P, (rtSize S x - 1) =
        (if P u then rtSize S u - 1 else 0) + ∑ x ∈ rest.toFinset.filter P, (rtSize S x - 1) := by
      by_cases hpu : P u
      · have hfilt : (u :: rest).toFinset.filter P = insert u (rest.toFinset.filter P) := by
          ext x; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
          exact ⟨fun ⟨h, hp⟩ => h.elim Or.inl (fun hr => Or.inr ⟨hr, hp⟩),
            fun h => h.elim (fun hxu => ⟨Or.inl hxu, hxu ▸ hpu⟩)
              (fun ⟨hr, hp⟩ => ⟨Or.inr hr, hp⟩)⟩
        rw [hfilt, Finset.sum_insert (fun h => hu_not_rest (Finset.mem_filter.mp h).1)]
        simp only [hpu, ↓reduceIte]
      · have hfilt : (u :: rest).toFinset.filter P = rest.toFinset.filter P := by
          ext x; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons]
          exact ⟨fun ⟨h, hp⟩ => ⟨h.resolve_left (fun hxu => hpu (hxu ▸ hp)), hp⟩,
            fun ⟨hr, hp⟩ => ⟨Or.inr hr, hp⟩⟩
        rw [hfilt]; simp only [hpu, ↓reduceIte, zero_add]
    have hsum_ns := hsum_split P_ns
    have hsum_s := hsum_split P_s
    by_cases hhalt2 : st2.halted = true
    · rw [alg1ProcessQueue_of_halted S hhalt2]
      obtain ⟨hh1, hh2⟩ := henq.2.2.2.2.2.2.2.2.2.2.2.2 hhalt2
      refine ⟨henq.2.1.trans hrec.2.1, henq.2.2.1.trans hrec.2.2.1,
        henq.2.2.2.2.2.1.trans hrec.2.2.2.2.2.2.2.1,
        hrec.2.2.2.2.1 ▸ henq.2.2.2.2.2.2.1,
        fun v hv => (henq.2.2.2.2.2.2.2.1 v hv).elim
          (fun h => Or.inl (hrec.2.2.2.2.1 ▸ h))
          (fun ⟨c, hc, heq⟩ => Or.inr ⟨u, List.mem_cons_self, c, hcs_wl c hc, heq⟩),
        by rw [henq.2.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.1],
        henq.2.2.2.2.2.2.2.2.2.1, henq.2.2.2.2.2.2.2.2.2.2.1,
        fun h => by rw [hhalt2] at h; simp at h, fun _ => ⟨hh1, hh2⟩⟩
    · have hnh2 : st2.halted = false := Bool.eq_false_iff.mpr hhalt2
      obtain ⟨hn1, hn2, hn3⟩ := henq.2.2.2.2.2.2.2.2.2.2.2.1 hnh2
      have hih := ih st2 hl_nd.2 hrest_sub
        (fun w hw d hd hmem => by
          rcases (henq.2.2.2.2.2.2.2.1 _ hmem) with hst1 | ⟨c, hc, heq⟩
          · exact hgen_fresh w (List.mem_cons_of_mem u hw) d hd (hrec.2.2.2.2.1 ▸ hst1)
          · exact hdisj_wt w hw d hd c hc heq)
        (fun w hw d hd hmem => by
          rcases (hn3 _).mp hmem with hst1 | ⟨c, hc, heq, _⟩
          · exact hQ_fresh w (List.mem_cons_of_mem u hw) d hd (hrec.2.2.2.1 ▸ hst1)
          · exact hdisj_wt w hw d hd c hc heq)
        henq.2.2.2.2.2.2.2.2.2.2.1 hnh2 hn1 henq.2.2.2.2.2.2.2.2.2.1
        (by
          have hst2_m : st2.m = st.m - (if P_ns u then rtSize S u - 1 else 0) :=
            henq.1.trans hrec.2.2.2.2.2.2.2.2.1
          have hm_ge' : ∑ x ∈ (u :: rest).toFinset.filter P_ns, (rtSize S x - 1) ≤ st.m := hm_ge
          rw [hsum_ns] at hm_ge'
          change ∑ x ∈ rest.toFinset.filter P_ns, (rtSize S x - 1) ≤ st2.m
          rw [hst2_m]; omega)
      have hsub1 : st.generated ⊆ st2.generated := hrec.2.2.2.2.1 ▸ henq.2.2.2.2.2.2.1
      have hcard_le1 : st.generated.card ≤ st2.generated.card := Finset.card_le_card hsub1
      have hcard_le2 : st2.generated.card ≤ (alg1ProcessQueue S st2 rest).generated.card :=
        Finset.card_le_card hih.2.2.2.1
      refine ⟨hih.1.trans (henq.2.1.trans hrec.2.1),
        hih.2.1.trans (henq.2.2.1.trans hrec.2.2.1),
        hih.2.2.1.trans (henq.2.2.2.2.2.1.trans hrec.2.2.2.2.2.2.2.1),
        hsub1.trans hih.2.2.2.1,
        fun v hv => (hih.2.2.2.2.1 v hv).elim
          (fun h => (henq.2.2.2.2.2.2.2.1 v h).elim
            (fun h1 => Or.inl (hrec.2.2.2.2.1 ▸ h1))
            (fun ⟨c, hc, heq⟩ => Or.inr ⟨u, List.mem_cons_self, c, hcs_wl c hc, heq⟩))
          (fun ⟨w, hw, c, hc, heq⟩ => Or.inr ⟨w, List.mem_cons_of_mem u hw, c, hc, heq⟩),
        by
          have h1 : (alg1ProcessQueue S st2 rest).steps =
              st2.steps + ((alg1ProcessQueue S st2 rest).generated.card - st2.generated.card) :=
            hih.2.2.2.2.2.1
          have h2 : st2.steps = st.steps + (st2.generated.card - st.generated.card) := by
            change (alg1EnqueueLoop S u st1 cs).steps = _
            rw [henq.2.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.1]
          change (alg1ProcessQueue S st2 rest).steps =
            st.steps + ((alg1ProcessQueue S st2 rest).generated.card - st.generated.card)
          omega,
        hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.1,
        fun hnh => ?_, hih.2.2.2.2.2.2.2.2.2⟩
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hih.2.2.2.2.2.2.2.2.1 hnh
      refine ⟨r1, ?_, ?_, ?_, ?_, ?_⟩
      · have hst2_m : st2.m = st.m - (if P_ns u then rtSize S u - 1 else 0) :=
          henq.1.trans hrec.2.2.2.2.2.2.2.2.1
        change (alg1ProcessQueue S st2 rest).m = st.m - ∑ x ∈ (u :: rest).toFinset.filter P_ns,
          (rtSize S x - 1)
        have r2' : (alg1ProcessQueue S st2 rest).m =
            st2.m - ∑ x ∈ rest.toFinset.filter P_ns, (rtSize S x - 1) := r2
        rw [r2', hst2_m, hsum_ns]; omega
      · have hst2_fus : st2.fusible = st.fusible + (if P_s u then rtSize S u - 1 else 0) :=
          henq.2.2.2.1.trans hrec.2.2.2.2.2.2.2.2.2.1
        change (alg1ProcessQueue S st2 rest).fusible =
          st.fusible + ∑ x ∈ (u :: rest).toFinset.filter P_s, (rtSize S x - 1)
        have r3' : (alg1ProcessQueue S st2 rest).fusible =
            st2.fusible + ∑ x ∈ rest.toFinset.filter P_s, (rtSize S x - 1) := r3
        rw [r3', hst2_fus, hsum_s]; omega
      · intro p
        rw [r4 p, henq.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.2.2 p]
        by_cases hrest_p : ∃ w ∈ rest, rtRb S w = p ∧ HasUniqueWeinerLink S w
        · have hcons_p : ∃ w ∈ u :: rest, rtRb S w = p ∧ HasUniqueWeinerLink S w := by
            obtain ⟨w, hw, h⟩ := hrest_p; exact ⟨w, List.mem_cons_of_mem u hw, h⟩
          simp only [hrest_p, hcons_p, ↓reduceIte]
        · simp only [hrest_p, ↓reduceIte]
          by_cases hup : rtRb S u = p ∧ HasUniqueWeinerLink S u
          · have hcons_p : ∃ w ∈ u :: rest, rtRb S w = p ∧ HasUniqueWeinerLink S w :=
              ⟨u, List.mem_cons_self, hup⟩
            simp only [hup, hcons_p, and_self, ↓reduceIte]
          · have hcons_p : ¬ ∃ w ∈ u :: rest, rtRb S w = p ∧ HasUniqueWeinerLink S w := by
              rintro ⟨w, hw, hwp⟩
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact hup hwp
              · exact hrest_p ⟨w, hw', hwp⟩
            simp only [hup, hcons_p, ↓reduceIte]
      · intro v
        rw [r5 v, hn2, hrec.2.2.2.2.1, Finset.mem_union, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ((h | ⟨c, hc, rfl⟩) | ⟨w, hw, c, hc, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨u, List.mem_cons_self, c, hcs_wl c hc, rfl⟩
          · exact Or.inr ⟨w, List.mem_cons_of_mem u hw, c, hc, rfl⟩
        · rintro (h | ⟨w, hw, c, hc, rfl⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.mp hw with rfl | hw'
            · exact Or.inl (Or.inr ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc, rfl⟩)
            · exact Or.inr ⟨w, hw', c, hc, rfl⟩
      · intro v
        rw [r6 v, hn3 v, hrec.2.2.2.1]
        constructor
        · rintro ((h | ⟨c, hc, rfl, hs⟩) | ⟨w, hw, c, hc, rfl, hs⟩)
          · exact Or.inl h
          · exact Or.inr ⟨u, List.mem_cons_self, c, hcs_wl c hc, rfl, hs⟩
          · exact Or.inr ⟨w, List.mem_cons_of_mem u hw, c, hc, rfl, hs⟩
        · rintro (h | ⟨w, hw, c, hc, rfl, hs⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.mp hw with rfl | hw'
            · exact Or.inl (Or.inr ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc, rfl, hs⟩)
            · exact Or.inr ⟨w, hw', c, hc, rfl, hs⟩

/-! ## Master iteration step, Theorem 1 (`thm-correctness`), and global optimality -/

/-- Every node `v ∈ RT_{k+1}(S)` (`1 ≤ k < |S|`) has an incoming Weiner link `(u, v, c)` from
level `k`. -/
theorem exists_incoming_weinerLink {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < S.length) {v : List α} (hv : v ∈ rtLevel S (k + 1)) :
    ∃ u ∈ rtLevel S k, ∃ c ∈ weinerChars S u, v = weinerTarget S u c := by
  have hv_len : v.length = k + 1 := length_of_mem_rtLevel (by omega) hv
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil hv_ne
  have hu_len : u.length = k := by simp only [List.length_cons] at hv_len; omega
  have hvN := mem_rtNodes_of_mem_rtLevel (by omega) hv
  obtain ⟨r, hr, htake, hlast⟩ := (cons_mem_rtNodes_iff_exists_leaf (by omega) c).mp hvN
  have hu_lvl : u ∈ rtLevel S k := mem_rtLevel_iff.mpr ⟨r, hr, by rwa [← hu_len]⟩
  have huN := mem_rtNodes_of_mem_rtLevel (by omega) hu_lvl
  have hc : c ∈ weinerChars S u :=
    (mem_weinerChars_iff_exists_leaf hS huN c).mpr ⟨r, hr, htake, hlast⟩
  exact ⟨u, hu_lvl, c, hc, (weinerTarget_of_lt (by omega) c).symm⟩

/-- One iteration of Algorithm 1 preserves `Alg1Inv` if it does not halt, and otherwise satisfies
the halting postconditions needed for optimality and Theorem 2. -/
theorem alg1Iter_step {S : List α} (hS : IsNullTerminated S) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < S.length) {st : Alg1State α} (hinv : Alg1Inv S (k - 1) st)
    (hnh0 : st.halted = false) :
    let st' := alg1Iter S k st
    (st'.halted = false → Alg1Inv S k st') ∧
    (st'.halted = true →
      st'.kStar = st.kStar ∧ st'.mStar = st.mStar ∧ st'.termLevel = k ∧
      st'.mStar ≤ st'.nT ∧ st'.nT ≤ st'.mStar + 1 ∧
      (rtLevel S k).card ≤ st'.mStar ∧
      st.generated ⊆ st'.generated ∧
      (∀ v ∈ st'.generated, v ∈ st.generated ∨
        ∃ u ∈ rtLevel S k, rtHasSiblings S u ∧ ∃ c ∈ weinerChars S u, v = weinerTarget S u c) ∧
      st'.nT = (rtLevel S 1).card +
        (st'.generated.filter fun v => rtHasRightSibling S v).card ∧
      st'.steps ≤ (rtLevel S 1).card + 1 + st'.generated.card +
        (st'.generated.filter fun v => v.length ≤ k).card + (rtLevel S 1).card + k) := by
  have hk_eq : (k - 1) + 1 = k := by omega
  have hp1 := alg1Phase1_spec hS hk1 hkn hinv
  let st1 := alg1Phase1 S st
  have hQ_sub : ∀ u ∈ st.Q, u ∈ rtLevel S k := fun u hu => hk_eq ▸ (hinv.q_mem u).mp hu |>.1
  have hQ_toFinset : st.Q.toFinset = (rtLevel S k).filter (fun u => rtHasSiblings S u) := by
    ext u; rw [List.mem_toFinset, Finset.mem_filter, hinv.q_mem u, hk_eq]
  have hgen_fresh : ∀ u ∈ st.Q, ∀ c ∈ weinerChars S u, weinerTarget S u c ∉ st1.generated := by
    intro u hu c _ hmem
    rw [hp1.2.2.2.2.2.1, hinv.gen_eq] at hmem
    obtain ⟨j, hj1, hjk, w, hw, _, d, _, hveq⟩ := hmem
    have hu_len : u.length = k := length_of_mem_rtLevel (by omega) (hQ_sub u hu)
    have hw_len : w.length = j := length_of_mem_rtLevel (by omega) hw
    have h1 : (weinerTarget S u c).length = k + 1 := by
      rw [weinerTarget_of_lt (by omega), List.length_cons, hu_len]
    have h2 : (weinerTarget S w d).length = j + 1 := by
      rw [weinerTarget_of_lt (by omega), List.length_cons, hw_len]
    have hlen_eq : (weinerTarget S u c).length = (weinerTarget S w d).length :=
      congrArg List.length hveq
    omega
  have hm_ge : ∑ u ∈ st.Q.toFinset.filter (fun u => ∃ c ∈ weinerChars S u,
      HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)),
      (rtSize S u - 1) ≤ st1.m := by
    rw [hp1.2.2.2.2.2.2.2.2.2.1]
    have hle : ∑ u ∈ st.Q.toFinset.filter (fun u => ∃ c ∈ weinerChars S u,
        HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)),
        (rtSize S u - 1) ≤ ∑ u ∈ st.Q.toFinset, rtSize S u := by
      calc _ ≤ ∑ u ∈ st.Q.toFinset.filter (fun u => ∃ c ∈ weinerChars S u,
              HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c)),
              rtSize S u := Finset.sum_le_sum fun u _ => Nat.sub_le _ _
        _ ≤ ∑ u ∈ st.Q.toFinset, rtSize S u :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [hQ_toFinset] at hle ⊢
    omega
  let st1_empty : Alg1State α := { st1 with Q := [] }
  have hpq := alg1ProcessQueue_spec hkn st1_empty st.Q hinv.q_nodup hQ_sub hgen_fresh
    (fun _ _ _ _ => List.not_mem_nil) List.nodup_nil (hp1.2.2.2.2.2.2.1.trans hnh0)
    (by rw [hp1.1, hp1.2.2.1, ← hk_eq, ← hinv.nT_eq]; exact hinv.nT_le_mStar)
    (by rw [hp1.1, hp1.2.2.2.2.2.1, ← hk_eq, ← hinv.nT_eq]; exact hinv.nT_eq_sigma_add_m1)
    hm_ge
  let st2 := alg1ProcessQueue S st1_empty st.Q
  -- Telescoping bound on `st2.steps`!
  have hsteps_st2 : st2.steps ≤ (rtLevel S 1).card + 1 + st2.generated.card +
      (st2.generated.filter fun v => v.length ≤ k).card + (rtLevel S 1).card + (k - 1) := by
    have hsub_gen : st.generated ⊆ st2.generated := hp1.2.2.2.2.2.1 ▸ hpq.2.2.2.1
    have hcard_le : st.generated.card ≤ st2.generated.card := Finset.card_le_card hsub_gen
    have hst2_steps : st2.steps =
        st.steps + st.Q.length + (st2.generated.card - st.generated.card) := by
      change (alg1ProcessQueue S st1_empty st.Q).steps = _
      rw [hpq.2.2.2.2.2.1, show st1_empty.steps = st1.steps from rfl,
        hp1.2.2.2.2.2.2.2.2.1, show st1_empty.generated = st1.generated from rfl,
        hp1.2.2.2.2.2.1]
    have hinv_s := hinv.steps_le
    by_cases hk0 : k - 1 = 0
    · have hk1' : k = 1 := by omega
      have hQ_le : st.Q.length ≤ (rtLevel S 1).card := by
        rw [← List.toFinset_card_of_nodup hinv.q_nodup, hQ_toFinset, hk1']
        exact Finset.card_le_card (Finset.filter_subset _ _)
      have hfilt_le : (st.generated.filter fun v => v.length ≤ k - 1).card ≤
          (st2.generated.filter fun v => v.length ≤ k).card :=
        Finset.card_le_card fun v hv => by
          rw [Finset.mem_filter] at hv ⊢; exact ⟨hsub_gen hv.1, by omega⟩
      simp only [hk0, ↓reduceIte] at hinv_s hfilt_le
      omega
    · simp only [hk0, ↓reduceIte] at hinv_s
      have hQ_sub_gen : st.Q.toFinset ⊆ st.generated.filter (fun v => v.length = k) := by
        intro v hv
        rw [hQ_toFinset, Finset.mem_filter] at hv
        rw [Finset.mem_filter]
        refine ⟨?_, length_of_mem_rtLevel (by omega) hv.1⟩
        obtain ⟨u, hu, c, hc, hveq⟩ :=
          exists_incoming_weinerLink hS (by omega : 1 ≤ k - 1) (by omega) (hk_eq.symm ▸ hv.1)
        have hu_len : u.length = k - 1 := length_of_mem_rtLevel (by omega) hu
        have hcy : c :: u ∈ rtLevel S ((k - 1) + 1) := by
          rw [weinerTarget_of_lt (by omega)] at hveq; exact hveq ▸ (hk_eq.symm ▸ hv.1)
        have hu_sib : rtHasSiblings S u := by
          rw [weinerTarget_of_lt (by omega)] at hveq
          exact rtHasSiblings_of_weinerTarget (by omega) (by omega) hu hcy (hveq ▸ hv.2)
        exact (hinv.gen_eq v).mpr ⟨k - 1, by omega, le_rfl, u, hu, hu_sib, c, hc, hveq⟩
      have hdisj_len : Disjoint (st.generated.filter fun v => v.length ≤ k - 1)
          (st.generated.filter fun v => v.length = k) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        rw [Finset.mem_filter] at h1 h2; omega
      have hunion_sub : (st.generated.filter fun v => v.length ≤ k - 1) ∪
          (st.generated.filter fun v => v.length = k) ⊆
          st2.generated.filter fun v => v.length ≤ k := by
        intro v hv
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hv
        rw [Finset.mem_filter]
        rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hsub_gen h1, by omega⟩
        · exact ⟨hsub_gen h1, by omega⟩
      have hfilt_add : (st.generated.filter fun v => v.length ≤ k - 1).card + st.Q.length ≤
          (st2.generated.filter fun v => v.length ≤ k).card := by
        calc _ ≤ (st.generated.filter fun v => v.length ≤ k - 1).card +
                (st.generated.filter fun v => v.length = k).card := by
              rw [← List.toFinset_card_of_nodup hinv.q_nodup]
              exact Nat.add_le_add_left (Finset.card_le_card hQ_sub_gen) _
          _ = ((st.generated.filter fun v => v.length ≤ k - 1) ∪
                (st.generated.filter fun v => v.length = k)).card :=
              (Finset.card_union_of_disjoint hdisj_len).symm
          _ ≤ (st2.generated.filter fun v => v.length ≤ k).card := Finset.card_le_card hunion_sub
      omega
  by_cases hhalt2 : st2.halted = true
  · rw [alg1Iter_of_halted S k st hhalt2]
    change ({ st2 with termLevel := k }.halted = false → _) ∧
      ({ st2 with termLevel := k }.halted = true → _)
    constructor
    · intro h; simp [hhalt2] at h
    · intro _
      obtain ⟨hh1, hh2⟩ := hpq.2.2.2.2.2.2.2.2.2 hhalt2
      refine ⟨hpq.1.trans hp1.2.1, hpq.2.1.trans hp1.2.2.1, rfl, hh1, hh2, ?_,
        hp1.2.2.2.2.2.1 ▸ hpq.2.2.2.1,
        fun v hv => (hpq.2.2.2.2.1 v hv).elim
          (fun h => Or.inl (hp1.2.2.2.2.2.1 ▸ h))
          (fun ⟨u, huQ, c, hc, heq⟩ =>
            Or.inr ⟨u, hQ_sub u huQ, ((hinv.q_mem u).mp huQ).2, c, hc, heq⟩),
        hpq.2.2.2.2.2.2.1, by
          change st2.steps ≤ (rtLevel S 1).card + 1 + st2.generated.card +
            (st2.generated.filter fun v => v.length ≤ k).card + (rtLevel S 1).card + k
          omega⟩
      rw [hpq.2.1, hp1.2.2.1, ← hk_eq, ← hinv.nT_eq]
      exact hinv.nT_le_mStar
  · have hnh2 : st2.halted = false := Bool.eq_false_iff.mpr hhalt2
    obtain ⟨r_nT, r_m, r_fus, r_F, r_gen, r_Q⟩ := hpq.2.2.2.2.2.2.2.2.1 hnh2
    have hm_eq_k : st2.m = reducedEdgeCount S k := by
      rw [r_m, show st1_empty.m = st1.m from rfl, hp1.2.2.2.2.2.2.2.2.2.1,
        lem_sumOfWeights hS hk1 (by omega)]
      have hsplit : ∑ u ∈ rtLevel S k, nodeWeight S u =
          (∑ u ∈ (rtLevel S k).filter (fun u => ¬ rtHasSiblings S u), nodeWeight S u) +
          (∑ u ∈ (rtLevel S k).filter (fun u => rtHasSiblings S u), nodeWeight S u) := by
        rw [add_comm, Finset.sum_filter_add_sum_filter_not]
      rw [hsplit, hQ_toFinset]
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
        · obtain ⟨c, hc, h1, h2⟩ := hcond
          have hex : ∃ c ∈ weinerChars S u,
              HasUniqueWeinerLink S u ∧ ¬ rtHasSiblings S (weinerTarget S u c) := ⟨c, hc, h1, h2⟩
          simp only [hex, ↓reduceIte, nodeWeight_eq_one_of_unique hc h1 h2]
          omega
        · simp only [hcond, ↓reduceIte, nodeWeight_eq_rtSize_of_not hcond, Nat.add_zero]
      omega
    have hQ_mem_k : ∀ v, v ∈ st2.Q ↔ v ∈ rtLevel S (k + 1) ∧ rtHasSiblings S v := by
      intro v; rw [r_Q v]; simp only [st1_empty, List.not_mem_nil, false_or]
      constructor
      · rintro ⟨u, huQ, c, hc, rfl, hs⟩
        have hu_lvl := hQ_sub u huQ
        have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu_lvl
        have hvN := (mem_weinerChars_iff.mp hc).2
        have hv_len : (weinerTarget S u c).length = k + 1 := by
          rw [weinerTarget_of_lt (by omega), List.length_cons, hu_len]
        exact ⟨hv_len ▸ mem_rtLevel_of_mem_rtNodes hvN, hs⟩
      · rintro ⟨hv_lvl, hv_sib⟩
        obtain ⟨u, hu_lvl, c, hc, hveq⟩ := exists_incoming_weinerLink hS hk1 hkn hv_lvl
        have hu_len : u.length = k := length_of_mem_rtLevel (by omega) hu_lvl
        have hcy : c :: u ∈ rtLevel S (k + 1) := by
          rw [weinerTarget_of_lt (by omega)] at hveq; exact hveq ▸ hv_lvl
        have hu_sib : rtHasSiblings S u := by
          rw [weinerTarget_of_lt (by omega)] at hveq
          exact rtHasSiblings_of_weinerTarget hk1 hkn hu_lvl hcy (hveq ▸ hv_sib)
        exact ⟨u, (hinv.q_mem u).mpr ⟨hk_eq.symm ▸ hu_lvl, hu_sib⟩, c, hc, hveq, hv_sib⟩
    have hgen_k : ∀ v, v ∈ st2.generated ↔
        ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ u ∈ rtLevel S j, rtHasSiblings S u ∧
          ∃ c ∈ weinerChars S u, v = weinerTarget S u c := by
      intro v
      rw [r_gen v, show st1_empty.generated = st.generated from hp1.2.2.2.2.2.1, hinv.gen_eq v]
      constructor
      · rintro (⟨j, hj1, hjk, u, hu, hs, c, hc, hveq⟩ | ⟨u, huQ, c, hc, hveq⟩)
        · exact ⟨j, hj1, by omega, u, hu, hs, c, hc, hveq⟩
        · exact ⟨k, hk1, le_rfl, u, hQ_sub u huQ, ((hinv.q_mem u).mp huQ).2, c, hc, hveq⟩
      · rintro ⟨j, hj1, hjk, u, hu, hs, c, hc, hveq⟩
        rcases eq_or_lt_of_le hjk with rfl | hlt
        · exact Or.inr ⟨u, (hinv.q_mem u).mpr ⟨hk_eq.symm ▸ hu, hs⟩, c, hc, hveq⟩
        · exact Or.inl ⟨j, hj1, by omega, u, hu, hs, c, hc, hveq⟩
    have hnT_eq_k : st2.nT = (rtLevel S (k + 1)).card := by
      rw [hpq.2.2.2.2.2.2.1]
      have hsplit_m1 : st2.generated.filter (fun v => rtHasRightSibling S v) =
          st.generated.filter (fun v => rtHasRightSibling S v) ∪
          (rtLevel S (k + 1)).filter (fun v => rtHasRightSibling S v) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_union, hgen_k v, hinv.gen_eq v]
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
      have hdisj_m1 : Disjoint (st.generated.filter fun v => rtHasRightSibling S v)
          ((rtLevel S (k + 1)).filter fun v => rtHasRightSibling S v) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        obtain ⟨j, _, hjk, u, hu, _, c, _, rfl⟩ := (hinv.gen_eq v).mp (Finset.mem_filter.mp hv1).1
        have hu_len : u.length = j := length_of_mem_rtLevel (by omega) hu
        have hl1 : (weinerTarget S u c).length = j + 1 := by
          rw [weinerTarget_of_lt (by omega), List.length_cons, hu_len]
        have hl2 : (weinerTarget S u c).length = k + 1 :=
          length_of_mem_rtLevel (by omega) (Finset.mem_filter.mp hv2).1
        omega
      rw [hsplit_m1, Finset.card_union_of_disjoint hdisj_m1, ← Nat.add_assoc,
        ← hinv.nT_eq_sigma_add_m1, hinv.nT_eq, hk_eq, card_rtLevel_succ_eq_add_hasRightSibling hkn]
    have hfus_eq_k : st2.fusible = ∑ z ∈ fusibleNodes S k, (rtSize S z - 1) := by
      rw [r_fus, show st1_empty.fusible = 0 from hp1.2.2.2.1, zero_add, hQ_toFinset]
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
      by_cases hq : ∃ u ∈ st.Q, rtRb S u = p ∧ HasUniqueWeinerLink S u
      · simp only [hq, ↓reduceIte, true_iff]
        obtain ⟨u, huQ, hrb, hu_wl⟩ := hq
        exact ⟨hk_ne, u, hQ_sub u huQ, hrb, hu_wl⟩
      · simp only [hq, ↓reduceIte]
        change st1.F p = true ↔ _
        rw [hp1.2.2.2.2.2.2.2.2.2.2 p]
        exact ⟨fun ⟨u, hu, _, hrb, hu_wl⟩ => ⟨hk_ne, u, hu, hrb, hu_wl⟩,
          fun ⟨_, u, hu, hrb, hu_wl⟩ => ⟨u, hu,
            fun hs => hq ⟨u, (hinv.q_mem u).mpr ⟨hk_eq.symm ▸ hu, hs⟩, hrb, hu_wl⟩, hrb, hu_wl⟩⟩
    have hk_ne : k ≠ 0 := by omega
    have hnT_le_mk : st2.nT ≤ reducedEdgeCount S k :=
      hnT_eq_k ▸ card_rtLevel_succ_le_reducedEdgeCount hS hk1 hkn
    have hprev_best : ∀ j, 1 ≤ j → j ≤ k - 1 → st2.mStar ≤ reducedEdgeCount S j := by
      intro j hj1 hjk
      rw [hpq.2.1, hp1.2.2.1]
      have hkm1_ne : k - 1 ≠ 0 := by omega
      have hb := hinv.best_eq
      simp only [hkm1_ne, ↓reduceIte] at hb
      exact hb.2.2.2 j hj1 hjk
    have hst3_mk : ∀ (kS mS : ℕ),
        kS = (if st2.m < st2.mStar then k else st2.kStar) →
        mS = (if st2.m < st2.mStar then st2.m else st2.mStar) →
        (1 ≤ kS ∧ kS ≤ k ∧ mS = reducedEdgeCount S kS ∧
          ∀ j, 1 ≤ j → j ≤ k → mS ≤ reducedEdgeCount S j) ∧ st2.nT ≤ mS := by
      intro kS mS hkS hmS
      by_cases hlt : st2.m < st2.mStar
      · simp only [hlt, ↓reduceIte] at hkS hmS
        subst hkS; subst hmS
        refine ⟨⟨hk1, le_rfl, hm_eq_k, fun j hj1 hjk => ?_⟩, hm_eq_k ▸ hnT_le_mk⟩
        rcases eq_or_lt_of_le hjk with rfl | hjlt
        · exact le_of_eq hm_eq_k
        · exact (le_of_lt hlt).trans (hprev_best j hj1 (by omega))
      · simp only [hlt, ↓reduceIte] at hkS hmS
        subst hkS; subst hmS
        refine ⟨?_, r_nT⟩
        by_cases hk0 : k - 1 = 0
        · have hk1' : k = 1 := by omega
          subst hk1'
          have hb := hinv.best_eq
          simp only [Nat.sub_self, ↓reduceIte] at hb
          have hm1_le := reducedEdgeCount_le_length hS le_rfl (by omega : 1 ≤ S.length)
          have hms : st2.mStar = S.length := by rw [hpq.2.1, hp1.2.2.1, hb.2]
          have hks : st2.kStar = 1 := by rw [hpq.1, hp1.2.1, hb.1]
          have hm1_eq : reducedEdgeCount S 1 = S.length := by omega
          refine ⟨by omega, by rw [hks], by rw [hks, hms, hm1_eq], fun j hj1 hj2 => ?_⟩
          have hj_eq : j = 1 := by omega
          subst hj_eq; omega
        · have hb := hinv.best_eq
          simp only [hk0, ↓reduceIte] at hb
          rw [hpq.1, hp1.2.1, hpq.2.1, hp1.2.2.1]
          refine ⟨hb.1, by omega, hb.2.2.1, fun j hj1 hjk => ?_⟩
          rcases eq_or_lt_of_le hjk with rfl | hjlt
          · have hms_eq : st2.mStar = st.mStar := hpq.2.1.trans hp1.2.2.1
            omega
          · exact hb.2.2.2 j hj1 (by omega)
    by_cases hlt : st2.m < st2.mStar
    · rw [alg1Iter_of_not_halted_lt S k st hnh2 hlt]
      let st3 : Alg1State α :=
        { st2 with steps := st2.steps + 1, termLevel := k, kStar := k, mStar := st2.m }
      change (st3.halted = false → Alg1Inv S k st3) ∧ (st3.halted = true → _)
      have hbm := hst3_mk k st2.m (by simp [hlt]) (by simp [hlt])
      constructor
      · intro _
        exact
          { q_nodup := hpq.2.2.2.2.2.2.2.1
            q_mem := hQ_mem_k
            nT_eq := hnT_eq_k
            m_eq := by simp [st3, hk_ne, hm_eq_k]
            fusible_eq := by simp [st3, hk_ne, hfus_eq_k]
            f_eq := hF_eq_k
            best_eq := by simp only [st3, hk_ne, ↓reduceIte]; exact hbm.1
            nT_le_mStar := hbm.2
            gen_eq := hgen_k
            nT_eq_sigma_add_m1 := hpq.2.2.2.2.2.2.1
            steps_le := by simp only [st3, hk_ne, ↓reduceIte]; omega
            termLevel_eq := rfl }
      · intro hh; simp [st3, hnh2] at hh
    · rw [alg1Iter_of_not_halted_ge S k st hnh2 hlt]
      let st3 : Alg1State α := { st2 with steps := st2.steps + 1, termLevel := k }
      change (st3.halted = false → Alg1Inv S k st3) ∧ (st3.halted = true → _)
      have hbm := hst3_mk st2.kStar st2.mStar (by simp [hlt]) (by simp [hlt])
      constructor
      · intro _
        exact
          { q_nodup := hpq.2.2.2.2.2.2.2.1
            q_mem := hQ_mem_k
            nT_eq := hnT_eq_k
            m_eq := by simp [st3, hk_ne, hm_eq_k]
            fusible_eq := by simp [st3, hk_ne, hfus_eq_k]
            f_eq := hF_eq_k
            best_eq := by simp only [st3, hk_ne, ↓reduceIte]; exact hbm.1
            nT_le_mStar := hbm.2
            gen_eq := hgen_k
            nT_eq_sigma_add_m1 := hpq.2.2.2.2.2.2.1
            steps_le := by simp only [st3, hk_ne, ↓reduceIte]; omega
            termLevel_eq := rfl }
      · intro hh; simp [st3, hnh2] at hh

/-- Inductive invariant for `alg1RunUpTo S k`: whenever Algorithm 1 has not halted by level `k`
(`k < |S|`), `Alg1Inv S k (alg1RunUpTo S k)` holds. -/
theorem alg1RunUpTo_inv {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length)
    {k : ℕ} (hk : k < S.length) (hnh : (alg1RunUpTo S k).halted = false) :
    Alg1Inv S k (alg1RunUpTo S k) := by
  induction k with
  | zero => rw [alg1RunUpTo_zero]; exact alg1Init_inv hS h2
  | succ k ih =>
    have hprev_nh : (alg1RunUpTo S k).halted = false := by
      cases h' : (alg1RunUpTo S k).halted
      · rfl
      · have : (alg1RunUpTo S (k + 1)).halted = true := by
          rw [alg1RunUpTo_succ_of_halted S k h', h']
        rw [this] at hnh; simp at hnh
    rw [alg1RunUpTo_succ_of_not_halted S k hprev_nh] at hnh ⊢
    exact (alg1Iter_step hS (by omega) hk (ih (by omega) hprev_nh) hprev_nh).1 hnh

/-- **Theorem 1 (`thm-correctness`, `main.tex:734-745`)**:
For any null-terminated string `S` of length `≥ 2` and any outer-loop iteration `1 ≤ k < |S|`:
1. Before iteration `k` (when not yet halted), `Q` contains exactly the nodes of `RT_k(S)` that
   have siblings.
2. After iteration `k` (when it completes without halting), `m = m_k = reducedEdgeCount S k`.
3. Before iteration `k` (when not yet halted), `n_T = |RT_k(S)|`. -/
theorem thm_correctness {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < S.length) :
    ((alg1RunUpTo S (k - 1)).halted = false →
      (∀ u, u ∈ (alg1RunUpTo S (k - 1)).Q ↔ u ∈ rtLevel S k ∧ rtHasSiblings S u) ∧
      (alg1RunUpTo S (k - 1)).nT = (rtLevel S k).card) ∧
    ((alg1RunUpTo S k).halted = false →
      (alg1RunUpTo S k).m = reducedEdgeCount S k) := by
  have hk_eq : (k - 1) + 1 = k := by omega
  constructor
  · intro hnh
    have hinv := alg1RunUpTo_inv hS h2 (by omega : k - 1 < S.length) hnh
    exact ⟨fun u => hk_eq ▸ hinv.q_mem u, hk_eq ▸ hinv.nT_eq⟩
  · intro hnh
    have hinv := alg1RunUpTo_inv hS h2 hkn hnh
    have hk_ne : k ≠ 0 := by omega
    simpa [hk_ne] using hinv.m_eq

/-- **Correctness of early termination and optimality of Algorithm 1 (`main.tex:831-840`)**:
For every null-terminated string `S`, `alg1Order S` solves the de Bruijn graph edge minimization
problem (`IsOptimalOrder S (alg1Order S)`). -/
theorem alg1Order_isOptimalOrder {S : List α} (hS : IsNullTerminated S) :
    IsOptimalOrder S (alg1Order S) := by
  by_cases h2 : 2 ≤ S.length
  · have hhalted_opt : ∀ k < S.length, (alg1RunUpTo S k).halted = true →
        IsOptimalOrder S (alg1RunUpTo S k).kStar := by
      intro k hk hh
      induction k with
      | zero => simp at hh
      | succ k ih =>
        by_cases hprev : (alg1RunUpTo S k).halted = true
        · rw [alg1RunUpTo_succ_of_halted S k hprev]
          exact ih (by omega) hprev
        · have hprev_nh : (alg1RunUpTo S k).halted = false := Bool.eq_false_iff.mpr hprev
          have hinv := alg1RunUpTo_inv hS h2 (by omega) hprev_nh
          rw [alg1RunUpTo_succ_of_not_halted S k hprev_nh] at hh ⊢
          have hst := (alg1Iter_step hS (by omega) hk hinv hprev_nh).2 hh
          have hnT_le_lvl : (alg1Iter S (k + 1) (alg1RunUpTo S k)).nT ≤
              (rtLevel S (k + 2)).card := by
            rw [hst.2.2.2.2.2.2.2.2.1]
            have hsub : (alg1Iter S (k + 1) (alg1RunUpTo S k)).generated.filter
                (fun v => rtHasRightSibling S v) ⊆
                (alg1RunUpTo S k).generated.filter (fun v => rtHasRightSibling S v) ∪
                (rtLevel S (k + 2)).filter (fun v => rtHasRightSibling S v) := by
              intro v hv
              rw [Finset.mem_filter] at hv
              rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
              rcases hst.2.2.2.2.2.2.2.1 v hv.1 with hprev_g | ⟨u, hu, _, c, hc, rfl⟩
              · exact Or.inl ⟨hprev_g, hv.2⟩
              · right
                have hu_len : u.length = k + 1 := length_of_mem_rtLevel (by omega) hu
                have hvN := (mem_weinerChars_iff.mp hc).2
                have hv_len : (weinerTarget S u c).length = k + 2 := by
                  rw [weinerTarget_of_lt (by omega), List.length_cons, hu_len]
                exact ⟨hv_len ▸ mem_rtLevel_of_mem_rtNodes hvN, hv.2⟩
            have hcard_le := Finset.card_le_card hsub
            have hunion_le := Finset.card_union_le
              ((alg1RunUpTo S k).generated.filter (fun v => rtHasRightSibling S v))
              ((rtLevel S (k + 2)).filter (fun v => rtHasRightSibling S v))
            have hprev_nT := hinv.nT_eq_sigma_add_m1
            rw [hinv.nT_eq] at hprev_nT
            have hcard_succ := card_rtLevel_succ_eq_add_hasRightSibling (S := S) (k := k + 1) hk
            change (rtLevel S (k + 2)).card = (rtLevel S (k + 1)).card +
              ((rtLevel S (k + 2)).filter fun v => rtHasRightSibling S v).card at hcard_succ
            omega
          have hge_all_tail : ∀ j, k + 1 ≤ j → j ≤ S.length →
              (alg1Iter S (k + 1) (alg1RunUpTo S k)).mStar ≤ reducedEdgeCount S j := by
            intro j hj1 hjn
            rcases eq_or_lt_of_le hj1 with rfl | hjlt
            · exact hst.2.2.2.1.trans (hnT_le_lvl.trans
                (card_rtLevel_succ_le_reducedEdgeCount hS (by omega) hk))
            · exact hst.2.2.2.1.trans (hnT_le_lvl.trans
                ((card_rtLevel_le_of_le (by omega) hjn).trans
                  (card_rtLevel_le_reducedEdgeCount hS (by omega) hjn)))
          rw [hst.1, isOptimalOrder_iff]
          by_cases hk0 : k = 0
          · subst hk0
            have hb := hinv.best_eq
            simp only [↓reduceIte] at hb
            have hms : (alg1Iter S 1 (alg1RunUpTo S 0)).mStar = S.length := by
              rw [hst.2.1, hb.2]
            rw [hb.1]
            refine ⟨le_rfl, by omega, fun j hj1 hjn => ?_⟩
            calc reducedEdgeCount S 1 ≤ S.length :=
                  reducedEdgeCount_le_length hS le_rfl (by omega)
              _ = (alg1Iter S 1 (alg1RunUpTo S 0)).mStar := hms.symm
              _ ≤ reducedEdgeCount S j := hge_all_tail j hj1 hjn
          · have hb := hinv.best_eq
            simp only [hk0, ↓reduceIte] at hb
            refine ⟨hb.1, by omega, fun j hj1 hjn => ?_⟩
            rw [← hb.2.2.1]
            by_cases hjk : j ≤ k
            · exact hb.2.2.2 j hj1 hjk
            · rw [← hst.2.1]
              exact hge_all_tail j (by omega) hjn
    rw [alg1Order_eq_kStar, alg1Run_eq_runUpTo]
    by_cases hh : (alg1RunUpTo S (S.length - 1)).halted = true
    · exact hhalted_opt (S.length - 1) (by omega) hh
    · have hnh : (alg1RunUpTo S (S.length - 1)).halted = false := Bool.eq_false_iff.mpr hh
      have hinv := alg1RunUpTo_inv hS h2 (by omega) hnh
      have hne0 : S.length - 1 ≠ 0 := by omega
      have hb := hinv.best_eq
      simp only [hne0, ↓reduceIte] at hb
      rw [isOptimalOrder_iff]
      refine ⟨hb.1, by omega, fun j hj1 hjn => ?_⟩
      rcases eq_or_lt_of_le hjn with rfl | hjlt
      · rw [← hb.2.2.1, reducedEdgeCount_length hS, hb.2.2.1]
        exact reducedEdgeCount_le_length hS hb.1 (by omega)
      · rw [← hb.2.2.1]
        exact hb.2.2.2 j hj1 (by omega)
  · have hlen1 : S.length = 1 := by have := hS.length_pos; omega
    have hord : alg1Order S = 1 := by
      rw [alg1Order_eq_kStar, alg1Run_eq_runUpTo, hlen1]; simp
    rw [hord, isOptimalOrder_iff]
    refine ⟨le_rfl, by omega, fun j hj1 hjn => ?_⟩
    have hj_eq : j = 1 := by omega
    subst hj_eq; exact le_rfl

end Papers.arxiv_1911_00044
