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
import Mathlib.Data.Finset.Card

/-!
# Worst-Case `O(m*)` Time Complexity of Algorithm 1 (Theorem 2, `arXiv:1911.00044`)

This module proves Theorem 2 (`thm-time complexity`, `main.tex:842-928`) via the four-way partition
`M = M₁ ⊔ M₂ ⊔ M₃ ⊔ M₄` of Table 1 (`main.tex:869-888`):

* `alg1Run_spec`: unified termination postcondition of `alg1Run S`.
* `alg1M1`, `alg1M2`, `alg1M3`, `alg1M4`: the four disjoint subsets of generated Weiner-link
  targets `M = (alg1Run S).generated`, each proved to have cardinality `≤ m*`.
* `thm_time_complexity_generated_card`: `|M| ≤ 4 * m*`.
* `thm_time_complexity_steps`: `(alg1Run S).steps ≤ 12 * m*` (explicit constant for `O(m*)`).
-/

public section

namespace Papers.arxiv_1911_00044

open Cslib.Algorithms.Lean.BurrowsWheeler

variable {α : Type*} [LinearOrder α]

/-! ## Level growth and suffix-closure helpers -/

/-- For a null-terminated string `S` with `2 ≤ |S|`, level `k` (`1 ≤ k ≤ |S|`) has at least `k`
nodes. -/
theorem level_le_card_rtLevel {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ S.length) :
    k ≤ (rtLevel S k).card := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hkpos
    · have hk0 : k = 0 := h0.symm
      subst hk0
      change 1 ≤ (rtLevel S 1).card
      have := two_le_card_rtLevel_one hS h2; omega
    · by_cases hfull : (rtLevel S k).card = S.length
      · have hle : (rtLevel S k).card ≤ (rtLevel S (k + 1)).card :=
          card_rtLevel_le_of_le (by omega) hkn
        omega
      · have hlt_n : (rtLevel S k).card < S.length := by
          have := card_rtLevel_le_length hS (by omega : k ≤ S.length); omega
        have hstep := card_rtLevel_lt_succ_of_lt_length hS (by omega) hlt_n
        have hih := ih hkpos (by omega)
        omega

/-- Every rotation-trie node `φ ∈ RT(S)` of length `≤ k ≤ |S|` is a suffix of some node
`θ ∈ RT_k(S)`. -/
theorem exists_rtLevel_isSuffix {S : List α} (hS : IsNullTerminated S)
    {k : ℕ} (hkn : k ≤ S.length) {φ : List α} (hφ : φ ∈ rtNodes S) (hφk : φ.length ≤ k) :
    ∃ θ ∈ rtLevel S k, φ <:+ θ := by
  obtain ⟨r, hr, htake⟩ := mem_rtLevel_iff.mp (mem_rtLevel_of_mem_rtNodes hφ)
  have hr_len : r.length = S.length := length_of_mem_bwtMatrix hr
  obtain ⟨i, _, rfl⟩ := (mem_bwtMatrix_iff_exists_rotate hS).mp hr
  let d : ℕ := k - φ.length
  let r' : List α := (S.rotate i).rotate (S.length - d)
  have hr'_mem : r' ∈ bwtMatrix S := by
    refine (mem_bwtMatrix_iff_exists_rotate hS).mpr
      ⟨(i + (S.length - d)) % S.length, Nat.mod_lt _ hS.length_pos, ?_⟩
    simp [r', List.rotate_rotate, List.rotate_mod]
  have hsd_le : S.length - d ≤ (S.rotate i).length := by rw [hr_len]; exact Nat.sub_le _ _
  have hr'_eq : r' = (S.rotate i).drop (S.length - d) ++ (S.rotate i).take (S.length - d) := by
    simpa [r'] using List.rotate_eq_drop_append_take hsd_le
  have hdrop_len : ((S.rotate i).drop (S.length - d)).length = d := by
    rw [List.length_drop, hr_len]; omega
  have hφ_le_sd : φ.length ≤ S.length - d := by omega
  have hθ_eq : r'.take k = (S.rotate i).drop (S.length - d) ++ φ := by
    rw [hr'_eq, List.take_append, hdrop_len, List.take_of_length_le (by rw [hdrop_len]; omega),
      show k - d = φ.length by omega, List.take_take, Nat.min_eq_left hφ_le_sd, htake]
  refine ⟨r'.take k, mem_rtLevel_iff.mpr ⟨r', hr'_mem, rfl⟩, ?_⟩
  rw [hθ_eq]
  exact List.suffix_append _ _

/-- If `φ ∈ RT(S)` has `1 ≤ φ.length` and has no siblings, then no node `ψ ∈ RT(S)` having `φ`
as a suffix can have siblings (contrapositive iteration of `rtHasSiblings_of_weinerTarget`). -/
theorem not_rtHasSiblings_of_suffix {S : List α} {φ ψ : List α}
    (hψ : ψ ∈ rtNodes S) (hφ_pos : 1 ≤ φ.length) (hsuf : φ <:+ ψ) (hns : ¬ rtHasSiblings S φ) :
    ¬ rtHasSiblings S ψ := by
  obtain ⟨p, rfl⟩ := hsuf
  induction p with
  | nil => simpa using hns
  | cons c p ih =>
    have hlen_le : (c :: (p ++ φ)).length ≤ S.length := length_le_of_mem_rtNodes hψ
    have hp_len_lt : (p ++ φ).length < S.length := by
      simp only [List.length_cons] at hlen_le; omega
    obtain ⟨r, hr, htake, _⟩ := (cons_mem_rtNodes_iff_exists_leaf hp_len_lt c).mp hψ
    have hu_lvl : p ++ φ ∈ rtLevel S (p ++ φ).length :=
      mem_rtLevel_iff.mpr ⟨r, hr, htake⟩
    have huN : p ++ φ ∈ rtNodes S := mem_rtNodes_of_mem_rtLevel (by omega) hu_lvl
    have hcu_lvl : c :: (p ++ φ) ∈ rtLevel S ((p ++ φ).length + 1) := by
      simpa [List.length_cons] using mem_rtLevel_of_mem_rtNodes hψ
    have hu_ns : ¬ rtHasSiblings S (p ++ φ) := ih huN
    intro hcu_sib
    have hu_pos : 1 ≤ (p ++ φ).length := by simp only [List.length_append]; omega
    exact hu_ns (rtHasSiblings_of_weinerTarget hu_pos hp_len_lt hu_lvl hcu_lvl hcu_sib)

/-! ## Unified termination specification of `alg1Run` -/

/-- Termination postcondition of `alg1Run S` for any null-terminated string `S` with `2 ≤ |S|`,
unifying early halting (`halted = true`) and full loop completion (`halted = false`). -/
theorem alg1Run_spec {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length) :
    let st := alg1Run S
    let k := st.termLevel
    1 ≤ k ∧ k < S.length ∧
    st.mStar = reducedEdgeCount S (alg1Order S) ∧
    (rtLevel S k).card ≤ st.mStar ∧
    st.nT ≤ st.mStar + 1 ∧
    st.nT = (rtLevel S 1).card + (st.generated.filter fun v => rtHasRightSibling S v).card ∧
    (∀ v ∈ st.generated,
      ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ u ∈ rtLevel S j, rtHasSiblings S u ∧
        ∃ c ∈ weinerChars S u, v = weinerTarget S u c) ∧
    (∀ j, 2 ≤ j → j ≤ k → ∀ v ∈ rtLevel S j, rtHasSiblings S v → v ∈ st.generated) ∧
    st.steps ≤ (rtLevel S 1).card + 1 + st.generated.card +
      (st.generated.filter fun v => v.length ≤ k).card + (rtLevel S 1).card + k := by
  have hrun_up : ∀ n, 1 ≤ n → n < S.length →
      let st := alg1RunUpTo S n
      let k := st.termLevel
      1 ≤ k ∧ k ≤ n ∧
      st.mStar = reducedEdgeCount S st.kStar ∧
      (rtLevel S k).card ≤ st.mStar ∧
      st.nT ≤ st.mStar + 1 ∧
      st.nT = (rtLevel S 1).card + (st.generated.filter fun v => rtHasRightSibling S v).card ∧
      (∀ v ∈ st.generated,
        ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ u ∈ rtLevel S j, rtHasSiblings S u ∧
          ∃ c ∈ weinerChars S u, v = weinerTarget S u c) ∧
      (∀ j, 2 ≤ j → j ≤ k → ∀ v ∈ rtLevel S j, rtHasSiblings S v → v ∈ st.generated) ∧
      st.steps ≤ (rtLevel S 1).card + 1 + st.generated.card +
        (st.generated.filter fun v => v.length ≤ k).card + (rtLevel S 1).card + k := by
    intro n hn1 hnn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hprev_h : (alg1RunUpTo S m).halted = true
      · have hm1 : 1 ≤ m := by
          cases m with
          | zero => simp at hprev_h
          | succ _ => omega
        rw [alg1RunUpTo_succ_of_halted S m hprev_h]
        obtain ⟨h1, h2', h3, h4, h5, h6, h7, h8, h9⟩ := ih hm1 (by omega)
        exact ⟨h1, by omega, h3, h4, h5, h6, h7, h8, h9⟩
      · have hprev_nh : (alg1RunUpTo S m).halted = false := Bool.eq_false_iff.mpr hprev_h
        have hinv := alg1RunUpTo_inv hS h2 (by omega) hprev_nh
        rw [alg1RunUpTo_succ_of_not_halted S m hprev_nh]
        have hstep := alg1Iter_step hS (by omega : 1 ≤ m + 1) hnn hinv hprev_nh
        by_cases hcur_h : (alg1Iter S (m + 1) (alg1RunUpTo S m)).halted = true
        · obtain ⟨hkS, hmS, htl, _, hnT_le, hcard_le, hgen_sub, hgen_mem, hnT_m1, hsteps⟩ :=
            hstep.2 hcur_h
          have hmStar_eq : (alg1Iter S (m + 1) (alg1RunUpTo S m)).mStar =
              reducedEdgeCount S (alg1Iter S (m + 1) (alg1RunUpTo S m)).kStar := by
            rw [hkS, hmS]
            by_cases hm0 : m = 0
            · subst hm0
              have hb := hinv.best_eq
              simp only [↓reduceIte] at hb
              have hcard_next : (alg1Iter S 1 (alg1RunUpTo S 0)).nT ≤ (rtLevel S 2).card := by
                rw [hnT_m1]
                have hsub_f : (alg1Iter S 1 (alg1RunUpTo S 0)).generated.filter
                    (fun v => rtHasRightSibling S v) ⊆
                    (rtLevel S 2).filter (fun v => rtHasRightSibling S v) := by
                  intro v hv
                  rw [Finset.mem_filter] at hv ⊢
                  rcases hgen_mem v hv.1 with h0 | ⟨u, hu, _, c, hc, rfl⟩
                  · simp at h0
                  · have hu_len : u.length = 1 := length_of_mem_rtLevel (by omega) hu
                    have hvN := (mem_weinerChars_iff.mp hc).2
                    have hv_len : (weinerTarget S u c).length = 2 := by
                      rw [weinerTarget_of_lt (by omega), List.length_cons, hu_len]
                    exact ⟨hv_len ▸ mem_rtLevel_of_mem_rtNodes hvN, hv.2⟩
                have h1 := Finset.card_le_card hsub_f
                have h2'' : (rtLevel S 2).card = (rtLevel S 1).card +
                    ((rtLevel S 2).filter fun v => rtHasRightSibling S v).card :=
                  card_rtLevel_succ_eq_add_hasRightSibling (S := S) (k := 1) hnn
                change (rtLevel S 1).card +
                  ((alg1Iter S 1 (alg1RunUpTo S 0)).generated.filter
                    fun v => rtHasRightSibling S v).card ≤ (rtLevel S 2).card
                omega
              have hge_m1 := (hstep.2 hcur_h).2.2.2.1.trans
                (hcard_next.trans (card_rtLevel_succ_le_reducedEdgeCount hS le_rfl hnn))
              have hle_m1 := reducedEdgeCount_le_length hS le_rfl (by omega)
              rw [hb.1, hb.2]; rw [hmS, hb.2] at hge_m1; omega
            · have hb := hinv.best_eq
              simp only [hm0, ↓reduceIte] at hb
              exact hb.2.2.1
          refine ⟨by omega, by omega, hmStar_eq, htl.symm ▸ hcard_le, hnT_le, hnT_m1,
            fun v hv => ?_, fun j hj2 hjk v hv hsib => ?_, htl.symm ▸ hsteps⟩
          · rcases hgen_mem v hv with hprev_g | ⟨u, hu, hs, c, hc, rfl⟩
            · obtain ⟨j, hj1, hjm, u, hu, hs, c, hc, hveq⟩ := (hinv.gen_eq v).mp hprev_g
              exact ⟨j, hj1, by omega, u, hu, hs, c, hc, hveq⟩
            · exact ⟨m + 1, by omega, by omega, u, hu, hs, c, hc, rfl⟩
          · apply hgen_sub
            have hjm : j ≤ m + 1 := by omega
            have hjm1 : 1 ≤ j - 1 := by omega
            have hjeq : (j - 1) + 1 = j := by omega
            obtain ⟨u, hu, c, hc, hveq⟩ :=
              exists_incoming_weinerLink hS hjm1 (by omega) (hjeq.symm ▸ hv)
            have hu_len : u.length = j - 1 := length_of_mem_rtLevel (by omega) hu
            have hcy : c :: u ∈ rtLevel S ((j - 1) + 1) := by
              rw [weinerTarget_of_lt (by omega)] at hveq; exact hveq ▸ (hjeq.symm ▸ hv)
            have hu_sib : rtHasSiblings S u := by
              rw [weinerTarget_of_lt (by omega)] at hveq
              exact rtHasSiblings_of_weinerTarget hjm1 (by omega) hu hcy (hveq ▸ hsib)
            exact (hinv.gen_eq v).mpr ⟨j - 1, hjm1, by omega, u, hu, hu_sib, c, hc, hveq⟩
        · have hcur_nh : (alg1Iter S (m + 1) (alg1RunUpTo S m)).halted = false :=
            Bool.eq_false_iff.mpr hcur_h
          have hinv' := hstep.1 hcur_nh
          have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
          have hb := hinv'.best_eq
          simp only [hne0, ↓reduceIte] at hb
          have hsteps' := hinv'.steps_le
          simp only [hne0, ↓reduceIte] at hsteps'
          have hcard_le : (rtLevel S (m + 1)).card ≤ (alg1Iter S (m + 1) (alg1RunUpTo S m)).mStar :=
            (card_rtLevel_le_of_le (Nat.le_succ (m + 1)) (by omega)).trans
              (hinv'.nT_eq ▸ hinv'.nT_le_mStar)
          refine ⟨by rw [hinv'.termLevel_eq]; omega, by rw [hinv'.termLevel_eq], hb.2.2.1,
            by rw [hinv'.termLevel_eq]; exact hcard_le,
            Nat.le_succ_of_le hinv'.nT_le_mStar, hinv'.nT_eq_sigma_add_m1,
            fun v hv => by rw [hinv'.termLevel_eq]; exact (hinv'.gen_eq v).mp hv,
            fun j hj2 hjk v hv hsib => ?_, by rw [hinv'.termLevel_eq]; exact hsteps'⟩
          rw [hinv'.termLevel_eq] at hjk
          have hjeq : (j - 1) + 1 = j := by omega
          obtain ⟨u, hu, c, hc, hveq⟩ :=
            exists_incoming_weinerLink hS (by omega : 1 ≤ j - 1) (by omega) (hjeq.symm ▸ hv)
          have hu_len : u.length = j - 1 := length_of_mem_rtLevel (by omega) hu
          have hcy : c :: u ∈ rtLevel S ((j - 1) + 1) := by
            rw [weinerTarget_of_lt (by omega)] at hveq; exact hveq ▸ (hjeq.symm ▸ hv)
          have hu_sib : rtHasSiblings S u := by
            rw [weinerTarget_of_lt (by omega)] at hveq
            exact rtHasSiblings_of_weinerTarget (by omega) (by omega) hu hcy (hveq ▸ hsib)
          exact (hinv'.gen_eq v).mpr ⟨j - 1, by omega, by omega, u, hu, hu_sib, c, hc, hveq⟩
  rw [alg1Order_eq_kStar, alg1Run_eq_runUpTo]
  obtain ⟨h1, h2', h3, h4, h5, h6, h7, h8, h9⟩ := hrun_up (S.length - 1) (by omega) (by omega)
  exact ⟨h1, by omega, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## Four-way partition `M = M₁ ⊔ M₂ ⊔ M₃ ⊔ M₄` (Table 1, `main.tex:869-888`) -/

/-- Subset `M₁` of generated nodes `φ ∈ M` that have a right sibling. -/
def alg1M1 (S : List α) : Finset (List α) :=
  (alg1Run S).generated.filter fun φ => rtHasRightSibling S φ

/-- Subset `M₂` of generated nodes `φ ∈ M ∩ RT_{≤ k}(S)` that are rightmost siblings (and have
at least one left sibling). -/
def alg1M2 (S : List α) : Finset (List α) :=
  (alg1Run S).generated.filter fun φ =>
    φ.length ≤ (alg1Run S).termLevel ∧ rtHasSiblings S φ ∧ ¬ rtHasRightSibling S φ

/-- Subset `M₃` of generated nodes `φ ∈ M ∩ RT_{k+1}(S)` that have no right sibling. -/
def alg1M3 (S : List α) : Finset (List α) :=
  (alg1Run S).generated.filter fun φ =>
    φ.length = (alg1Run S).termLevel + 1 ∧ ¬ rtHasRightSibling S φ

/-- Subset `M₄` of generated nodes `φ ∈ M ∩ RT_{≤ k}(S)` that have no siblings. -/
def alg1M4 (S : List α) : Finset (List α) :=
  (alg1Run S).generated.filter fun φ =>
    φ.length ≤ (alg1Run S).termLevel ∧ ¬ rtHasSiblings S φ

/-- Every generated node `φ ∈ (alg1Run S).generated` lies in `RT(S)` with
`2 ≤ φ.length ≤ k + 1`. -/
theorem mem_rtNodes_of_mem_alg1Generated {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length)
    {φ : List α} (hφ : φ ∈ (alg1Run S).generated) :
    φ ∈ rtNodes S ∧ 2 ≤ φ.length ∧ φ.length ≤ (alg1Run S).termLevel + 1 := by
  obtain ⟨_, hklt, _, _, _, _, hgen, _, _⟩ := alg1Run_spec hS h2
  obtain ⟨j, hj1, hjk, u, hu, _, c, hc, rfl⟩ := hgen φ hφ
  have hu_len : u.length = j := length_of_mem_rtLevel (by omega) hu
  have hlen : (weinerTarget S u c).length = j + 1 := by
    rw [weinerTarget_of_lt (by omega), List.length_cons, hu_len]
  exact ⟨(mem_weinerChars_iff.mp hc).2, by omega, by omega⟩

/-- The four subsets `M₁, M₂, M₃, M₄` form an exact disjoint partition of
`(alg1Run S).generated`. -/
theorem alg1Generated_card_eq_sum_partition {S : List α} (hS : IsNullTerminated S)
    (h2 : 2 ≤ S.length) :
    (alg1Run S).generated.card =
      (alg1M1 S).card + (alg1M2 S).card + (alg1M3 S).card + (alg1M4 S).card := by
  have hunion : (alg1Run S).generated =
      ((alg1M1 S ∪ alg1M2 S) ∪ alg1M3 S) ∪ alg1M4 S := by
    ext φ
    simp only [Finset.mem_union, alg1M1, alg1M2, alg1M3, alg1M4, Finset.mem_filter]
    constructor
    · intro hφ
      have ⟨_, _, hle⟩ := mem_rtNodes_of_mem_alg1Generated hS h2 hφ
      by_cases hrs : rtHasRightSibling S φ
      · exact Or.inl (Or.inl (Or.inl ⟨hφ, hrs⟩))
      · by_cases hlen : φ.length ≤ (alg1Run S).termLevel
        · by_cases hsib : rtHasSiblings S φ
          · exact Or.inl (Or.inl (Or.inr ⟨hφ, hlen, hsib, hrs⟩))
          · exact Or.inr ⟨hφ, hlen, hsib⟩
        · exact Or.inl (Or.inr ⟨hφ, by omega, hrs⟩)
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd12 : Disjoint (alg1M1 S) (alg1M2 S) := by
    rw [Finset.disjoint_left]; intro φ h1 h2'
    simp only [alg1M1, alg1M2, Finset.mem_filter] at h1 h2'
    exact h2'.2.2.2 h1.2
  have hd12_3 : Disjoint (alg1M1 S ∪ alg1M2 S) (alg1M3 S) := by
    rw [Finset.disjoint_left]; intro φ h12 h3
    simp only [Finset.mem_union, alg1M1, alg1M2, alg1M3, Finset.mem_filter] at h12 h3
    rcases h12 with ⟨_, hrs⟩ | ⟨_, hlen, _, _⟩
    · exact h3.2.2 hrs
    · omega
  have hd123_4 : Disjoint ((alg1M1 S ∪ alg1M2 S) ∪ alg1M3 S) (alg1M4 S) := by
    rw [Finset.disjoint_left]; intro φ h123 h4
    simp only [Finset.mem_union, alg1M1, alg1M2, alg1M3, alg1M4, Finset.mem_filter] at h123 h4
    rcases h123 with (⟨hφ, hrs⟩ | ⟨_, _, hsib, _⟩) | ⟨_, hlen, _⟩
    · obtain ⟨w, hw, hlt⟩ := (rtHasRightSibling_iff S φ).mp hrs
      have ⟨hφN, hφ2, hφle⟩ := mem_rtNodes_of_mem_alg1Generated hS h2 hφ
      have ⟨_, hklt, _⟩ := alg1Run_spec hS h2
      have hφ_lvl : φ ∈ rtLevel S ((φ.length - 1) + 1) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ φ.length)] using mem_rtLevel_of_mem_rtNodes hφN
      have hφ_ch := mem_rtChildren_rtParent (by omega) hφ_lvl
      have hsub : ({φ, w} : Finset (List α)) ⊆ rtChildren S (rtParent φ) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard : 2 ≤ (rtChildren S (rtParent φ)).card := by
        calc 2 = ({φ, w} : Finset (List α)).card := (Finset.card_pair hlt.ne).symm
          _ ≤ (rtChildren S (rtParent φ)).card := Finset.card_le_card hsub
      exact h4.2.2 ((rtHasSiblings_iff S φ).mpr (by omega))
    · exact h4.2.2 hsib
    · omega
  rw [hunion, Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
    Finset.card_union_of_disjoint hd12]

/-- Bound on `M₁`: `|M₁| ≤ m*` (`main.tex:889-890`). -/
theorem card_alg1M1_le {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length) :
    (alg1M1 S).card ≤ (alg1Run S).mStar := by
  obtain ⟨_, _, _, _, hnT_le, hnT_m1, _, _, _⟩ := alg1Run_spec hS h2
  have h2sig := two_le_card_rtLevel_one hS h2
  change ((alg1Run S).generated.filter fun φ => rtHasRightSibling S φ).card ≤ (alg1Run S).mStar
  omega

/-- Bound on `M₂`: `|M₂| ≤ |M₁| ≤ m*` (`main.tex:890-891`). -/
theorem card_alg1M2_le {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length) :
    (alg1M2 S).card ≤ (alg1M1 S).card := by
  obtain ⟨_, hklt, _, _, _, _, _, hgen_all, _⟩ := alg1Run_spec hS h2
  let f : List α → List α := fun φ =>
    if hne : (rtChildren S (rtParent φ)).Nonempty then (rtChildren S (rtParent φ)).min' hne else []
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, alg1M2, Finset.mem_filter] at hφ
    have ⟨hφN, hφ2, _⟩ := mem_rtNodes_of_mem_alg1Generated hS h2 hφ.1
    have hφ_lvl : φ ∈ rtLevel S ((φ.length - 1) + 1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ φ.length)] using mem_rtLevel_of_mem_rtNodes hφN
    have hφ_ch : φ ∈ rtChildren S (rtParent φ) := mem_rtChildren_rtParent (by omega) hφ_lvl
    have hne : (rtChildren S (rtParent φ)).Nonempty := ⟨φ, hφ_ch⟩
    have hf_eq : f φ = (rtChildren S (rtParent φ)).min' hne := by simp [f, hne]
    have hw_ch : f φ ∈ rtChildren S (rtParent φ) := hf_eq ▸ Finset.min'_mem _ hne
    have hp_len : (rtParent φ).length = φ.length - 1 := length_rtParent φ
    have hw_lvl : f φ ∈ rtLevel S φ.length := by
      have hm := (mem_rtChildren_iff.mp hw_ch).1
      rwa [hp_len, Nat.sub_add_cancel (by omega : 1 ≤ φ.length)] at hm
    have hw_par : rtParent (f φ) = rtParent φ :=
      rtParent_of_mem_rtChildren (S := S) (by omega) hw_ch
    have hw_sib : rtHasSiblings S (f φ) := by
      rw [rtHasSiblings_iff, hw_par]; exact (rtHasSiblings_iff S φ).mp hφ.2.2.1
    have hw_gen : f φ ∈ (alg1Run S).generated := hgen_all φ.length hφ2 hφ.2.1 (f φ) hw_lvl hw_sib
    have hw_lt : f φ < φ := by
      have hle : f φ ≤ φ := hf_eq ▸ Finset.min'_le _ φ hφ_ch
      refine lt_of_le_of_ne hle fun heq => ?_
      have hcard : 1 < (rtChildren S (rtParent φ)).card := (rtHasSiblings_iff S φ).mp hφ.2.2.1
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
      have ⟨y, hy_ch, hy_ne⟩ : ∃ y ∈ rtChildren S (rtParent φ), y ≠ φ :=
        if h : a = φ then ⟨b, hb, fun hbφ => hab (h.trans hbφ.symm)⟩ else ⟨a, ha, h⟩
      have hφ_le_y : φ ≤ y := heq ▸ (hf_eq ▸ Finset.min'_le _ y hy_ch)
      exact hφ.2.2.2 ((rtHasRightSibling_iff S φ).mpr ⟨y, hy_ch, lt_of_le_of_ne hφ_le_y hy_ne.symm⟩)
    simp only [Finset.mem_coe, alg1M1, Finset.mem_filter]
    exact ⟨hw_gen, (rtHasRightSibling_iff S (f φ)).mpr ⟨φ, hw_par.symm ▸ hφ_ch, hw_lt⟩⟩
  · intro φ₁ hφ₁ φ₂ hφ₂ hfeq
    simp only [Finset.mem_coe, alg1M2, Finset.mem_filter] at hφ₁ hφ₂
    have ⟨hφ₁N, hφ₁2, _⟩ := mem_rtNodes_of_mem_alg1Generated hS h2 hφ₁.1
    have ⟨hφ₂N, hφ₂2, _⟩ := mem_rtNodes_of_mem_alg1Generated hS h2 hφ₂.1
    have hφ₁_lvl : φ₁ ∈ rtLevel S ((φ₁.length - 1) + 1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ φ₁.length)] using mem_rtLevel_of_mem_rtNodes hφ₁N
    have hφ₂_lvl : φ₂ ∈ rtLevel S ((φ₂.length - 1) + 1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ φ₂.length)] using mem_rtLevel_of_mem_rtNodes hφ₂N
    have hφ₁_ch : φ₁ ∈ rtChildren S (rtParent φ₁) := mem_rtChildren_rtParent (by omega) hφ₁_lvl
    have hφ₂_ch : φ₂ ∈ rtChildren S (rtParent φ₂) := mem_rtChildren_rtParent (by omega) hφ₂_lvl
    have hne₁ : (rtChildren S (rtParent φ₁)).Nonempty := ⟨φ₁, hφ₁_ch⟩
    have hne₂ : (rtChildren S (rtParent φ₂)).Nonempty := ⟨φ₂, hφ₂_ch⟩
    have hw₁_par : rtParent (f φ₁) = rtParent φ₁ :=
      rtParent_of_mem_rtChildren (S := S) (by rw [length_rtParent]; omega)
        (by rw [show f φ₁ = (rtChildren S (rtParent φ₁)).min' hne₁ by simp [f, hne₁]]
            exact Finset.min'_mem _ hne₁)
    have hw₂_par : rtParent (f φ₂) = rtParent φ₂ :=
      rtParent_of_mem_rtChildren (S := S) (by rw [length_rtParent]; omega)
        (by rw [show f φ₂ = (rtChildren S (rtParent φ₂)).min' hne₂ by simp [f, hne₂]]
            exact Finset.min'_mem _ hne₂)
    have hpar_eq : rtParent φ₁ = rtParent φ₂ := by rw [← hw₁_par, hfeq, hw₂_par]
    have h1 : φ₂ ≤ φ₁ := le_of_not_gt fun hlt =>
      hφ₁.2.2.2 ((rtHasRightSibling_iff S φ₁).mpr ⟨φ₂, hpar_eq ▸ hφ₂_ch, hlt⟩)
    have h2' : φ₁ ≤ φ₂ := le_of_not_gt fun hlt =>
      hφ₂.2.2.2 ((rtHasRightSibling_iff S φ₂).mpr ⟨φ₁, hpar_eq.symm ▸ hφ₁_ch, hlt⟩)
    exact le_antisymm h2' h1

/-- Bound on `M₃`: `|M₃| ≤ |RT_k(S)| ≤ m*` (`main.tex:892-899`). -/
theorem card_alg1M3_le {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length) :
    (alg1M3 S).card ≤ (rtLevel S (alg1Run S).termLevel).card := by
  obtain ⟨_, hklt, _, _, _, _, _, _, _⟩ := alg1Run_spec hS h2
  refine Finset.card_le_card_of_injOn rtParent ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, alg1M3, Finset.mem_filter] at hφ
    have ⟨hφN, _, _⟩ := mem_rtNodes_of_mem_alg1Generated hS h2 hφ.1
    have hφ_lvl : φ ∈ rtLevel S ((alg1Run S).termLevel + 1) :=
      hφ.2.1 ▸ mem_rtLevel_of_mem_rtNodes hφN
    exact Finset.mem_coe.mpr (rtParent_mem_rtLevel (by omega) hφ_lvl)
  · intro φ₁ hφ₁ φ₂ hφ₂ hpar_eq
    simp only [Finset.mem_coe, alg1M3, Finset.mem_filter] at hφ₁ hφ₂
    have ⟨hφ₁N, _, _⟩ := mem_rtNodes_of_mem_alg1Generated hS h2 hφ₁.1
    have ⟨hφ₂N, _, _⟩ := mem_rtNodes_of_mem_alg1Generated hS h2 hφ₂.1
    have hφ₁_ch : φ₁ ∈ rtChildren S (rtParent φ₁) :=
      mem_rtChildren_rtParent (by omega) (hφ₁.2.1 ▸ mem_rtLevel_of_mem_rtNodes hφ₁N)
    have hφ₂_ch : φ₂ ∈ rtChildren S (rtParent φ₂) :=
      mem_rtChildren_rtParent (by omega) (hφ₂.2.1 ▸ mem_rtLevel_of_mem_rtNodes hφ₂N)
    have h1 : φ₂ ≤ φ₁ := le_of_not_gt fun hlt =>
      hφ₁.2.2 ((rtHasRightSibling_iff S φ₁).mpr ⟨φ₂, hpar_eq ▸ hφ₂_ch, hlt⟩)
    have h2' : φ₁ ≤ φ₂ := le_of_not_gt fun hlt =>
      hφ₂.2.2 ((rtHasRightSibling_iff S φ₂).mpr ⟨φ₁, hpar_eq.symm ▸ hφ₁_ch, hlt⟩)
    exact le_antisymm h2' h1

/-- Bound on `M₄`: `|M₄| ≤ |RT_k(S)| ≤ m*` (`main.tex:901-927`). -/
theorem card_alg1M4_le {S : List α} (hS : IsNullTerminated S) (h2 : 2 ≤ S.length) :
    (alg1M4 S).card ≤ (rtLevel S (alg1Run S).termLevel).card := by
  obtain ⟨_, hklt, _, _, _, _, hgen, _, _⟩ := alg1Run_spec hS h2
  let k := (alg1Run S).termLevel
  let assoc : List α → List α := fun φ =>
    if hne : ((rtLevel S k).filter fun θ => φ <:+ θ).Nonempty then
      ((rtLevel S k).filter fun θ => φ <:+ θ).min' hne
    else []
  have hassoc_mem : ∀ φ ∈ alg1M4 S, assoc φ ∈ rtLevel S k ∧ φ <:+ assoc φ := by
    intro φ hφ
    simp only [alg1M4, Finset.mem_filter] at hφ
    have ⟨hφN, _, _⟩ := mem_rtNodes_of_mem_alg1Generated hS h2 hφ.1
    obtain ⟨θ, hθ_lvl, hθ_suf⟩ := exists_rtLevel_isSuffix hS (by omega) hφN hφ.2.1
    have hne : ((rtLevel S k).filter fun θ => φ <:+ θ).Nonempty :=
      ⟨θ, Finset.mem_filter.mpr ⟨hθ_lvl, hθ_suf⟩⟩
    have hm := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hm
    simpa [assoc, hne] using hm
  have hno_strict_suffix : ∀ φ₁ ∈ alg1M4 S, ∀ φ₂ ∈ alg1M4 S,
      φ₁ <:+ φ₂ → φ₁.length < φ₂.length → False := by
    intro φ₁ hφ₁ φ₂ hφ₂ hsuf hlt
    simp only [alg1M4, Finset.mem_filter] at hφ₁ hφ₂
    have ⟨_, hφ₁2, _⟩ := mem_rtNodes_of_mem_alg1Generated hS h2 hφ₁.1
    obtain ⟨j, _, hjk, u, hu, hu_sib, c, hc, hφ₂_eq⟩ := hgen φ₂ hφ₂.1
    have hu_len : u.length = j := length_of_mem_rtLevel (by omega) hu
    have hφ₂_cons : φ₂ = c :: u := by rw [hφ₂_eq, weinerTarget_of_lt (by omega)]
    have hφ₁_suf_u : φ₁ <:+ u := by
      obtain ⟨p, hp⟩ := hsuf
      rw [hφ₂_cons] at hp
      cases p with
      | nil =>
        simp only [List.nil_append] at hp
        have := congrArg List.length hp; rw [← hφ₂_cons] at this; omega
      | cons a p' =>
        simp only [List.cons_append] at hp
        exact ⟨p', (List.cons.inj hp).2⟩
    exact not_rtHasSiblings_of_suffix (mem_rtNodes_of_mem_rtLevel (by omega) hu)
      (by omega) hφ₁_suf_u hφ₁.2.2 hu_sib
  refine Finset.card_le_card_of_injOn assoc
    (fun φ hφ => Finset.mem_coe.mpr (hassoc_mem φ hφ).1) ?_
  intro φ₁ hφ₁ φ₂ hφ₂ heq
  have hs₁ : φ₁ <:+ assoc φ₁ := (hassoc_mem φ₁ hφ₁).2
  have hs₂ : φ₂ <:+ assoc φ₁ := heq ▸ (hassoc_mem φ₂ hφ₂).2
  have hsuf_of_le : ∀ {a b c : List α}, a <:+ c → b <:+ c → a.length ≤ b.length → a <:+ b := by
    intro a b c ha hb hle
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    have hq_le_p : q.length ≤ p.length := by
      have h1 := congrArg List.length hp
      have h2' := congrArg List.length hq
      simp only [List.length_append] at h1 h2'
      omega
    have hdrop : c.drop q.length = b := by rw [← hq, List.drop_left]
    have hdrop_p : c.drop p.length = a := by rw [← hp, List.drop_left]
    refine ⟨b.take (p.length - q.length), ?_⟩
    have h1 : b = b.take (p.length - q.length) ++ b.drop (p.length - q.length) :=
      (List.take_append_drop _ _).symm
    have h2' : b.drop (p.length - q.length) = a := by
      rw [← hdrop, List.drop_drop, Nat.add_sub_of_le hq_le_p, hdrop_p]
    rw [h2'] at h1
    exact h1.symm
  rcases lt_trichotomy φ₁.length φ₂.length with hlt | hlen | hgt
  · exact absurd (hno_strict_suffix φ₁ hφ₁ φ₂ hφ₂ (hsuf_of_le hs₁ hs₂ (le_of_lt hlt)) hlt) id
  · obtain ⟨p, hp⟩ := hsuf_of_le hs₁ hs₂ (le_of_eq hlen)
    have hp0 : p.length = 0 := by
      have := congrArg List.length hp; simp only [List.length_append] at this; omega
    rw [List.eq_nil_of_length_eq_zero hp0, List.nil_append] at hp
    exact hp
  · exact absurd (hno_strict_suffix φ₂ hφ₂ φ₁ hφ₁ (hsuf_of_le hs₂ hs₁ (le_of_lt hgt)) hgt) id

/-! ## Theorem 2 (`thm-time complexity`, `main.tex:842-928`) -/

/-- **Theorem 2, Part 1 (`main.tex:862`)**: The number of Weiner-link targets `|M|` generated by
Algorithm 1 is at most `4 * m*` (where `m* = (alg1Run S).mStar`). -/
theorem thm_time_complexity_generated_card {S : List α} (hS : IsNullTerminated S) :
    (alg1Run S).generated.card ≤ 4 * (alg1Run S).mStar := by
  by_cases h2 : 2 ≤ S.length
  · obtain ⟨_, _, _, hcard_le, _, _, _, _, _⟩ := alg1Run_spec hS h2
    have hpart := alg1Generated_card_eq_sum_partition hS h2
    have h1 := card_alg1M1_le hS h2
    have h2m := (card_alg1M2_le hS h2).trans h1
    have h3 := (card_alg1M3_le hS h2).trans hcard_le
    have h4 := (card_alg1M4_le hS h2).trans hcard_le
    omega
  · have hlen1 : S.length = 1 := by have := hS.length_pos; omega
    rw [alg1Run_eq_runUpTo, hlen1]; simp

/-- **General four-way partition bound (Table 1, `main.tex:862-927`)**: any set `G` of Weiner-link
targets generated from sibling nodes at levels `1, …, k` (`1 ≤ k < |S|`) that contains all
sibling nodes of levels `2, …, k` and satisfies `|RT_1| + |G ∩ rightSib| ≤ mStar + 1` and
`|RT_k| ≤ mStar` has cardinality `|G| ≤ 4 * mStar`. -/
theorem card_weinerGenerated_le_four_mul {S : List α} (hS : IsNullTerminated S)
    (h2 : 2 ≤ S.length) {k mStar : ℕ} (hklt : k < S.length) (hcard_le : (rtLevel S k).card ≤ mStar)
    {G : Finset (List α)}
    (hgen : ∀ v ∈ G, ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ u ∈ rtLevel S j, rtHasSiblings S u ∧
      ∃ c ∈ weinerChars S u, v = weinerTarget S u c)
    (hgen_all : ∀ j, 2 ≤ j → j ≤ k → ∀ v ∈ rtLevel S j, rtHasSiblings S v → v ∈ G)
    (hnT_le : (rtLevel S 1).card + (G.filter fun v => rtHasRightSibling S v).card ≤ mStar + 1) :
    G.card ≤ 4 * mStar := by
  let M1 := G.filter fun φ => rtHasRightSibling S φ
  let M2 := G.filter fun φ => φ.length ≤ k ∧ rtHasSiblings S φ ∧ ¬ rtHasRightSibling S φ
  let M3 := G.filter fun φ => φ.length = k + 1 ∧ ¬ rtHasRightSibling S φ
  let M4 := G.filter fun φ => φ.length ≤ k ∧ ¬ rtHasSiblings S φ
  have hmemN : ∀ φ ∈ G, φ ∈ rtNodes S ∧ 2 ≤ φ.length ∧ φ.length ≤ k + 1 := by
    intro φ hφ
    obtain ⟨j, hj1, hjk, u, hu, _, c, hc, rfl⟩ := hgen φ hφ
    have hu_len : u.length = j := length_of_mem_rtLevel (by omega) hu
    have hlen : (weinerTarget S u c).length = j + 1 := by
      rw [weinerTarget_of_lt (by omega), List.length_cons, hu_len]
    exact ⟨(mem_weinerChars_iff.mp hc).2, by omega, by omega⟩
  have hsub : G ⊆ ((M1 ∪ M2) ∪ M3) ∪ M4 := by
    intro φ hφ
    simp only [Finset.mem_union, M1, M2, M3, M4, Finset.mem_filter]
    have ⟨_, _, hle⟩ := hmemN φ hφ
    by_cases hrs : rtHasRightSibling S φ
    · exact Or.inl (Or.inl (Or.inl ⟨hφ, hrs⟩))
    · by_cases hlen : φ.length ≤ k
      · by_cases hsib : rtHasSiblings S φ
        · exact Or.inl (Or.inl (Or.inr ⟨hφ, hlen, hsib, hrs⟩))
        · exact Or.inr ⟨hφ, hlen, hsib⟩
      · exact Or.inl (Or.inr ⟨hφ, by omega, hrs⟩)
  have hcard_G : G.card ≤ M1.card + M2.card + M3.card + M4.card := by
    calc G.card ≤ (((M1 ∪ M2) ∪ M3) ∪ M4).card := Finset.card_le_card hsub
      _ ≤ ((M1 ∪ M2) ∪ M3).card + M4.card := Finset.card_union_le _ _
      _ ≤ (M1 ∪ M2).card + M3.card + M4.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ M1.card + M2.card + M3.card + M4.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have h1 : M1.card ≤ mStar := by
    change (G.filter fun v => rtHasRightSibling S v).card ≤ mStar
    have := two_le_card_rtLevel_one hS h2; omega
  have h2m : M2.card ≤ M1.card := by
    let f : List α → List α := fun φ =>
      if hne : (rtChildren S (rtParent φ)).Nonempty then
        (rtChildren S (rtParent φ)).min' hne
      else []
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro φ hφ
      simp only [Finset.mem_coe, M2, Finset.mem_filter] at hφ
      have ⟨hφN, hφ2, _⟩ := hmemN φ hφ.1
      have hφ_lvl : φ ∈ rtLevel S ((φ.length - 1) + 1) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ φ.length)] using mem_rtLevel_of_mem_rtNodes hφN
      have hφ_ch : φ ∈ rtChildren S (rtParent φ) := mem_rtChildren_rtParent (by omega) hφ_lvl
      have hne : (rtChildren S (rtParent φ)).Nonempty := ⟨φ, hφ_ch⟩
      have hf_eq : f φ = (rtChildren S (rtParent φ)).min' hne := by simp [f, hne]
      have hw_ch : f φ ∈ rtChildren S (rtParent φ) := hf_eq ▸ Finset.min'_mem _ hne
      have hp_len : (rtParent φ).length = φ.length - 1 := length_rtParent φ
      have hw_lvl : f φ ∈ rtLevel S φ.length := by
        have hm := (mem_rtChildren_iff.mp hw_ch).1
        rwa [hp_len, Nat.sub_add_cancel (by omega : 1 ≤ φ.length)] at hm
      have hw_par : rtParent (f φ) = rtParent φ :=
        rtParent_of_mem_rtChildren (S := S) (by omega) hw_ch
      have hw_sib : rtHasSiblings S (f φ) := by
        rw [rtHasSiblings_iff, hw_par]; exact (rtHasSiblings_iff S φ).mp hφ.2.2.1
      have hw_gen : f φ ∈ G := hgen_all φ.length hφ2 hφ.2.1 (f φ) hw_lvl hw_sib
      have hw_lt : f φ < φ := by
        have hle : f φ ≤ φ := hf_eq ▸ Finset.min'_le _ φ hφ_ch
        refine lt_of_le_of_ne hle fun heq => ?_
        have hcard : 1 < (rtChildren S (rtParent φ)).card := (rtHasSiblings_iff S φ).mp hφ.2.2.1
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
        have ⟨y, hy_ch, hy_ne⟩ : ∃ y ∈ rtChildren S (rtParent φ), y ≠ φ :=
          if h : a = φ then ⟨b, hb, fun hbφ => hab (h.trans hbφ.symm)⟩ else ⟨a, ha, h⟩
        have hφ_le_y : φ ≤ y := heq ▸ (hf_eq ▸ Finset.min'_le _ y hy_ch)
        exact hφ.2.2.2 ((rtHasRightSibling_iff S φ).mpr
          ⟨y, hy_ch, lt_of_le_of_ne hφ_le_y hy_ne.symm⟩)
      simp only [Finset.mem_coe, M1, Finset.mem_filter]
      exact ⟨hw_gen, (rtHasRightSibling_iff S (f φ)).mpr ⟨φ, hw_par.symm ▸ hφ_ch, hw_lt⟩⟩
    · intro φ₁ hφ₁ φ₂ hφ₂ hfeq
      simp only [Finset.mem_coe, M2, Finset.mem_filter] at hφ₁ hφ₂
      have ⟨hφ₁N, hφ₁2, _⟩ := hmemN φ₁ hφ₁.1
      have ⟨hφ₂N, hφ₂2, _⟩ := hmemN φ₂ hφ₂.1
      have hφ₁_lvl : φ₁ ∈ rtLevel S ((φ₁.length - 1) + 1) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ φ₁.length)] using
          mem_rtLevel_of_mem_rtNodes hφ₁N
      have hφ₂_lvl : φ₂ ∈ rtLevel S ((φ₂.length - 1) + 1) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ φ₂.length)] using
          mem_rtLevel_of_mem_rtNodes hφ₂N
      have hφ₁_ch : φ₁ ∈ rtChildren S (rtParent φ₁) :=
        mem_rtChildren_rtParent (by omega) hφ₁_lvl
      have hφ₂_ch : φ₂ ∈ rtChildren S (rtParent φ₂) :=
        mem_rtChildren_rtParent (by omega) hφ₂_lvl
      have hne₁ : (rtChildren S (rtParent φ₁)).Nonempty := ⟨φ₁, hφ₁_ch⟩
      have hne₂ : (rtChildren S (rtParent φ₂)).Nonempty := ⟨φ₂, hφ₂_ch⟩
      have hw₁_par : rtParent (f φ₁) = rtParent φ₁ :=
        rtParent_of_mem_rtChildren (S := S) (by rw [length_rtParent]; omega)
          (by rw [show f φ₁ = (rtChildren S (rtParent φ₁)).min' hne₁ by simp [f, hne₁]]
              exact Finset.min'_mem _ hne₁)
      have hw₂_par : rtParent (f φ₂) = rtParent φ₂ :=
        rtParent_of_mem_rtChildren (S := S) (by rw [length_rtParent]; omega)
          (by rw [show f φ₂ = (rtChildren S (rtParent φ₂)).min' hne₂ by simp [f, hne₂]]
              exact Finset.min'_mem _ hne₂)
      have hpar_eq : rtParent φ₁ = rtParent φ₂ := by rw [← hw₁_par, hfeq, hw₂_par]
      have h1' : φ₂ ≤ φ₁ := le_of_not_gt fun hlt =>
        hφ₁.2.2.2 ((rtHasRightSibling_iff S φ₁).mpr ⟨φ₂, hpar_eq ▸ hφ₂_ch, hlt⟩)
      have h2' : φ₁ ≤ φ₂ := le_of_not_gt fun hlt =>
        hφ₂.2.2.2 ((rtHasRightSibling_iff S φ₂).mpr ⟨φ₁, hpar_eq.symm ▸ hφ₁_ch, hlt⟩)
      exact le_antisymm h2' h1'
  have h3 : M3.card ≤ (rtLevel S k).card := by
    refine Finset.card_le_card_of_injOn rtParent ?_ ?_
    · intro φ hφ
      simp only [Finset.mem_coe, M3, Finset.mem_filter] at hφ
      have ⟨hφN, _, _⟩ := hmemN φ hφ.1
      exact Finset.mem_coe.mpr (rtParent_mem_rtLevel (by omega)
        (hφ.2.1 ▸ mem_rtLevel_of_mem_rtNodes hφN))
    · intro φ₁ hφ₁ φ₂ hφ₂ hpar_eq
      simp only [Finset.mem_coe, M3, Finset.mem_filter] at hφ₁ hφ₂
      have ⟨hφ₁N, _, _⟩ := hmemN φ₁ hφ₁.1
      have ⟨hφ₂N, _, _⟩ := hmemN φ₂ hφ₂.1
      have hφ₁_ch : φ₁ ∈ rtChildren S (rtParent φ₁) :=
        mem_rtChildren_rtParent (by omega) (hφ₁.2.1 ▸ mem_rtLevel_of_mem_rtNodes hφ₁N)
      have hφ₂_ch : φ₂ ∈ rtChildren S (rtParent φ₂) :=
        mem_rtChildren_rtParent (by omega) (hφ₂.2.1 ▸ mem_rtLevel_of_mem_rtNodes hφ₂N)
      have h1' : φ₂ ≤ φ₁ := le_of_not_gt fun hlt =>
        hφ₁.2.2 ((rtHasRightSibling_iff S φ₁).mpr ⟨φ₂, hpar_eq ▸ hφ₂_ch, hlt⟩)
      have h2' : φ₁ ≤ φ₂ := le_of_not_gt fun hlt =>
        hφ₂.2.2 ((rtHasRightSibling_iff S φ₂).mpr ⟨φ₁, hpar_eq.symm ▸ hφ₁_ch, hlt⟩)
      exact le_antisymm h2' h1'
  have h4 : M4.card ≤ (rtLevel S k).card := by
    let assoc : List α → List α := fun φ =>
      if hne : ((rtLevel S k).filter fun θ => φ <:+ θ).Nonempty then
        ((rtLevel S k).filter fun θ => φ <:+ θ).min' hne
      else []
    have hassoc_mem : ∀ φ ∈ M4, assoc φ ∈ rtLevel S k ∧ φ <:+ assoc φ := by
      intro φ hφ
      simp only [M4, Finset.mem_filter] at hφ
      have ⟨hφN, _, _⟩ := hmemN φ hφ.1
      obtain ⟨θ, hθ_lvl, hθ_suf⟩ := exists_rtLevel_isSuffix hS (by omega) hφN hφ.2.1
      have hne : ((rtLevel S k).filter fun θ => φ <:+ θ).Nonempty :=
        ⟨θ, Finset.mem_filter.mpr ⟨hθ_lvl, hθ_suf⟩⟩
      have hm := Finset.min'_mem _ hne
      rw [Finset.mem_filter] at hm
      simpa [assoc, hne] using hm
    have hno_strict_suffix : ∀ φ₁ ∈ M4, ∀ φ₂ ∈ M4,
        φ₁ <:+ φ₂ → φ₁.length < φ₂.length → False := by
      intro φ₁ hφ₁ φ₂ hφ₂ hsuf hlt
      simp only [M4, Finset.mem_filter] at hφ₁ hφ₂
      have ⟨_, hφ₁2, _⟩ := hmemN φ₁ hφ₁.1
      obtain ⟨j, _, hjk, u, hu, hu_sib, c, _, hφ₂_eq⟩ := hgen φ₂ hφ₂.1
      have hu_len : u.length = j := length_of_mem_rtLevel (by omega) hu
      have hφ₂_cons : φ₂ = c :: u := by rw [hφ₂_eq, weinerTarget_of_lt (by omega)]
      have hφ₁_suf_u : φ₁ <:+ u := by
        obtain ⟨p, hp⟩ := hsuf
        rw [hφ₂_cons] at hp
        cases p with
        | nil =>
          simp only [List.nil_append] at hp
          have := congrArg List.length hp; rw [← hφ₂_cons] at this; omega
        | cons a p' =>
          simp only [List.cons_append] at hp
          exact ⟨p', (List.cons.inj hp).2⟩
      exact not_rtHasSiblings_of_suffix (mem_rtNodes_of_mem_rtLevel (by omega) hu)
        (by omega) hφ₁_suf_u hφ₁.2.2 hu_sib
    refine Finset.card_le_card_of_injOn assoc
      (fun φ hφ => Finset.mem_coe.mpr (hassoc_mem φ hφ).1) ?_
    intro φ₁ hφ₁ φ₂ hφ₂ heq
    have hs₁ : φ₁ <:+ assoc φ₁ := (hassoc_mem φ₁ hφ₁).2
    have hs₂ : φ₂ <:+ assoc φ₁ := heq ▸ (hassoc_mem φ₂ hφ₂).2
    have hsuf_of_le : ∀ {a b c : List α}, a <:+ c → b <:+ c → a.length ≤ b.length → a <:+ b := by
      intro a b c ha hb hle
      obtain ⟨p, hp⟩ := ha; obtain ⟨q, hq⟩ := hb
      have hq_le_p : q.length ≤ p.length := by
        have h1' := congrArg List.length hp; have h2' := congrArg List.length hq
        simp only [List.length_append] at h1' h2'; omega
      refine ⟨b.take (p.length - q.length), ?_⟩
      have h1' : b = b.take (p.length - q.length) ++ b.drop (p.length - q.length) :=
        (List.take_append_drop _ _).symm
      have h2' : b.drop (p.length - q.length) = a := by
        rw [← (by rw [← hq, List.drop_left] : c.drop q.length = b), List.drop_drop,
          Nat.add_sub_of_le hq_le_p, ← hp, List.drop_left]
      rw [h2'] at h1'; exact h1'.symm
    rcases lt_trichotomy φ₁.length φ₂.length with hlt | hlen | hgt
    · exact absurd (hno_strict_suffix φ₁ hφ₁ φ₂ hφ₂ (hsuf_of_le hs₁ hs₂ (le_of_lt hlt)) hlt) id
    · obtain ⟨p, hp⟩ := hsuf_of_le hs₁ hs₂ (le_of_eq hlen)
      have hp0 : p.length = 0 := by
        have := congrArg List.length hp; simp only [List.length_append] at this; omega
      rw [List.eq_nil_of_length_eq_zero hp0, List.nil_append] at hp; exact hp
    · exact absurd (hno_strict_suffix φ₂ hφ₂ φ₁ hφ₁ (hsuf_of_le hs₂ hs₁ (le_of_lt hgt)) hgt) id
  omega

/-- **Theorem 2 (`thm-time complexity`, `main.tex:842-928`)**: The total number of constant-time
rotation-trie operations executed by Algorithm 1 is bounded by `12 * m* = O(m*)`, where
`m* = reducedEdgeCount S (alg1Order S)` is the minimum number of edges across all edge-reduced
de Bruijn graphs of `S`. -/
theorem thm_time_complexity_steps {S : List α} (hS : IsNullTerminated S) :
    (alg1Run S).steps ≤ 12 * (alg1Run S).mStar ∧
    (alg1Run S).mStar = reducedEdgeCount S (alg1Order S) := by
  by_cases h2 : 2 ≤ S.length
  · obtain ⟨hk1, hklt, hmS, hcard_le, _, _, _, _, hsteps⟩ := alg1Run_spec hS h2
    have hgen := thm_time_complexity_generated_card hS
    have hfilt : ((alg1Run S).generated.filter fun v => v.length ≤ (alg1Run S).termLevel).card ≤
        (alg1Run S).generated.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hsig_le : (rtLevel S 1).card ≤ (alg1Run S).mStar :=
      (card_rtLevel_le_of_le hk1 (by omega)).trans hcard_le
    have hk_le : (alg1Run S).termLevel ≤ (alg1Run S).mStar :=
      (level_le_card_rtLevel hS h2 hk1 (by omega)).trans hcard_le
    have hms_pos : 1 ≤ (alg1Run S).mStar := by
      have := two_le_card_rtLevel_one hS h2; omega
    exact ⟨by omega, hmS⟩
  · have hlen1 : S.length = 1 := by have := hS.length_pos; omega
    have hord : alg1Order S = 1 := by rw [alg1Order_eq_kStar, alg1Run_eq_runUpTo, hlen1]; simp
    have hm1 : reducedEdgeCount S 1 = 1 := by
      have := reducedEdgeCount_length hS; rwa [hlen1] at this
    have hcard1 : (rtLevel S 1).card ≤ 1 := by
      have := card_rtLevel_le_length hS (by omega : 1 ≤ S.length); omega
    rw [hord, hm1, alg1Run_eq_runUpTo, hlen1]
    simp only [Nat.sub_self, alg1RunUpTo_zero, alg1Init_steps, alg1Init_mStar, hlen1, and_true]
    omega

end Papers.arxiv_1911_00044
