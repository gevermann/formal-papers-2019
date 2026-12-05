module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titus Dose, "P-Optimal Proof Systems for
   Each NP-Set but no Complete Disjoint NP-Pairs Relative to an Oracle", lipics-mfcs-2019-47,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.47. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2019_47.DiagonalizationStep
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Theorem 6: The Separating Oracle and Its Complexity-Theoretic Consequences

This module assembles the inductive stage steps (`step_f_exists`, `step_pair_exists`,
`step_triple_exists`) into an infinite coherent sequence `(t_s, w_s)_{s ≥ 0}`, defines the limit
oracle `oracleO`, and proves **Theorem 6** of Dose (MFCS 2019):

1. `DisjNP^{oracleO}` contains no pair `≤_m^{p,oracleO}`-hard for `NP^{oracleO} ∩ coNP^{oracleO}`
   (`theorem6_no_disjNP_hard`), hence neither `DisjNP^{oracleO}` (`theorem6_no_disjNP_complete`)
   nor `NP^{oracleO} ∩ coNP^{oracleO}` (`theorem6_no_NPInterCoNP_complete`) has a complete problem.
2. Every nonempty set in `NP^{oracleO}` has a `P^{oracleO}`-optimal proof system
   (`theorem6_K_has_pOptimal`, `theorem6_all_NP_have_pOptimal`).
3. `UP^{oracleO}` contains no `≤_m^{p,oracleO}`-complete language (`theorem6_no_UP_complete`).

## Main definitions

* `stagePrefix`: coherent sequence of `StagePrefix s` for all `s : ℕ`.
* `tStage`, `wStage`: requirement table `t_s` and partial oracle `w_s` at stage `s`.
* `oracleO`: the limit oracle `O = ⋃_{s ≥ 0} w_s`.

## Main results

* `theorem6_no_disjNP_hard`, `theorem6_no_disjNP_complete`, `theorem6_no_NPInterCoNP_complete`.
* `theorem6_K_has_pOptimal`, `theorem6_all_NP_have_pOptimal`.
* `theorem6_no_UP_complete`.
* `theorem6`: combined statement of Theorem 6 (Dose, MFCS 2019).
-/

public section

namespace Papers.lipics_mfcs_2019_47

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Coherent stage sequence `(t_s, w_s)` and limit oracle `oracleO` -/

/-- Every `StagePrefix s` can be extended by one valid step regardless of `taskEnum s`. -/
theorem StagePrefix.exists_next {s : ℕ} (P : StagePrefix s) :
    ∃ (t' : ReqTable) (w' : PartialOracle),
      (P.t ⟨s, by omega⟩).Extends t' ∧
      Extends (P.w ⟨s, by omega⟩) w' ∧ (P.w ⟨s, by omega⟩).length < w'.length ∧
      IsValid t' w' ∧
      StepSpec (taskEnum s) (P.t ⟨s, by omega⟩) (P.w ⟨s, by omega⟩) t' w' := by
  cases hτ : taskEnum s with
  | f i => exact P.step_f_exists hτ
  | pair i j => exact P.step_pair_exists hτ
  | triple i j r => exact P.step_triple_exists hτ

/-- Chosen step extending `P : StagePrefix s` to `StagePrefix (s + 1)`. -/
noncomputable def nextStagePrefix {s : ℕ} (P : StagePrefix s) : StagePrefix (s + 1) :=
  let h := P.exists_next
  let t' := Classical.choose h
  let h2 := Classical.choose_spec h
  let w' := Classical.choose h2
  let hsp := Classical.choose_spec h2
  P.snoc t' w' hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2

/-- Infinite coherent sequence of stage prefixes `StagePrefix s`. -/
noncomputable def stagePrefix : (s : ℕ) → StagePrefix s
  | 0 => StagePrefix.zero
  | s + 1 => nextStagePrefix (stagePrefix s)

/-- Requirement table `t_s` at stage `s`. -/
noncomputable def tStage (s : ℕ) : ReqTable := (stagePrefix s).t ⟨s, by omega⟩

/-- Partial oracle `w_s` at stage `s`. -/
noncomputable def wStage (s : ℕ) : PartialOracle := (stagePrefix s).w ⟨s, by omega⟩

theorem stagePrefix_t_eq {s k : ℕ} (hk : k ≤ s) :
    (stagePrefix s).t ⟨k, by omega⟩ = tStage k := by
  induction s with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ s ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hle : k ≤ s := Nat.lt_succ_iff.mp hlt
      have hsnoc : (stagePrefix (s + 1)).t ⟨k, by omega⟩ = (stagePrefix s).t ⟨k, by omega⟩ :=
        StagePrefix.snoc_t_le (stagePrefix s) _ _ _ _ _ _ _ hle
      exact hsnoc.trans (ih hle)

theorem stagePrefix_w_eq {s k : ℕ} (hk : k ≤ s) :
    (stagePrefix s).w ⟨k, by omega⟩ = wStage k := by
  induction s with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ s ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hle : k ≤ s := Nat.lt_succ_iff.mp hlt
      have hsnoc : (stagePrefix (s + 1)).w ⟨k, by omega⟩ = (stagePrefix s).w ⟨k, by omega⟩ :=
        StagePrefix.snoc_w_le (stagePrefix s) _ _ _ _ _ _ _ hle
      exact hsnoc.trans (ih hle)

theorem isValid_stage (s : ℕ) : IsValid (tStage s) (wStage s) :=
  (stagePrefix s).valid ⟨s, by omega⟩

theorem tStage_mono {a b : ℕ} (hab : a ≤ b) : (tStage a).Extends (tStage b) := by
  have h := (stagePrefix b).t_mono_le hab le_rfl
  rwa [stagePrefix_t_eq hab, stagePrefix_t_eq le_rfl] at h

theorem wStage_mono {a b : ℕ} (hab : a ≤ b) : Extends (wStage a) (wStage b) := by
  have h := (stagePrefix b).w_mono_le hab le_rfl
  rwa [stagePrefix_w_eq hab, stagePrefix_w_eq le_rfl] at h

theorem wStage_length_strict (s : ℕ) : (wStage s).length < (wStage (s + 1)).length := by
  have h := ((stagePrefix (s + 1)).w_strict s (Nat.lt_succ_self s)).2
  rwa [stagePrefix_w_eq (Nat.le_succ s), stagePrefix_w_eq le_rfl] at h

theorem wStage_length_ge (s : ℕ) : s ≤ (wStage s).length := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    have := wStage_length_strict s
    omega

theorem stage_step_spec (s : ℕ) :
    StepSpec (taskEnum s) (tStage s) (wStage s) (tStage (s + 1)) (wStage (s + 1)) := by
  have h := (stagePrefix (s + 1)).step_spec s (Nat.lt_succ_self s)
  rwa [stagePrefix_t_eq (Nat.le_succ s), stagePrefix_w_eq (Nat.le_succ s),
    stagePrefix_t_eq le_rfl, stagePrefix_w_eq le_rfl] at h

theorem tStage_dom_iff (s : ℕ) :
    (∀ i, Sum.inl i ∈ (tStage s).dom ↔ 1 ≤ i ∧ taskIdx (.f i) < s) ∧
    (∀ i j, Sum.inr (i, j) ∈ (tStage s).dom ↔ 1 ≤ i ∧ 1 ≤ j ∧ taskIdx (.pair i j) < s) :=
  (stagePrefix s).dom_iff_taskIdx_lt le_rfl

/-- The limit oracle `O = ⋃_{s ≥ 0} w_s` of Theorem 6 (Dose, MFCS 2019). -/
noncomputable def oracleO : Set (List Bool) :=
  {q | ∃ s, dyad q < (wStage s).length ∧ q ∈ toOracle (wStage s)}

/-- Every stage partial oracle `w_s` is extended by the limit oracle `oracleO`. -/
theorem totalExtends_oracleO (s : ℕ) : TotalExtends (wStage s) oracleO := by
  rw [totalExtends_iff]
  intro q hq
  change (∃ s', dyad q < (wStage s').length ∧ q ∈ toOracle (wStage s')) ↔ q ∈ toOracle (wStage s)
  constructor
  · rintro ⟨s', hqs', hmem'⟩
    rcases le_total s s' with hle | hle
    · exact (toOracle_mem_iff_of_extends (wStage_mono hle) hq).mp hmem'
    · exact (toOracle_mem_iff_of_extends (wStage_mono hle) hqs').mpr hmem'
  · intro hmem
    exact ⟨s, hq, hmem⟩

private theorem defAccepts_to_oracleO {s i : ℕ} {x : List Bool}
    (h : DefAccepts (wStage s) i x) : MAccepts oracleO i x := by
  obtain ⟨p, hp⟩ := defAccepts_iff.mp h
  exact (mAccepts_iff _ _ _).mpr ⟨p, (defAcceptsPath_congr_total hp (totalExtends_oracleO s)).1⟩

private theorem defRejects_to_oracleO {s i : ℕ} {x : List Bool}
    (h : DefRejects (wStage s) i x) : ¬MAccepts oracleO i x := by
  intro hacc
  obtain ⟨p, hp⟩ := (mAccepts_iff _ _ _).mp hacc
  have hlen : p.length = witLenM i (clockM i x) x := pathAcceptsM_length hp
  obtain ⟨hnot, hqs⟩ := defRejects_iff.mp h p hlen
  have hcongr := pathAcceptsM_congr (O₁ := toOracle (wStage s)) (O₂ := oracleO)
    fun q hq => totalExtends_apply (totalExtends_oracleO s) (hqs q hq)
  exact hnot (hcongr.1.mp hp)

private theorem defTwoPaths_to_oracleO {s i : ℕ} {x : List Bool}
    (h : DefTwoPaths (wStage s) i x) : 2 ≤ acceptCountM oracleO i x := by
  obtain ⟨p₁, p₂, hne, h1, h2⟩ := defTwoPaths_iff.mp h
  exact two_le_acceptCountM_of_distinct hne
    (defAcceptsPath_congr_total h1 (totalExtends_oracleO s)).1
    (defAcceptsPath_congr_total h2 (totalExtends_oracleO s)).1

private theorem mem_oracleO_iff_mem_wordsAtLen {s m : ℕ}
    (hlen : 2 ^ (m + 1) - 1 ≤ (wStage s).length) {x : List Bool} (hx : x.length = m) :
    x ∈ oracleO ↔ x ∈ wordsAtLen (wStage s) m := by
  have hlt : dyad x < (wStage s).length := by
    have := (length_eq_iff_dyad_bounds x m).mp hx |>.2
    omega
  rw [mem_wordsAtLen, totalExtends_apply (totalExtends_oracleO s) hlt]
  simp [hx]

/-! ### Part 1 of Theorem 6: no `DisjNP^O` pair is hard for `NP^O ∩ coNP^O` -/

/-- **Theorem 6 (Part 1)**: `DisjNP^{oracleO}` contains no pair `≤_m^{p,oracleO}`-hard for
`NP^{oracleO} ∩ coNP^{oracleO}`. -/
theorem theorem6_no_disjNP_hard :
    ¬∃ P ∈ DisjNPWithOracle oracleO, PairHardForNPInterCoNPWithOracle oracleO P := by
  rintro ⟨⟨L₁, L₂⟩, hP_mem, hP_hard⟩
  obtain ⟨hL1, hL2, hdisj⟩ := mem_disjNPWithOracle.mp hP_mem
  obtain ⟨i, hi1, _, hMi⟩ := exists_index_M_of_NPWithOracle oracleO hL1 1
  obtain ⟨j, hj_gt, hj1, hMj⟩ := exists_index_M_of_NPWithOracle oracleO hL2 (i + 1)
  dsimp only at hMi hMj
  have hij : i ≠ j := by omega
  let s_p : ℕ := taskIdx (.pair i j) + 1
  have hmem_p : Sum.inr (i, j) ∈ (tStage s_p).dom :=
    ((tStage_dom_iff s_p).2 i j).mpr ⟨hi1, hj1, Nat.lt_succ_self _⟩
  have hval_ne0 : (tStage s_p).val (.inr (i, j)) ≠ 0 := by
    intro h0
    obtain ⟨x, hx1, hx2⟩ := (isValid_stage s_p).v2 i j hij hmem_p h0
    have h1 : x ∈ L₁ := by
      rw [← hMi, mem_MLang_iff]
      exact defAccepts_to_oracleO hx1
    have h2 : x ∈ L₂ := by
      rw [← hMj, mem_MLang_iff]
      exact defAccepts_to_oracleO hx2
    exact Set.disjoint_left.mp hdisj h1 h2
  obtain ⟨p, hp3, hp_val⟩ : ∃ p, IsPrimeMod4Three p ∧ (tStage s_p).val (.inr (i, j)) = -(p : ℤ) :=
    ((tStage s_p).range_offdiag i j hij hmem_p).resolve_left hval_ne0
  have hp_ge2 : 2 ≤ p := by have := hp3.ge_three; omega
  have hp_ne0 : p ≠ 0 := by omega
  have hcard_one : ∀ k ≥ 1, ∃! x : List Bool, x.length = p ^ k ∧ x ∈ oracleO := by
    intro k hk
    let s1 := max s_p (2 ^ (p ^ k + 1) - 1)
    have hle_sp : s_p ≤ s1 := le_max_left _ _
    have hlen_s1 : 2 ^ (p ^ k + 1) - 1 ≤ (wStage s1).length :=
      le_trans (le_max_right _ _) (wStage_length_ge s1)
    have ht_ext := tStage_mono hle_sp
    have hcard := ((isValid_stage s1).v3 i j p hij (ht_ext.dom_subset hmem_p) hp3
      ((ht_ext.val_eq hmem_p).trans hp_val) k hk).2 hlen_s1
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcard
    have hx₀_w : x₀ ∈ wordsAtLen (wStage s1) (p ^ k) := by
      rw [hx₀]; exact Finset.mem_singleton_self _
    have hx₀_len : x₀.length = p ^ k := (mem_wordsAtLen.mp hx₀_w).1
    refine ⟨x₀, ⟨hx₀_len, (mem_oracleO_iff_mem_wordsAtLen hlen_s1 hx₀_len).mpr hx₀_w⟩,
      fun y ⟨hylen, hyO⟩ => ?_⟩
    have hy_w := (mem_oracleO_iff_mem_wordsAtLen hlen_s1 hylen).mp hyO
    rw [hx₀, Finset.mem_singleton] at hy_w
    exact hy_w
  have hA_in : langA p oracleO ∈ NPWithOracle oracleO encBits ∩ coNPWithOracle oracleO encBits := by
    refine ⟨langA_mem_NPWithOracle hp_ge2 oracleO, ?_⟩
    rw [mem_coNPWithOracle, langA_eq_compl_langB oracleO hcard_one, compl_compl]
    exact langB_mem_NPWithOracle hp_ge2 oracleO
  have hred := (pairHardForNPInterCoNPWithOracle_iff.mp hP_hard) (langA p oracleO) hA_in
  obtain ⟨f, hf, hf1, hf2⟩ :=
    pairReducibleWithOracle_iff.mp (langReducibleToPairWithOracle_iff.mp hred)
  obtain ⟨r, hr1, _, hFr⟩ := exists_index_evalF oracleO hf 1
  let s_t : ℕ := taskIdx (.triple i j r)
  have hsp_le_st : s_p ≤ s_t := taskIdx_pair_lt_triple i j r
  have hsp_st := stage_step_spec s_t
  have hτ_st : taskEnum s_t = .triple i j r :=
    taskEnum_taskIdx (Task.valid_triple_iff.mpr ⟨hi1, hj1, hr1⟩)
  rw [hτ_st, stepSpec_triple_iff] at hsp_st
  have hval_st : (tStage s_t).val (.inr (i, j)) = -(p : ℤ) :=
    ((tStage_mono hsp_le_st).val_eq hmem_p).trans hp_val
  have hdiag := diagSucceeded_iff.mp (hsp_st.2 p hval_st hp_ne0)
  obtain ⟨k, hk, hcases⟩ := hdiag
  dsimp only at hcases
  simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte] at hcases
  let x0 := List.replicate (p ^ k) false
  rcases hcases with ⟨htr, hA, hRejI⟩ | ⟨htr, hB, hRejJ⟩
  · have hfx : f x0 = evalF (toOracle (wStage (s_t + 1))) r x0 := by
      rw [← hFr x0]
      exact (transducerDefined_congr_total htr (totalExtends_oracleO (s_t + 1))).1
    have hxA : x0 ∈ langA p oracleO := hA oracleO (totalExtends_oracleO (s_t + 1))
    have hacc : MAccepts oracleO i (evalF (toOracle (wStage (s_t + 1))) r x0) := by
      rw [← hfx, ← mem_MLang_iff, hMi]
      exact hf1 x0 hxA
    exact defRejects_to_oracleO hRejI hacc
  · have hfx : f x0 = evalF (toOracle (wStage (s_t + 1))) r x0 := by
      rw [← hFr x0]
      exact (transducerDefined_congr_total htr (totalExtends_oracleO (s_t + 1))).1
    have hxB : x0 ∈ langB p oracleO := hB oracleO (totalExtends_oracleO (s_t + 1))
    have hx_notA : x0 ∈ (langA p oracleO)ᶜ := by
      rw [langA_eq_compl_langB oracleO hcard_one, compl_compl]
      exact hxB
    have hacc : MAccepts oracleO j (evalF (toOracle (wStage (s_t + 1))) r x0) := by
      rw [← hfx, ← mem_MLang_iff, hMj]
      exact hf2 x0 hx_notA
    exact defRejects_to_oracleO hRejJ hacc

/-- Immediate corollary of Theorem 6: `DisjNP^{oracleO}` contains no `≤_m^{pp,oracleO}`-complete
pair. -/
theorem theorem6_no_disjNP_complete : ¬∃ P, DisjNPCompleteWithOracle oracleO P :=
  not_exists_disjNPComplete_of_not_hard theorem6_no_disjNP_hard

/-- Immediate corollary of Theorem 6: `NP^{oracleO} ∩ coNP^{oracleO}` contains no
`≤_m^{p,oracleO}`-complete language. -/
theorem theorem6_no_NPInterCoNP_complete :
    ¬∃ L, PolyTimeCompleteWithOracle oracleO
      (NPWithOracle oracleO encBits ∩ coNPWithOracle oracleO encBits) L :=
  not_exists_npInterCoNPComplete_of_not_hard theorem6_no_disjNP_hard

/-! ### Part 3 of Theorem 6: `UP^O` has no `≤_m^{p,O}`-complete language -/

/-- **Theorem 6 (Part 3)**: `UP^{oracleO}` contains no `≤_m^{p,oracleO}`-complete language. -/
theorem theorem6_no_UP_complete :
    ¬∃ L, PolyTimeCompleteWithOracle oracleO (UPWithOracle oracleO encBits) L := by
  rintro ⟨L, hL_comp⟩
  obtain ⟨hL_mem, hL_hard⟩ := polyTimeCompleteWithOracle_iff.mp hL_comp
  obtain ⟨i, hi1, _, hcnt, hMi⟩ := exists_index_M_of_UPWithOracle oracleO hL_mem 1
  let s_p : ℕ := taskIdx (.pair i i) + 1
  have hmem_p : Sum.inr (i, i) ∈ (tStage s_p).dom :=
    ((tStage_dom_iff s_p).2 i i).mpr ⟨hi1, hi1, Nat.lt_succ_self _⟩
  have hval_ne0 : (tStage s_p).val (.inr (i, i)) ≠ 0 := by
    intro h0
    obtain ⟨x, htwo⟩ := (isValid_stage s_p).v6 i hmem_p h0
    have h2 := defTwoPaths_to_oracleO htwo
    have h1 := hcnt x
    omega
  obtain ⟨q, hq1, hq_val⟩ : ∃ q, IsPrimeMod4One q ∧ (tStage s_p).val (.inr (i, i)) = -(q : ℤ) :=
    ((tStage s_p).range_diag i hmem_p).resolve_left hval_ne0
  have hq_ge2 : 2 ≤ q := by have := hq1.ge_three; omega
  have hq_ne0 : q ≠ 0 := by omega
  have hcard_le : ∀ k ≥ 1, ∀ x y : List Bool, x.length = q ^ k → y.length = q ^ k →
      x ∈ oracleO → y ∈ oracleO → x = y := by
    intro k hk x y hxlen hylen hxO hyO
    let s1 := max s_p (2 ^ (q ^ k + 1) - 1)
    have hle_sp : s_p ≤ s1 := le_max_left _ _
    have hlen_s1 : 2 ^ (q ^ k + 1) - 1 ≤ (wStage s1).length :=
      le_trans (le_max_right _ _) (wStage_length_ge s1)
    have ht_ext := tStage_mono hle_sp
    have hle1 := (isValid_stage s1).v7 i q (ht_ext.dom_subset hmem_p) hq1
      ((ht_ext.val_eq hmem_p).trans hq_val) k hk
    exact Finset.card_le_one.mp hle1 x
      ((mem_oracleO_iff_mem_wordsAtLen hlen_s1 hxlen).mp hxO) y
      ((mem_oracleO_iff_mem_wordsAtLen hlen_s1 hylen).mp hyO)
  have hC_UP : langC q oracleO ∈ UPWithOracle oracleO encBits :=
    langC_mem_UPWithOracle hq_ge2 oracleO hcard_le
  obtain ⟨f, hf, hred⟩ := polyTimeReducibleWithOracle_iff.mp
    ((polyTimeHardWithOracle_iff.mp hL_hard) (langC q oracleO) hC_UP)
  obtain ⟨r, hr1, _, hFr⟩ := exists_index_evalF oracleO hf 1
  let s_t : ℕ := taskIdx (.triple i i r)
  have hsp_le_st : s_p ≤ s_t := taskIdx_pair_lt_triple i i r
  have hsp_st := stage_step_spec s_t
  have hτ_st : taskEnum s_t = .triple i i r :=
    taskEnum_taskIdx (Task.valid_triple_iff.mpr ⟨hi1, hi1, hr1⟩)
  rw [hτ_st, stepSpec_triple_iff] at hsp_st
  have hval_st : (tStage s_t).val (.inr (i, i)) = -(q : ℤ) :=
    ((tStage_mono hsp_le_st).val_eq hmem_p).trans hq_val
  have hdiag := diagSucceeded_iff.mp (hsp_st.2 q hval_st hq_ne0)
  obtain ⟨k, hk, hcases⟩ := hdiag
  dsimp only at hcases
  simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hcases
  let x0 := List.replicate (q ^ k) false
  rcases hcases with ⟨htr, hC, hRejI⟩ | ⟨htr, hNotC, hAccI⟩
  · have hfx : f x0 = evalF (toOracle (wStage (s_t + 1))) r x0 := by
      rw [← hFr x0]
      exact (transducerDefined_congr_total htr (totalExtends_oracleO (s_t + 1))).1
    have hxC : x0 ∈ langC q oracleO := hC oracleO (totalExtends_oracleO (s_t + 1))
    have hacc : MAccepts oracleO i (evalF (toOracle (wStage (s_t + 1))) r x0) := by
      rw [← hfx, ← mem_MLang_iff, hMi]
      exact (hred x0).mp hxC
    exact defRejects_to_oracleO hRejI hacc
  · have hfx : f x0 = evalF (toOracle (wStage (s_t + 1))) r x0 := by
      rw [← hFr x0]
      exact (transducerDefined_congr_total htr (totalExtends_oracleO (s_t + 1))).1
    have hxNotC : x0 ∉ langC q oracleO := hNotC oracleO (totalExtends_oracleO (s_t + 1))
    have hacc : f x0 ∈ L := by
      rw [← hMi, hfx, mem_MLang_iff]
      exact defAccepts_to_oracleO hAccI
    exact hxNotC ((hred x0).mpr hacc)

/-! ### Part 2 of Theorem 6: `P^O`-optimal proof systems for `K^O` and all nonempty `NP^O` sets -/

private theorem all_false_eq_replicate' (w : List Bool) :
    w.all (fun b => !b) = true ↔ w = List.replicate w.length false := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b
    · simp only [List.all_cons, Bool.not_false, Bool.true_and, List.length_cons,
        List.replicate_succ, List.cons.injEq, true_and]
      exact ih
    · simp [List.replicate_succ]

private theorem cappedPow_add_eq_iff (a i t : ℕ) :
    cappedPow (t + 1) a i + i = t ↔ a ^ i + i = t := by
  rw [cappedPow_eq]
  constructor
  · intro h
    have hmin_lt : min (t + 1) (a ^ i) < t + 1 := by omega
    have hlt : a ^ i < t + 1 := by
      by_contra hge
      rw [min_eq_left (Nat.le_of_not_lt hge)] at hmin_lt
      omega
    rw [min_eq_right (le_of_lt hlt)] at h
    exact h
  · intro h
    rw [min_eq_right (by omega)]
    exact h

/-- Polynomial-time parser extracting `y` from a codeword `codeword i x y` (`1 ≤ i`). -/
private def parseCodeword (w : List Bool) : Option (List Bool) :=
  match tupleDecode w with
  | some [u0, u1, x, y] =>
    if u0.all (fun b => !b) && u1.all (fun b => !b) && decide (1 ≤ u0.length) &&
        decide (cappedPow (u1.length + 1) x.length u0.length + u0.length = u1.length) then
      some y
    else none
  | _ => none

private theorem parseCodeword_eq_some_iff (w y : List Bool) :
    parseCodeword w = some y ↔ ∃ i x, 1 ≤ i ∧ w = codeword i x y := by
  constructor
  · intro h
    unfold parseCodeword at h
    cases hdec : tupleDecode w with
    | none => simp [hdec] at h
    | some xs =>
      rw [hdec] at h
      match xs with
      | [u0, u1, x, y'] =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        split_ifs at h with hc
        simp only [Option.some.injEq] at h
        subst y'
        have hu0 := (all_false_eq_replicate' u0).mp hc.1.1.1
        have hu1 := (all_false_eq_replicate' u1).mp hc.1.1.2
        have hpow := (cappedPow_add_eq_iff x.length u0.length u1.length).mp hc.2
        have hw := tupleDecode_eq_some_iff.mp hdec
        refine ⟨u0.length, x, hc.1.2, ?_⟩
        rw [hw, codeword_eq_tupleEncode, hpow, ← hu0, ← hu1]
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases h
  · rintro ⟨i, x, hi, rfl⟩
    unfold parseCodeword
    rw [codeword_eq_tupleEncode, tupleDecode_tupleEncode]
    have h0 : (List.replicate i false).all (fun b => !b) = true := by
      rw [all_false_eq_replicate', List.length_replicate]
    have h1 : (List.replicate (x.length ^ i + i) false).all (fun b => !b) = true := by
      rw [all_false_eq_replicate', List.length_replicate]
    have h2 : cappedPow (x.length ^ i + i + 1) x.length i + i = x.length ^ i + i :=
      (cappedPow_add_eq_iff x.length i (x.length ^ i + i)).mpr rfl
    simp [h0, h1, hi, h2]

private theorem computableInPolyTime_parseCodeword :
    ComputableInPolyTime parseCodeword encBits (encOption encBits) := by
  let check : List (List Bool) → Option (List Bool) := fun xs =>
    if decide (xs.length = 4) then
      let u0 := xs.getD 0 []
      let u1 := xs.getD 1 []
      let x := xs.getD 2 []
      let y := xs.getD 3 []
      if u0.all (fun b => !b) && u1.all (fun b => !b) && decide (1 ≤ u0.length) &&
          decide (cappedPow (u1.length + 1) x.length u0.length + u0.length = u1.length) then
        some y
      else none
    else none
  have hcheck : ComputableInPolyTime check (encList encBits) (encOption encBits) := by
    have hlen4 : ComputableInPolyTime (fun xs : List (List Bool) => decide (xs.length = 4))
        (encList encBits) encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_list encBits)
        (ComputableInPolyTime.const 4)
    have hget (k : ℕ) : ComputableInPolyTime (fun xs : List (List Bool) => xs.getD k [])
        (encList encBits) encBits :=
      (ComputableInPolyTime.listGetD (encA := encBits) []).comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const k))
    have hall (k : ℕ) : ComputableInPolyTime
        (fun xs : List (List Bool) => (xs.getD k []).all (fun b => !b)) (encList encBits) encBool :=
      ComputableInPolyTime.allWithEncoding (encA := encBool) (encL := encBits)
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd encBool encBool))
        (ComputableInPolyTime.const true) (hget k)
    have hlen (k : ℕ) : ComputableInPolyTime
        (fun xs : List (List Bool) => (xs.getD k []).length) (encList encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp (hget k)
    have hpos0 : ComputableInPolyTime
        (fun xs : List (List Bool) => decide (1 ≤ (xs.getD 0 []).length))
        (encList encBits) encBool :=
      ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod (hlen 0))
    have hcap : ComputableInPolyTime
        (fun xs : List (List Bool) =>
          cappedPow ((xs.getD 1 []).length + 1) (xs.getD 2 []).length (xs.getD 0 []).length)
        (encList encBits) encUnary :=
      computableInPolyTime_cappedPow.comp
        (((ComputableInPolyTime.unary_add.comp ((hlen 1).prod (ComputableInPolyTime.const 1))).prod
          (hlen 2)).prod (hlen 0))
    have hpeq : ComputableInPolyTime
        (fun xs : List (List Bool) =>
          decide (cappedPow ((xs.getD 1 []).length + 1) (xs.getD 2 []).length
            (xs.getD 0 []).length + (xs.getD 0 []).length = (xs.getD 1 []).length))
        (encList encBits) encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_add.comp (hcap.prod (hlen 0))) (hlen 1)
    have hcond : ComputableInPolyTime
        (fun xs : List (List Bool) =>
          (xs.getD 0 []).all (fun b => !b) && (xs.getD 1 []).all (fun b => !b) &&
            decide (1 ≤ (xs.getD 0 []).length) &&
            decide (cappedPow ((xs.getD 1 []).length + 1) (xs.getD 2 []).length
              (xs.getD 0 []).length + (xs.getD 0 []).length = (xs.getD 1 []).length))
        (encList encBits) encBool :=
      ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp ((hall 0).prod (hall 1))).prod hpos0)).prod hpeq)
    exact hlen4.ite
      (hcond.ite ((ComputableInPolyTime.optionSome encBits).comp (hget 3))
        (ComputableInPolyTime.const none))
      (ComputableInPolyTime.const none)
  refine (ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : List Bool) (xs : List (List Bool)) => check xs)
    computableInPolyTime_tupleDecode (ComputableInPolyTime.const none)
    (hcheck.comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun w => ?_
  unfold parseCodeword check
  cases tupleDecode w with
  | none => rfl
  | some xs =>
    match xs with
    | [u0, u1, x, y] => rfl
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp

private theorem computableInPolyTime_lookupTable (tbl : List (List Bool × List Bool)) :
    ComputableInPolyTime
      (fun x : List Bool => (tbl.find? fun kv => decide (kv.1 = x)).map Prod.snd)
      encBits (encOption encBits) := by
  induction tbl with
  | nil =>
    simpa using (ComputableInPolyTime.const (none : Option (List Bool)) :
      ComputableInPolyTime (fun _ : List Bool => none) encBits (encOption encBits))
  | cons kv rest ih =>
    have hcmp : ComputableInPolyTime (fun x : List Bool => decide (kv.1 = x)) encBits encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.const kv.1) ComputableInPolyTime.id'
    refine (hcmp.ite (ComputableInPolyTime.const (some kv.2)) ih).of_enc_eq fun x => ?_
    simp only [List.find?_cons]
    cases h : decide (kv.1 = x) <;> simp

private theorem computableInPolyTimeWithOracle_congr'' {α β : Type} {O : Set (List Bool)}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTimeWithOracle O f encA encB) (h : ∀ a, f a = g a) :
    ComputableInPolyTimeWithOracle O g encA encB := by
  rwa [show f = g from funext h] at hf

/-- **Theorem 6 (Part 2a)**: the `NP^{oracleO}`-complete language `K_lang oracleO` admits a
`P^{oracleO}`-optimal proof system. -/
theorem theorem6_K_has_pOptimal :
    HasPOptimalProofSystemWithOracle oracleO encBits (K_lang oracleO) := by
  classical
  obtain ⟨pK, VK, hVK, hKspec⟩ := K_lang_mem_NPWithOracle oracleO
  obtain ⟨y₀, hy₀⟩ := K_lang_nonempty oracleO
  let P₀ : ProofSystemWithOracle oracleO encBits (K_lang oracleO) :=
    ProofSystemWithOracle.ofVerifier Decoder.bits hVK hKspec hy₀
  let g : List Bool → List Bool := fun u =>
    match u with
    | [] => P₀ []
    | false :: v => P₀ v
    | true :: w =>
      match parseCodeword w with
      | some y => if decide (w ∈ oracleO) then y else P₀ []
      | none => P₀ []
  have hg_comp : ComputableInPolyTimeWithOracle oracleO g encBits encBits := by
    have hP0_tail : ComputableInPolyTimeWithOracle oracleO (fun u : List Bool => P₀ u.tail)
        encBits encBits :=
      P₀.computable.preprocess ComputableInPolyTime.bitsTail
    have hmem_raw : ComputableInPolyTimeWithOracle oracleO
        (fun x : List Bool => decide (x ∈ oracleO)) encBits encBool :=
      ⟨fun x => queryBit x, isOraclePPTOn_queryBit ComputableInPolyTime.id',
        fun x => interpret_queryBit oracleO x⟩
    have hmem_tail : ComputableInPolyTimeWithOracle oracleO
        (fun u : List Bool => decide (u.tail ∈ oracleO)) encBits encBool :=
      hmem_raw.preprocess ComputableInPolyTime.bitsTail
    have hpair : ComputableInPolyTimeWithOracle oracleO
        (fun u : List Bool => (P₀ u.tail, decide (u.tail ∈ oracleO)))
        encBits (encPair encBits encBool) :=
      hP0_tail.prod hmem_tail
    have hpost : ComputableInPolyTime
        (fun p : List Bool × (List Bool × Bool) =>
          if p.1.isEmpty then P₀ []
          else if p.1.headD false then
            match parseCodeword p.1.tail with
            | some y => if p.2.2 then y else P₀ []
            | none => P₀ []
          else p.2.1)
        (encPair encBits (encPair encBits encBool)) encBits := by
      let Inp := List Bool × (List Bool × Bool)
      let encI : Inp ↪ List Bool := encPair encBits (encPair encBits encBool)
      have hu : ComputableInPolyTime (fun p : Inp => p.1) encI encBits :=
        ComputableInPolyTime.fst _ _
      have hP0v : ComputableInPolyTime (fun p : Inp => p.2.1) encI encBits :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have hbit : ComputableInPolyTime (fun p : Inp => p.2.2) encI encBool :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have hisE : ComputableInPolyTime (fun p : Inp => p.1.isEmpty) encI encBool :=
        ComputableInPolyTime.bitsIsEmpty.comp hu
      have hhd : ComputableInPolyTime (fun p : Inp => p.1.headD false) encI encBool :=
        (ComputableInPolyTime.headD false).comp hu
      have hparse : ComputableInPolyTime (fun p : Inp => parseCodeword p.1.tail)
          encI (encOption encBits) :=
        computableInPolyTime_parseCodeword.comp (ComputableInPolyTime.bitsTail.comp hu)
      have htrue_branch : ComputableInPolyTime
          (fun p : Inp =>
            match parseCodeword p.1.tail with
            | some y => if p.2.2 then y else P₀ []
            | none => P₀ []) encI encBits :=
        (ComputableInPolyTime.optionElimWithInput
          (body := fun (p : Inp) (y : List Bool) => if p.2.2 then y else P₀ [])
          hparse (ComputableInPolyTime.const (P₀ []))
          ((hbit.comp (ComputableInPolyTime.fst _ _)).ite
            (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const (P₀ [])))).of_enc_eq
          fun p => by cases parseCodeword p.1.tail <;> rfl
      exact hisE.ite (ComputableInPolyTime.const (P₀ [])) (hhd.ite htrue_branch hP0v)
    refine computableInPolyTimeWithOracle_congr''
      (((ComputableInPolyTime.id'.computableInPolyTimeWithOracle oracleO).prod hpair).map hpost)
      fun u => ?_
    rcases u with _ | ⟨_ | _, v⟩ <;> rfl
  have hg_range : Set.range g = K_lang oracleO := by
    refine Set.Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨u, rfl⟩
      rcases u with _ | ⟨_ | _, v⟩
      · exact P₀.mem []
      · exact P₀.mem v
      · dsimp only [g]
        cases hp : parseCodeword v with
        | none => exact P₀.mem []
        | some y =>
          split_ifs with hmem
          · obtain ⟨i, x, hi, rfl⟩ := (parseCodeword_eq_some_iff v y).mp hp
            have hO : codeword i x y ∈ oracleO := of_decide_eq_true hmem
            let s := dyad (codeword i x y) + 1
            have hlt : dyad (codeword i x y) < (wStage s).length :=
              lt_of_lt_of_le (Nat.lt_succ_self _) (wStage_length_ge s)
            have hcw : codeword i x y ∈ toOracle (wStage s) :=
              (totalExtends_apply (totalExtends_oracleO s) hlt).mp hO
            have hy_w : y ∈ K_lang (toOracle (wStage s)) :=
              ((isValid_stage s).v1 i x y hi hcw).2
            have hdyad_y : dyad y ≤ (wStage s).length :=
              le_of_lt ((dyad_target_lt_codeword i x y).trans hlt)
            exact (lemma5_mem_K_iff_partial hdyad_y (totalExtends_oracleO s)).mpr hy_w
          · exact P₀.mem []
    · obtain ⟨v, hv⟩ := P₀.exists_eq hy
      exact ⟨false :: v, hv⟩
  let P_opt : ProofSystemWithOracle oracleO encBits (K_lang oracleO) :=
    ⟨g, hg_comp, hg_range⟩
  rw [hasPOptimalProofSystemWithOracle_iff]
  refine ⟨P_opt, ProofSystemWithOracle.isPOptimal_iff.mpr fun Q => ?_⟩
  rw [ProofSystemWithOracle.pSimulates_iff]
  obtain ⟨i, hi1, _, hFi⟩ := exists_index_evalF oracleO Q.computable 1
  let s_f : ℕ := taskIdx (.f i) + 1
  have hmem_f : Sum.inl i ∈ (tStage s_f).dom :=
    ((tStage_dom_iff s_f).1 i).mpr ⟨hi1, Nat.lt_succ_self _⟩
  have hval_pos : 0 < (tStage s_f).val (.inl i) := by
    have hge := (tStage s_f).range_inl i hmem_f
    by_contra hnot
    have h0 : (tStage s_f).val (.inl i) = 0 := by omega
    obtain ⟨x, hdef, hnotK⟩ := (isValid_stage s_f).v4 i hmem_f h0
    have hQx_eq : evalF (toOracle (wStage s_f)) i x = Q x := by
      rw [← hFi x]
      exact (transducerDefined_congr_total hdef (totalExtends_oracleO s_f)).1.symm
    let s1 := max s_f (dyad (Q x))
    have hdyad_le : dyad (Q x) ≤ (wStage s1).length :=
      le_trans (le_max_right _ _) (wStage_length_ge s1)
    have hnotK_s1 : Q x ∉ K_lang (toOracle (wStage s1)) := by
      rw [← hQx_eq]; exact hnotK (wStage s1) (wStage_mono (le_max_left _ _))
    exact hnotK_s1 ((lemma5_mem_K_iff_partial hdyad_le (totalExtends_oracleO s1)).mp (Q.mem x))
  let L₀ : ℕ := ((tStage s_f).val (.inl i)).toNat
  -- Every `x` with `L₀ ≤ dyad x` has `codeword i x (Q x) ∈ oracleO`.
  have hcw_in_O : ∀ x : List Bool, L₀ ≤ dyad x → codeword i x (Q x) ∈ oracleO := by
    intro x hlo_x
    have hx_lt_cw : dyad x < dyad (codeword i x (Q x)) := by
      apply dyad_lt_of_length_lt
      rw [length_codeword]; omega
    let s1 := max s_f (dyad (codeword i x (Q x)) + 1)
    have hle_sf : s_f ≤ s1 := le_max_left _ _
    have hcw_lt : dyad (codeword i x (Q x)) < (wStage s1).length :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) (wStage_length_ge s1))
    have hdef_s1 : TransducerDefined (wStage s1) i x := by
      rw [transducerDefined_iff]
      intro q hq
      have hq_lt : q.length < (codeword i x (Q x)).length := by
        have := length_mem_queriesF_le hq
        have := claim7_codeword_bounds i x (Q x)
        omega
      exact (dyad_lt_of_length_lt hq_lt).trans hcw_lt
    have heval_s1 : evalF (toOracle (wStage s1)) i x = Q x := by
      rw [← hFi x]
      exact (transducerDefined_congr_total hdef_s1 (totalExtends_oracleO s1)).1.symm
    have ht_ext := tStage_mono hle_sf
    have hmem_s1 : Sum.inl i ∈ (tStage s1).dom := ht_ext.dom_subset hmem_f
    have hval_s1 : (tStage s1).val (.inl i) = (tStage s_f).val (.inl i) := ht_ext.val_eq hmem_f
    have hcw_w : codeword i x (Q x) ∈ toOracle (wStage s1) := by
      have h5 := (isValid_stage s1).v5 i x hmem_s1 (by rw [hval_s1]; exact hval_pos)
        (by rw [hval_s1, heval_s1]; change L₀ ≤ dyad (codeword i x (Q x)); omega)
        (by rw [heval_s1]; exact hcw_lt)
      rwa [heval_s1] at h5
    exact (totalExtends_apply (totalExtends_oracleO s1) hcw_lt).mpr hcw_w
  -- Build finite lookup table for the `< L₀` exceptions.
  let vFor (m : ℕ) : List Bool := Classical.choose (P₀.exists_eq (Q.mem (dyadInv m)))
  have hvFor_spec (m : ℕ) : P₀ (vFor m) = Q (dyadInv m) :=
    Classical.choose_spec (P₀.exists_eq (Q.mem (dyadInv m)))
  let tbl : List (List Bool × List Bool) :=
    (List.range L₀).map fun m => (dyadInv m, false :: vFor m)
  let t : List Bool → List Bool := fun x =>
    match (tbl.find? fun kv => decide (kv.1 = x)).map Prod.snd with
    | some π => π
    | none => true :: codeword i x (Q x)
  have ht_comp : ComputableInPolyTimeWithOracle oracleO t encBits encBits := by
    have htbl := computableInPolyTime_lookupTable tbl
    have hcw_fn : ComputableInPolyTimeWithOracle oracleO
        (fun x : List Bool => true :: codeword i x (Q x)) encBits encBits := by
      have hclk : ComputableInPolyTime (fun x : List Bool => x.length ^ i + i) encBits encUnary :=
        ComputableInPolyTime.unary_add.comp
          (((ComputableInPolyTime.unary_pow i).comp ComputableInPolyTime.length_bits).prod
            (ComputableInPolyTime.const i))
      have h0 : ComputableInPolyTime (fun _ : List Bool => List.replicate i false)
          encBits encBits := ComputableInPolyTime.const _
      have h1 : ComputableInPolyTime (fun x : List Bool => List.replicate (x.length ^ i + i) false)
          encBits encBits := (ComputableInPolyTime.bitsReplicate false).comp hclk
      have hpre : ComputableInPolyTimeWithOracle oracleO
          (fun x : List Bool =>
            [List.replicate i false, List.replicate (x.length ^ i + i) false, x, Q x])
          encBits (encList encBits) := by
        have hnil : ComputableInPolyTimeWithOracle oracleO
            (fun _ : List Bool => ([] : List (List Bool))) encBits (encList encBits) :=
          (ComputableInPolyTime.const ([] : List (List Bool))).computableInPolyTimeWithOracle
            oracleO
        have hq : ComputableInPolyTimeWithOracle oracleO (fun x : List Bool => [Q x])
            encBits (encList encBits) :=
          (Q.computable.prod hnil).map (ComputableInPolyTime.cons encBits)
        have hxq : ComputableInPolyTimeWithOracle oracleO (fun x : List Bool => x :: [Q x])
            encBits (encList encBits) :=
          ((ComputableInPolyTime.id'.computableInPolyTimeWithOracle oracleO).prod hq).map
            (ComputableInPolyTime.cons encBits)
        have h1xq : ComputableInPolyTimeWithOracle oracleO
            (fun x : List Bool => List.replicate (x.length ^ i + i) false :: x :: [Q x])
            encBits (encList encBits) :=
          ((h1.computableInPolyTimeWithOracle oracleO).prod hxq).map
            (ComputableInPolyTime.cons encBits)
        exact ((h0.computableInPolyTimeWithOracle oracleO).prod h1xq).map
          (ComputableInPolyTime.cons encBits)
      have hcw_raw := hpre.map (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true])
        computableInPolyTime_tupleEncode)
      exact computableInPolyTimeWithOracle_congr'' hcw_raw fun x => by
        simp [codeword_eq_tupleEncode]
    have hboth : ComputableInPolyTimeWithOracle oracleO
        (fun x : List Bool =>
          ((tbl.find? fun kv => decide (kv.1 = x)).map Prod.snd, true :: codeword i x (Q x)))
        encBits (encPair (encOption encBits) encBits) :=
      (htbl.computableInPolyTimeWithOracle oracleO).prod hcw_fn
    refine hboth.map (g := fun p : Option (List Bool) × List Bool =>
      match p.1 with | some π => π | none => p.2) ?_
    exact (ComputableInPolyTime.optionElimWithInput
      (body := fun (_ : Option (List Bool) × List Bool) (π : List Bool) => π)
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.snd _ _)).of_enc_eq fun p => by cases p.1 <;> rfl
  refine ⟨t, ht_comp, fun x => ?_⟩
  change g (t x) = Q x
  dsimp only [t]
  cases hfind : tbl.find? (fun kv => decide (kv.1 = x)) with
  | some kv =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred_b : decide (kv.1 = x) = true :=
      List.find?_some (p := fun kv : List Bool × List Bool => decide (kv.1 = x)) hfind
    have hpred : kv.1 = x := of_decide_eq_true hpred_b
    obtain ⟨m, _, hkv_eq⟩ := List.mem_map.mp hmem
    have hkv1 : kv.1 = dyadInv m := by rw [← hkv_eq]
    have hkv2 : kv.2 = false :: vFor m := by rw [← hkv_eq]
    simp only [Option.map_some, hkv2, g]
    rw [hvFor_spec m, ← hkv1, hpred]
  | none =>
    have hge : L₀ ≤ dyad x := by
      by_contra hlt
      have hmem : (dyadInv (dyad x), false :: vFor (dyad x)) ∈ tbl :=
        List.mem_map.mpr ⟨dyad x, List.mem_range.mpr (Nat.lt_of_not_ge hlt), rfl⟩
      have hfalse := List.find?_eq_none.mp hfind _ hmem
      simp [dyadInv_dyad] at hfalse
    simp only [Option.map_none, g]
    rw [(parseCodeword_eq_some_iff _ (Q x)).mpr ⟨i, x, hi1, rfl⟩]
    simp [hcw_in_O x hge]

/-- **Theorem 6 (Part 2)**: every nonempty set in `NP^{oracleO}` admits a `P^{oracleO}`-optimal
proof system. -/
theorem theorem6_all_NP_have_pOptimal :
    ∀ L ∈ NPWithOracle oracleO encBits, L.Nonempty →
      HasPOptimalProofSystemWithOracle oracleO encBits L :=
  corollary4_pOptimal (K_lang_npCompleteWithOracle oracleO) theorem6_K_has_pOptimal

/-! ### Combined Headline Theorem 6 (Dose, MFCS 2019) -/

/-- **Theorem 6** (Titus Dose, MFCS 2019): There exists an oracle `O` such that:
1. `DisjNP^O` contains no pair `≤_m^{p,O}`-hard for `NP^O ∩ coNP^O` (in particular, neither
   `DisjNP^O` nor `NP^O ∩ coNP^O` has complete problems),
2. every nonempty language in `NP^O` has a `P^O`-optimal proof system, and
3. `UP^O` has no `≤_m^{p,O}`-complete problem. -/
theorem theorem6 :
    ∃ O : Set (List Bool),
      (¬∃ P ∈ DisjNPWithOracle O, PairHardForNPInterCoNPWithOracle O P) ∧
      (∀ L ∈ NPWithOracle O encBits, L.Nonempty → HasPOptimalProofSystemWithOracle O encBits L) ∧
      (¬∃ L, PolyTimeCompleteWithOracle O (UPWithOracle O encBits) L) :=
  ⟨oracleO, theorem6_no_disjNP_hard, theorem6_all_NP_have_pOptimal, theorem6_no_UP_complete⟩

/-- Combined statement of Theorem 6 together with the explicit non-existence of complete disjoint
`NP^O`-pairs and complete `NP^O ∩ coNP^O` problems noted in the introduction and abstract. -/
theorem theorem6_with_corollaries :
    ∃ O : Set (List Bool),
      (¬∃ P ∈ DisjNPWithOracle O, PairHardForNPInterCoNPWithOracle O P) ∧
      (¬∃ P, DisjNPCompleteWithOracle O P) ∧
      (¬∃ L, PolyTimeCompleteWithOracle O (NPWithOracle O encBits ∩ coNPWithOracle O encBits) L) ∧
      (∀ L ∈ NPWithOracle O encBits, L.Nonempty → HasPOptimalProofSystemWithOracle O encBits L) ∧
      (¬∃ L, PolyTimeCompleteWithOracle O (UPWithOracle O encBits) L) :=
  ⟨oracleO, theorem6_no_disjNP_hard, theorem6_no_disjNP_complete,
    theorem6_no_NPInterCoNP_complete, theorem6_all_NP_have_pOptimal, theorem6_no_UP_complete⟩

end Papers.lipics_mfcs_2019_47
