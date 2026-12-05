module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Cook and Turlough Neary,
   "Average-Case Completeness in Tag Systems", lipics-stacs-2019-20, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.20. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_20.HalfTapeMultiSim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Tape Verifier to `HalfTapeNTM` Compiler: Phase 2 & Phase 3 Proofs

This module completes the simulation proof for `multiSimH tm` (defined in `HalfTapeMultiSim.lean`):
* Phase 2 nondeterministic witness guessing (`phase2_forward`, `phase2_backward`);
* Phase 3 deterministic sweep-by-sweep simulation of `Turing.MultiTapeTM` (`detPath_simRead`,
  `detPath_simApplyRight`, `detPath_simApplyLeft`, `detPath_simStep`);
* Master forward and backward soundness theorems (`multiSimH_forward`, `multiSimH_backward`).
-/

public section

namespace Papers.lipics_stacs_2019_20

open Turing Turing.MultiTapeTM

private theorem getD_set_eq {α : Type*} (l : List α) (i : ℕ) (a d : α) (hi : i < l.length) :
    (l.set i a).getD i d = a := by simp [List.getD_eq_getElem?_getD, hi]
private theorem runFrom_zero {k : ℕ} {Γ State : Type} (tm : MultiTapeTM k Γ State)
    {input : List Γ} (c : Cfg k Γ State input) : tm.runFrom c 0 = c := rfl
private theorem runFrom_succ {k : ℕ} {Γ State : Type} (tm : MultiTapeTM k Γ State)
    {input : List Γ} (c : Cfg k Γ State input) (t : ℕ) :
    tm.runFrom c (t + 1) = tm.runFrom (tm.step c) t := Function.iterate_succ_apply tm.step t c

section SimProof
variable {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)

/-! ## 5. Phase-3 Tape Invariant and Phase-2 Guessing -/

/-- Exact representation invariant relating a `Turing.MultiTapeTM` configuration `cfg` on `input`
to a `HalfTapeNTM` tape `cells` with active prefix `L`. -/
private structure SimTapeRel (k : ℕ) {State : Type} (input : List Bool)
    (cfg : Cfg k Bool State input) (L : ℕ) (cells : List (SimCell k)) : Prop where
  hL_ge : 2 ≤ L
  hL_le : L ≤ cells.length
  hsent : ∀ i, (cells.getD i (blankSimCell k)).sentinel = decide (i = 0)
  hused : ∀ i, (cells.getD i (blankSimCell k)).used = decide (i < L)
  hblank : ∀ i, L ≤ i → cells.getD i (blankSimCell k) = blankSimCell k
  hinp0 : (cells.getD 0 (blankSimCell k)).inpSym = none
  hinpIn : ∀ i (hi : i < input.length),
    (cells.getD (i + 1) (blankSimCell k)).inpSym = some input[i]
  hinpOut : ∀ i, input.length < i → (cells.getD i (blankSimCell k)).inpSym = none
  hinpPos : cfg.inputPos.val < L
  hinpHead : ∀ i, (cells.getD i (blankSimCell k)).inpHead = decide (i = cfg.inputPos.val)
  hwPos : ∀ i j, (cells.getD j (blankSimCell k)).workPos i = cfg.workTapes i (j : ℤ)
  hwNeg : ∀ i j, (cells.getD j (blankSimCell k)).workNeg i = cfg.workTapes i (-(j : ℤ) - 1)
  hwPosHead : ∀ i j,
    (cells.getD j (blankSimCell k)).workPosHead i = decide (cfg.workTapePos i = (j : ℤ))
  hwNegHead : ∀ i j,
    (cells.getD j (blankSimCell k)).workNegHead i = decide (cfg.workTapePos i = -(j : ℤ) - 1)
  hwPosBd : ∀ i, 0 ≤ cfg.workTapePos i → (cfg.workTapePos i).toNat < L
  hwNegBd : ∀ i, cfg.workTapePos i < 0 → (-cfg.workTapePos i - 1).toNat < L
private theorem detPath_guessFinish (u : List Bool) {bs inp : List Bool} {L rawPos : ℕ}
    {cells : List (SimCell k)} (hrel : Phase1Rel k bs inp L cells)
    (hinp_pos : 1 ≤ inp.length) (hhead : inp.length + 1 < cells.length) :
    ∃ cells' s, s ≤ inp.length + 5 ∧
      SimTapeRel k inp (tm.initCfg inp) L cells' ∧
      HalfDetPath (multiSimH tm) u s
        ⟨some .guessRet, cells, inp.length, rawPos⟩
        ⟨some (.simRead tm.q₀ .empty none (fun _ => none)), cells', 0, rawPos⟩ := by
  have hret := detPath_walkRight_to_sentinel tm (u := u) (q := .guessRet) (cells := cells)
    (head := inp.length) (rawPos := rawPos) (by omega) hrel.hsent
    (fun c hc => by simp [hc])
  have h0len : 0 < cells.length := by omega
  have h1 := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .guessRet) (cells := cells)
    (head := 0) (rawPos := rawPos) h0len
    (by rw [multiSimH_tr, multiSimH_blank, multiSimTr_guessRet, hrel.hsent 0]; rfl)
  have h1len : 1 < cells.length := by omega
  let c1 := cells.set 0 { cells.getD 0 (blankSimCell k) with workPosHead := fun _ => true }
  have h1' : HalfDetPath (multiSimH tm) u 1
      ⟨some .guessRet, cells, 0, rawPos⟩ ⟨some .setInpHead, c1, 1, rawPos⟩ := by
    have hcell0 : { cells.getD 0 (blankSimCell k) with
        sentinel := true, workPosHead := fun _ => true } =
        { cells.getD 0 (blankSimCell k) with workPosHead := fun _ => true } := by
      cases hc : cells.getD 0 (blankSimCell k) with
      | mk s u lb is ih wp wph wn wnh =>
        have hs : s = true := by have h := hrel.hsent 0; rw [hc] at h; exact h
        subst hs; rfl
    simp only [HalfAction.apply_localAct_left, multiSimH_blank] at h1
    simp only [List.length_set, h1len, ↓reduceIte, decide_true, hcell0] at h1
    exact h1
  have h2 := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .setInpHead) (cells := c1)
    (head := 1) (rawPos := rawPos) (by simpa [c1] using h1len) rfl
  let c2 := c1.set 1 { c1.getD 1 (blankSimCell k) with inpHead := true, used := true }
  simp only [HalfAction.apply_localAct_right, Nat.sub_self] at h2
  have h2' : HalfDetPath (multiSimH tm) u 1
      ⟨some .setInpHead, c1, 1, rawPos⟩ ⟨some .setInpRet, c2, 0, rawPos⟩ := h2
  have h3 := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .setInpRet) (cells := c2)
    (head := 0) (rawPos := rawPos) (by simpa [c2, c1] using h0len) rfl
  have hset0 : c2.set 0 (c2.getD 0 (blankSimCell k)) = c2 := by
    have h0 : 0 < c2.length := by simpa [c2, c1] using h0len
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
    exact List.set_getElem_self h0
  simp only [HalfAction.apply_localAct_stay, multiSimH_blank, hset0] at h3
  have hget2 : ∀ i, c2.getD i (blankSimCell k) =
      if i = 1 then { cells.getD 1 (blankSimCell k) with inpHead := true, used := true }
      else if i = 0 then { cells.getD 0 (blankSimCell k) with workPosHead := fun _ => true }
      else cells.getD i (blankSimCell k) := by
    intro i
    by_cases hi1 : i = 1
    · rw [hi1, getD_set_eq _ _ _ _ (by simpa [c1] using h1len)]
      dsimp only [c1]; rw [getD_set_ne _ _ _ (by omega)]; simp only [↓reduceIte]
    · rw [getD_set_ne _ _ _ hi1]
      dsimp only [c1]
      by_cases hi0 : i = 0
      · rw [hi0, getD_set_eq _ _ _ _ h0len]; simp only [Nat.zero_ne_one, ↓reduceIte]
      · rw [getD_set_ne _ _ _ hi0]; simp only [hi1, hi0, ↓reduceIte]
  have hL2 : 2 ≤ L := by have := hrel.hinp_le; omega
  have hsim : SimTapeRel k inp (tm.initCfg inp) L c2 := by
    refine ⟨hL2, by simpa [c2, c1] using hrel.hL_le,
      fun i => by rw [hget2 i]; split_ifs <;> subst_vars <;> exact hrel.hsent _,
      fun i => by
        rw [hget2 i]; split_ifs with h1 h0
        · subst h1; simp; omega
        · subst h0; exact hrel.hused 0
        · exact hrel.hused i,
      fun i hi => by
        rw [hget2 i]
        have hne1 : i ≠ 1 := by omega
        have hne0 : i ≠ 0 := by omega
        simp only [hne1, hne0, ↓reduceIte]
        exact hrel.hblank i hi,
      by
        rw [hget2 0]
        simp only [Nat.zero_ne_one, ↓reduceIte]
        exact hrel.hinp0,
      fun i hi => by
        rw [hget2 (i + 1)]
        have hne0 : i + 1 ≠ 0 := by omega
        by_cases h1 : i + 1 = 1
        · simp only [h1, ↓reduceIte]; simpa [h1] using hrel.hinpIn i hi
        · simp only [h1, hne0, ↓reduceIte]; exact hrel.hinpIn i hi,
      fun i hi => by
        rw [hget2 i]
        have hne1 : i ≠ 1 := by omega
        have hne0 : i ≠ 0 := by omega
        simp only [hne1, hne0, ↓reduceIte]
        exact hrel.hinpOut i hi,
      by simp [MultiTapeNTM.initCfg, Cfg.init]; omega,
      fun i => by
        rw [hget2 i]
        simp only [MultiTapeNTM.initCfg, Cfg.init, Fin.val_one']
        split_ifs with h1 h0
        · subst h1; simp
        · subst h0; rw [(hrel.hclean 0).1]; rfl
        · rw [(hrel.hclean i).1]; simp [h1],
      fun i j => by
        rw [hget2 j]; simp only [MultiTapeNTM.initCfg, Cfg.init]
        split_ifs <;> exact congrFun (hrel.hclean _).2.1 i,
      fun i j => by
        rw [hget2 j]; simp only [MultiTapeNTM.initCfg, Cfg.init]
        split_ifs <;> exact congrFun (hrel.hclean _).2.2.2.1 i,
      fun i j => by
        rw [hget2 j]; simp only [MultiTapeNTM.initCfg, Cfg.init]
        split_ifs with h1 h0
        · subst h1; rw [congrFun (hrel.hclean 1).2.2.1 i]; rfl
        · subst h0; simp
        · rw [congrFun (hrel.hclean j).2.2.1 i]
          have hne0 : (0 : ℤ) ≠ (j : ℤ) := by omega
          simp [hne0],
      fun i j => by
        rw [hget2 j]; simp only [MultiTapeNTM.initCfg, Cfg.init]
        have hne : (0 : ℤ) ≠ -(j : ℤ) - 1 := by omega
        split_ifs
        · rw [congrFun (hrel.hclean 1).2.2.2.2 i]; simp [hne]
        · rw [congrFun (hrel.hclean 0).2.2.2.2 i]; simp [hne]
        · rw [congrFun (hrel.hclean j).2.2.2.2 i]; simp [hne],
      fun i _ => by simp [MultiTapeNTM.initCfg, Cfg.init]; omega,
      fun i hi => by simp [MultiTapeNTM.initCfg, Cfg.init] at hi⟩
  refine ⟨c2, _, by omega, hsim, ((hret.trans h1').trans h2').trans h3⟩
private theorem simTapeRel_init_cast {inp₁ inp₂ : List Bool} (h : inp₁ = inp₂) {L : ℕ}
    {cells : List (SimCell k)} (hrel : SimTapeRel k inp₁ (tm.initCfg inp₁) L cells) :
    SimTapeRel k inp₂ (tm.initCfg inp₂) L cells := by
  subst h; exact hrel
private theorem phase1Rel_guessStep {bs inp : List Bool} {L : ℕ} {cells : List (SimCell k)}
    (hrel : Phase1Rel k bs inp L cells) (hhead : inp.length + 1 < cells.length) (b : Bool) :
    let cs := cells.set (inp.length + 1)
      { cells.getD (inp.length + 1) (blankSimCell k) with inpSym := some b, used := true }
    let cells' := if inp.length + 2 < cs.length then cs else cs ++ [blankSimCell k]
    Phase1Rel k bs (inp ++ [b]) (max L (inp.length + 2)) cells' ∧
      inp.length + 2 < cells'.length := by
  intro cs cells'
  have hlt' : inp.length + 2 < cells'.length := lt_length_leftCells hhead _ _
  have hget' : ∀ i, cells'.getD i (blankSimCell k) =
      if i = inp.length + 1 then
        { cells.getD i (blankSimCell k) with inpSym := some b, used := true }
      else cells.getD i (blankSimCell k) := by
    intro i; dsimp only [cells', cs]; rw [getD_leftCells]
    by_cases hi : i = inp.length + 1
    · rw [hi, getD_set_eq _ _ _ _ hhead]; simp only [↓reduceIte]
    · rw [getD_set_ne _ _ _ hi]; simp only [hi, ↓reduceIte]
  refine ⟨⟨by omega, ?_, by have hbl := hrel.hbs_le; omega, by simp,
    fun i => by rw [hget' i]; split_ifs <;> exact hrel.hsent i,
    fun i => by
      rw [hget' i]; split_ifs with h1
      · simp; omega
      · rw [hrel.hused i]
        have hil := hrel.hinp_le
        by_cases ha : i < L <;> by_cases hb : i < max L (inp.length + 2) <;>
          simp_all; omega,
    fun i hi => by rw [hget' i]; split_ifs <;> exact hrel.hlenIn i hi,
    fun i hi => by rw [hget' i]; split_ifs <;> exact hrel.hlenOut i hi,
    by
      have hne : (0 : ℕ) ≠ inp.length + 1 := by omega
      rw [hget' 0]; simp only [hne, ↓reduceIte]; exact hrel.hinp0,
    fun i hi => by
      rw [hget' (i + 1)]
      by_cases hi1 : i < inp.length
      · have hne : i + 1 ≠ inp.length + 1 := by omega
        simp only [hne, ↓reduceIte, List.getElem_append_left hi1]
        exact hrel.hinpIn i hi1
      · have heq : i = inp.length := by simp at hi; omega
        subst heq; simp,
    fun i hi => by
      simp only [List.length_append, List.length_singleton] at hi
      rw [hget' i]
      have hne : i ≠ inp.length + 1 := by omega
      simp only [hne, ↓reduceIte]
      exact hrel.hinpOut i (by omega),
    fun i => by rw [hget' i]; split_ifs <;> exact hrel.hclean i,
    fun i hi => by
      rw [hget' i]
      have hne : i ≠ inp.length + 1 := by omega
      simp only [hne, ↓reduceIte]
      exact hrel.hblank i (by omega)⟩, hlt'⟩
  · have hge : cells.length ≤ cells'.length := length_leftCells_ge cells (inp.length + 1)
      { cells.getD (inp.length + 1) (blankSimCell k) with inpSym := some b, used := true }
      (blankSimCell k)
    have hll := hrel.hL_le
    omega

/-- Forward Phase 2: from `.guess`, nondeterministically guess any `v : List Bool` and reach
`.simRead tm.q₀ .empty none (fun _ => none)` with `SimTapeRel (inp ++ v) (tm.initCfg _)`. -/
private theorem phase2_forward (u : List Bool) (v : List Bool) :
    ∀ {bs inp : List Bool} {L rawPos : ℕ} {cells : List (SimCell k)},
      Phase1Rel k bs inp L cells →
      1 ≤ inp.length →
      inp.length + 1 < cells.length →
      ∃ cells' L' s,
        L' ≤ L + v.length + 1 ∧
        s ≤ inp.length + 2 * v.length + 6 ∧
        SimTapeRel k (inp ++ v) (tm.initCfg (inp ++ v)) L' cells' ∧
        (multiSimH tm).ReachesIn u s
          ⟨some .guess, cells, inp.length + 1, rawPos⟩
          ⟨some (.simRead tm.q₀ .empty none (fun _ => none)), cells', 0, rawPos⟩ := by
  induction v with
  | nil =>
    intro bs inp L rawPos cells hrel hpos hhead
    have hstop : (multiSimH tm).Step u
        ⟨some .guess, cells, inp.length + 1, rawPos⟩
        ⟨some .guessRet, cells, inp.length, rawPos⟩ := by
      have hs := HalfTapeNTM.Step.mk (H := multiSimH tm) (u := u) (q := .guess)
        (cells := cells) (head := inp.length + 1) (rawPos := rawPos) hhead
        (act := .localAct (cells.getD (inp.length + 1) (blankSimCell k)) .right (some .guessRet))
        (by simp)
      have hset : cells.set (inp.length + 1)
          (cells.getD (inp.length + 1) (blankSimCell k)) = cells := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhead, Option.getD_some]
        exact List.set_getElem_self hhead
      simpa only [HalfAction.apply_localAct_right, hset, Nat.add_sub_cancel] using hs
    obtain ⟨c', s', hs', hsim, hd⟩ := detPath_guessFinish tm u hrel hpos hhead
    exact ⟨c', L, s' + 1, by omega, by omega,
      simTapeRel_init_cast tm (List.append_nil inp).symm hsim, .step hstop hd.toReachesIn⟩
  | cons b v ih =>
    intro bs inp L rawPos cells hrel hpos hhead
    let cs := cells.set (inp.length + 1)
      { cells.getD (inp.length + 1) (blankSimCell k) with inpSym := some b, used := true }
    let c1 := if inp.length + 2 < cs.length then cs else cs ++ [blankSimCell k]
    have hstep : (multiSimH tm).Step u
        ⟨some .guess, cells, inp.length + 1, rawPos⟩
        ⟨some .guess, c1, inp.length + 2, rawPos⟩ := by
      have hs := HalfTapeNTM.Step.mk (H := multiSimH tm) (u := u) (q := .guess)
        (cells := cells) (head := inp.length + 1) (rawPos := rawPos) hhead
        (act := .localAct { cells.getD (inp.length + 1) (blankSimCell k) with
          inpSym := some b, used := true } .left (some .guess))
        (by cases b <;> simp)
      simpa only [HalfAction.apply_localAct_left, c1, cs, multiSimH_blank] using hs
    obtain ⟨hrel1, hhead1⟩ := phase1Rel_guessStep hrel hhead b
    have hlen1 : (inp ++ [b]).length = inp.length + 1 := by simp
    have hhead1' : (inp ++ [b]).length + 1 < c1.length := by rw [hlen1]; exact hhead1
    obtain ⟨c', L', s', hL', hs', hsim, hR⟩ := ih hrel1 (by rw [hlen1]; omega) hhead1'
    have hR' : (multiSimH tm).ReachesIn u s' ⟨some .guess, c1, inp.length + 2, rawPos⟩
        ⟨some (.simRead tm.q₀ .empty none (fun _ => none)), c', 0, rawPos⟩ := by
      rwa [hlen1] at hR
    refine ⟨c', L', s' + 1, ?_, ?_,
      simTapeRel_init_cast tm (by simp [List.append_assoc]) hsim, .step hstep hR'⟩
    · have := hrel.hinp_le; simp only [List.length_cons]; omega
    · simp only [List.length_cons, hlen1] at hs' ⊢; omega

/-- Backward Phase 2: any halting run from `.guess` must guess some `v : List Bool` and reach
`.simRead tm.q₀ .empty none (fun _ => none)` with `SimTapeRel (inp ++ v) (tm.initCfg _)`. -/
private theorem phase2_backward (u : List Bool) :
    ∀ (s : ℕ) {bs inp : List Bool} {L rawPos : ℕ} {cells : List (SimCell k)}
      {c_end : HalfCfg (SimQ k State) (SimCell k)},
      Phase1Rel k bs inp L cells →
      1 ≤ inp.length →
      inp.length + 1 < cells.length →
      (multiSimH tm).ReachesIn u s ⟨some .guess, cells, inp.length + 1, rawPos⟩ c_end →
      c_end.state = none →
      ∃ v cells' L' s',
        SimTapeRel k (inp ++ v) (tm.initCfg (inp ++ v)) L' cells' ∧
        (multiSimH tm).ReachesIn u s'
          ⟨some (.simRead tm.q₀ .empty none (fun _ => none)), cells', 0, rawPos⟩ c_end := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro bs inp L rawPos cells c_end hrel hpos hhead hR hst
    cases hR with
    | zero => simp at hst
    | @step s' _ c_mid _ hstep hrest =>
      rw [HalfTapeNTM.step_iff hhead] at hstep
      obtain ⟨act, hmem, rfl⟩ := hstep
      simp only [multiSimH_tr, multiSimTr_guess, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · obtain ⟨hrel1, hhead1⟩ := phase1Rel_guessStep hrel hhead false
        have hlen1 : (inp ++ [false]).length = inp.length + 1 := by simp
        obtain ⟨v, c', L', s₂, hsim, hR2⟩ := ih s' (by omega) hrel1 (by rw [hlen1]; omega)
          (by simpa [hlen1] using hhead1)
          (by simpa [multiSimH_blank, hlen1] using hrest) hst
        exact ⟨false :: v, c', L', s₂,
          simTapeRel_init_cast tm (by simp [List.append_assoc]) hsim, hR2⟩
      · obtain ⟨hrel1, hhead1⟩ := phase1Rel_guessStep hrel hhead true
        have hlen1 : (inp ++ [true]).length = inp.length + 1 := by simp
        obtain ⟨v, c', L', s₂, hsim, hR2⟩ := ih s' (by omega) hrel1 (by rw [hlen1]; omega)
          (by simpa [hlen1] using hhead1)
          (by simpa [multiSimH_blank, hlen1] using hrest) hst
        exact ⟨true :: v, c', L', s₂,
          simTapeRel_init_cast tm (by simp [List.append_assoc]) hsim, hR2⟩
      · have hset : cells.set (inp.length + 1)
            (cells.getD (inp.length + 1) (blankSimCell k)) = cells := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhead, Option.getD_some]
          exact List.set_getElem_self hhead
        simp only [HalfAction.apply_localAct_right, multiSimH_blank, hset,
          Nat.add_sub_cancel] at hrest
        obtain ⟨c', sf, _, hsim, hdet⟩ := detPath_guessFinish tm u hrel hpos hhead
        obtain ⟨_, hrem⟩ := hdet.split_halting hrest hst
        exact ⟨[], c', L, s' - sf, simTapeRel_init_cast tm (List.append_nil inp).symm hsim, hrem⟩

/-! ## 6. Phase-3 Single-Step Simulation & Main Forward/Backward Theorems -/
private theorem simCell_inpSym_at {input : List Bool} {cfg : Cfg k Bool State input} {L : ℕ}
    {cells : List (SimCell k)} (hrel : SimTapeRel k input cfg L cells) :
    (cells.getD cfg.inputPos.val (blankSimCell k)).inpSym = cfg.inputSymbol := by
  unfold Cfg.inputSymbol
  split_ifs with h1 h2
  · have h0 : cfg.inputPos.val = 0 := congrArg Fin.val h1
    rw [h0, hrel.hinp0]
  · rw [h2, hrel.hinpOut (input.length + 1) (by omega)]
  · have hpos : 0 < cfg.inputPos.val := Nat.pos_of_ne_zero (fun hz => h1 (Fin.ext hz))
    have hlt : cfg.inputPos.val - 1 < input.length := by
      have hlt2 := cfg.inputPos.isLt; omega
    have h := hrel.hinpIn (cfg.inputPos.val - 1) hlt
    simpa [Nat.sub_add_cancel hpos] using h
private theorem detPath_simRead (u : List Bool) {input : List Bool} {cfg : Cfg k Bool State input}
    {L rawPos : ℕ} {cells : List (SimCell k)} (hrel : SimTapeRel k input cfg L cells)
    (q : State) (out : OutReg) :
    let act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    ∃ cells', L < cells'.length ∧
      (∀ i, cells'.getD i (blankSimCell k) = cells.getD i (blankSimCell k)) ∧
      HalfDetPath (multiSimH tm) u (L + 1)
        ⟨some (.simRead q out none (fun _ => none)), cells, 0, rawPos⟩
        ⟨some (.simApplyRight q cfg.inputSymbol cfg.workTapeSymbols (out.update act.output)
          false (fun _ => false) (fun _ => false)), cells', L - 1, rawPos⟩ := by
  intro act
  -- Walk from `0` to `L`, accumulating `inpS` and `workS`
  have hwalk : ∀ m ≤ L, ∃ cm,
      m < cm.length ∧ cells.length ≤ cm.length ∧
      (∀ i, cm.getD i (blankSimCell k) = cells.getD i (blankSimCell k)) ∧
      HalfDetPath (multiSimH tm) u m
        ⟨some (.simRead q out none (fun _ => none)), cells, 0, rawPos⟩
        ⟨some (.simRead q out
          (if cfg.inputPos.val < m then cfg.inputSymbol else none)
          (fun i =>
            if (0 ≤ cfg.workTapePos i ∧ (cfg.workTapePos i).toNat < m) ∨
               (cfg.workTapePos i < 0 ∧ (-cfg.workTapePos i - 1).toNat < m)
            then cfg.workTapeSymbols i else none)),
          cm, m, rawPos⟩ := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨cells, by have h1 := hrel.hL_ge; have h2 := hrel.hL_le; omega, le_rfl,
        fun _ => rfl, by simpa using HalfDetPath.zero _⟩
    | succ m ih =>
      obtain ⟨cm, hmlt, hge, hget, hpath⟩ := ih (by omega)
      have husedm : (cm.getD m (blankSimCell k)).used = true := by
        rw [hget, hrel.hused m]; simp; omega
      have h1 := HalfDetPath.single (H := multiSimH tm) (u := u)
        (q := .simRead q out
          (if cfg.inputPos.val < m then cfg.inputSymbol else none)
          (fun i =>
            if (0 ≤ cfg.workTapePos i ∧ (cfg.workTapePos i).toNat < m) ∨
               (cfg.workTapePos i < 0 ∧ (-cfg.workTapePos i - 1).toNat < m)
            then cfg.workTapeSymbols i else none))
        (cells := cm) (head := m) (rawPos := rawPos) hmlt
        (by rw [multiSimH_tr, multiSimH_blank, multiSimTr_simRead, husedm]; rfl)
      have hset : cm.set m (cm.getD m (blankSimCell k)) = cm := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmlt, Option.getD_some]
        exact List.set_getElem_self hmlt
      let cm' := if m + 1 < cm.length then cm else cm ++ [blankSimCell k]
      have hinp_eq :
          (if (cm.getD m (blankSimCell k)).inpHead = true then
              (cm.getD m (blankSimCell k)).inpSym
            else if cfg.inputPos.val < m then cfg.inputSymbol else none) =
          (if cfg.inputPos.val < m + 1 then cfg.inputSymbol else none) := by
        rw [hget, hrel.hinpHead m]
        by_cases heq : m = cfg.inputPos.val
        · rw [heq]; simp only [decide_true, Nat.lt_add_one, ↓reduceIte]
          exact simCell_inpSym_at hrel
        · have hlt : (cfg.inputPos.val < m + 1) ↔ (cfg.inputPos.val < m) := by omega
          simp only [decide_eq_false heq, Bool.false_eq_true, ↓reduceIte, hlt]
      have hwork_eq :
          (fun i =>
            if (cm.getD m (blankSimCell k)).workPosHead i = true then
              (cm.getD m (blankSimCell k)).workPos i
            else if (cm.getD m (blankSimCell k)).workNegHead i = true then
              (cm.getD m (blankSimCell k)).workNeg i
            else
              if (0 ≤ cfg.workTapePos i ∧ (cfg.workTapePos i).toNat < m) ∨
                 (cfg.workTapePos i < 0 ∧ (-cfg.workTapePos i - 1).toNat < m)
              then cfg.workTapeSymbols i else none) =
          (fun i =>
            if (0 ≤ cfg.workTapePos i ∧ (cfg.workTapePos i).toNat < m + 1) ∨
               (cfg.workTapePos i < 0 ∧ (-cfg.workTapePos i - 1).toNat < m + 1)
            then cfg.workTapeSymbols i else none) := by
        funext i
        rw [hget, hrel.hwPosHead i m, hrel.hwNegHead i m, hrel.hwPos i m, hrel.hwNeg i m]
        by_cases hp : cfg.workTapePos i = (m : ℤ)
        · have hcond : (0 ≤ cfg.workTapePos i ∧ (cfg.workTapePos i).toNat < m + 1) ∨
              (cfg.workTapePos i < 0 ∧ (-cfg.workTapePos i - 1).toNat < m + 1) :=
            Or.inl ⟨by omega, by omega⟩
          simp only [hcond, ↓reduceIte]
          simp only [Cfg.workTapeSymbols, hp, decide_true, ↓reduceIte]
        · by_cases hn : cfg.workTapePos i = -(m : ℤ) - 1
          · have hcond : (0 ≤ cfg.workTapePos i ∧ (cfg.workTapePos i).toNat < m + 1) ∨
                (cfg.workTapePos i < 0 ∧ (-cfg.workTapePos i - 1).toNat < m + 1) :=
              Or.inr ⟨by omega, by omega⟩
            have hne : -(m : ℤ) - 1 ≠ (m : ℤ) := by omega
            simp only [hcond, ↓reduceIte]
            simp only [Cfg.workTapeSymbols, hn, decide_eq_false hne, decide_true,
              Bool.false_eq_true, ↓reduceIte]
          · have hiff :
                ((0 ≤ cfg.workTapePos i ∧ (cfg.workTapePos i).toNat < m + 1) ∨
                  (cfg.workTapePos i < 0 ∧ (-cfg.workTapePos i - 1).toNat < m + 1)) ↔
                ((0 ≤ cfg.workTapePos i ∧ (cfg.workTapePos i).toNat < m) ∨
                  (cfg.workTapePos i < 0 ∧ (-cfg.workTapePos i - 1).toNat < m)) := by omega
            simp only [decide_eq_false hp, decide_eq_false hn, Bool.false_eq_true, ↓reduceIte, hiff]
      have h1' : HalfDetPath (multiSimH tm) u 1
          ⟨some (.simRead q out
            (if cfg.inputPos.val < m then cfg.inputSymbol else none)
            (fun i =>
              if (0 ≤ cfg.workTapePos i ∧ (cfg.workTapePos i).toNat < m) ∨
                 (cfg.workTapePos i < 0 ∧ (-cfg.workTapePos i - 1).toNat < m)
              then cfg.workTapeSymbols i else none)), cm, m, rawPos⟩
          ⟨some (.simRead q out
            (if cfg.inputPos.val < m + 1 then cfg.inputSymbol else none)
            (fun i =>
              if (0 ≤ cfg.workTapePos i ∧ (cfg.workTapePos i).toNat < m + 1) ∨
                 (cfg.workTapePos i < 0 ∧ (-cfg.workTapePos i - 1).toNat < m + 1)
              then cfg.workTapeSymbols i else none)), cm', m + 1, rawPos⟩ := by
        simpa only [HalfAction.apply_localAct_left, hset, hinp_eq, hwork_eq, cm',
          multiSimH_blank] using h1
      refine ⟨cm', by dsimp only [cm']; split_ifs with h <;> [exact h; (simp; omega)],
        le_trans hge (by dsimp only [cm']; split_ifs <;> simp),
        fun i => by
          dsimp only [cm']
          split_ifs
          · exact hget i
          · rw [getD_append_self, hget i],
        hpath.trans h1'⟩
  obtain ⟨cL, hLlt, _, hgetL, hwalkL⟩ := hwalk L le_rfl
  have hinpL : (if cfg.inputPos.val < L then cfg.inputSymbol else none) = cfg.inputSymbol := by
    simp [hrel.hinpPos]
  have hworkL : (fun i =>
      if (0 ≤ cfg.workTapePos i ∧ (cfg.workTapePos i).toNat < L) ∨
         (cfg.workTapePos i < 0 ∧ (-cfg.workTapePos i - 1).toNat < L)
      then cfg.workTapeSymbols i else none) = cfg.workTapeSymbols := by
    funext i
    by_cases h0 : 0 ≤ cfg.workTapePos i
    · have hc : (0 ≤ cfg.workTapePos i ∧ (cfg.workTapePos i).toNat < L) ∨
          (cfg.workTapePos i < 0 ∧ (-cfg.workTapePos i - 1).toNat < L) :=
        Or.inl ⟨h0, hrel.hwPosBd i h0⟩
      simp only [hc, ↓reduceIte]
    · have hlt : cfg.workTapePos i < 0 := by omega
      have hc : (0 ≤ cfg.workTapePos i ∧ (cfg.workTapePos i).toNat < L) ∨
          (cfg.workTapePos i < 0 ∧ (-cfg.workTapePos i - 1).toNat < L) :=
        Or.inr ⟨hlt, hrel.hwNegBd i hlt⟩
      simp only [hc, ↓reduceIte]
  rw [hinpL, hworkL] at hwalkL
  have hnotused : (cL.getD L (blankSimCell k)).used = false := by
    rw [hgetL, hrel.hused L]; simp
  have hdone := HalfDetPath.single (H := multiSimH tm) (u := u)
    (q := .simRead q out cfg.inputSymbol cfg.workTapeSymbols)
    (cells := cL) (head := L) (rawPos := rawPos) hLlt
    (by rw [multiSimH_tr, multiSimH_blank, multiSimTr_simRead, hnotused]; rfl)
  have hsetL : cL.set L (cL.getD L (blankSimCell k)) = cL := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLlt, Option.getD_some]
    exact List.set_getElem_self hLlt
  simp only [HalfAction.apply_localAct_right, hsetL] at hdone
  exact ⟨cL, hLlt, hgetL, hwalkL.trans hdone⟩

/-- Pure intermediate cell state after Sweep 2a (`simApplyRight`) and before Sweep 2b
(`simApplyLeft`). -/
private def midInpPos {input : List Bool} {cfg : Cfg k Bool State input}
    (act : Action k Bool State) : ℕ :=
  if act.inputTape = .neg then cfg.inputPos.val - 1 else cfg.inputPos.val

private def midWorkPos {input : List Bool} {cfg : Cfg k Bool State input}
    (act : Action k Bool State) (i : Fin k) : Option ℤ :=
  if (act.workTapes i).2 = .neg ∧ cfg.workTapePos i = 0 then none
  else if (act.workTapes i).2 = .pos ∧ cfg.workTapePos i = -1 then none
  else if (act.workTapes i).2 = .neg ∧ 0 < cfg.workTapePos i then some (cfg.workTapePos i - 1)
  else if (act.workTapes i).2 = .pos ∧ cfg.workTapePos i < -1 then some (cfg.workTapePos i + 1)
  else some (cfg.workTapePos i)
private theorem detPath_simApplyRight (u : List Bool) {input : List Bool}
    {cfg : Cfg k Bool State input} {L rawPos : ℕ} {cells : List (SimCell k)}
    (hrel : SimTapeRel k input cfg L cells) (hLlt : L < cells.length)
    (q : State) (out : OutReg) :
    let act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    ∃ cells', cells'.length = cells.length ∧
      (∀ i, cells'.getD i (blankSimCell k) =
        if i < L then
          { cells.getD i (blankSimCell k) with
            inpHead := decide (i = midInpPos (cfg := cfg) act)
            workPos := fun t => (act.apply cfg).workTapes t (i : ℤ)
            workPosHead := fun t => decide (midWorkPos (cfg := cfg) act t = some (i : ℤ))
            workNeg := fun t => (act.apply cfg).workTapes t (-(i : ℤ) - 1)
            workNegHead := fun t => decide (midWorkPos (cfg := cfg) act t = some (-(i : ℤ) - 1)) }
        else blankSimCell k) ∧
      HalfDetPath (multiSimH tm) u L
        ⟨some (.simApplyRight q cfg.inputSymbol cfg.workTapeSymbols out
          false (fun _ => false) (fun _ => false)), cells, L - 1, rawPos⟩
        ⟨some (.simApplyLeft q cfg.inputSymbol cfg.workTapeSymbols out false
          (fun t => decide (cfg.workTapePos t = -1 ∧ (act.workTapes t).2 = .pos))
          (fun t => decide (cfg.workTapePos t = 0 ∧ (act.workTapes t).2 = .neg))),
          cells', 0, rawPos⟩ := by
  intro act
  have hwalk : ∀ m < L, ∀ cm, cm.length = cells.length →
      (∀ i ≤ m, cm.getD i (blankSimCell k) = cells.getD i (blankSimCell k)) →
      (∀ i, m < i → i < L → cm.getD i (blankSimCell k) =
        { cells.getD i (blankSimCell k) with
          inpHead := decide (i = midInpPos (cfg := cfg) act)
          workPos := fun t => (act.apply cfg).workTapes t (i : ℤ)
          workPosHead := fun t => decide (midWorkPos (cfg := cfg) act t = some (i : ℤ))
          workNeg := fun t => (act.apply cfg).workTapes t (-(i : ℤ) - 1)
          workNegHead := fun t => decide (midWorkPos (cfg := cfg) act t = some (-(i : ℤ) - 1)) }) →
      (∀ i, L ≤ i → cm.getD i (blankSimCell k) = blankSimCell k) →
      ∃ cfin, cfin.length = cells.length ∧
        (∀ i, cfin.getD i (blankSimCell k) =
          if i < L then
            { cells.getD i (blankSimCell k) with
              inpHead := decide (i = midInpPos (cfg := cfg) act)
              workPos := fun t => (act.apply cfg).workTapes t (i : ℤ)
              workPosHead := fun t => decide (midWorkPos (cfg := cfg) act t = some (i : ℤ))
              workNeg := fun t => (act.apply cfg).workTapes t (-(i : ℤ) - 1)
              workNegHead := fun t =>
                decide (midWorkPos (cfg := cfg) act t = some (-(i : ℤ) - 1)) }
          else blankSimCell k) ∧
        HalfDetPath (multiSimH tm) u (m + 1)
          ⟨some (.simApplyRight q cfg.inputSymbol cfg.workTapeSymbols out
            (decide (cfg.inputPos.val = m + 1 ∧ act.inputTape = .neg))
            (fun t => decide (cfg.workTapePos t = ((m + 1 : ℕ) : ℤ) ∧ (act.workTapes t).2 = .neg))
            (fun t => decide (cfg.workTapePos t = -((m + 1 : ℕ) : ℤ) - 1 ∧
              (act.workTapes t).2 = .pos))),
            cm, m, rawPos⟩
          ⟨some (.simApplyLeft q cfg.inputSymbol cfg.workTapeSymbols out false
            (fun t => decide (cfg.workTapePos t = -1 ∧ (act.workTapes t).2 = .pos))
            (fun t => decide (cfg.workTapePos t = 0 ∧ (act.workTapes t).2 = .neg))),
            cfin, 0, rawPos⟩ := by
    intro m
    induction m with
    | zero =>
      intro h0L cm hlen hle hgt hbl
      have h0len : 0 < cm.length := by omega
      have hc0 : cm.getD 0 (blankSimCell k) = cells.getD 0 (blankSimCell k) := hle 0 le_rfl
      have hsent0 : (cm.getD 0 (blankSimCell k)).sentinel = true := by
        rw [hc0, hrel.hsent 0]; rfl
      have h1 := HalfDetPath.single (H := multiSimH tm) (u := u)
        (q := .simApplyRight q cfg.inputSymbol cfg.workTapeSymbols out
          (decide (cfg.inputPos.val = 1 ∧ act.inputTape = .neg))
          (fun t => decide (cfg.workTapePos t = (1 : ℤ) ∧ (act.workTapes t).2 = .neg))
          (fun t => decide (cfg.workTapePos t = -(1 : ℤ) - 1 ∧ (act.workTapes t).2 = .pos)))
        (cells := cm) (head := 0) (rawPos := rawPos) h0len
        (by rw [multiSimH_tr, multiSimH_blank, multiSimTr_simApplyRight, hsent0]; rfl)
      let res := applyRightCell act (cm.getD 0 (blankSimCell k))
        (decide (cfg.inputPos.val = 1 ∧ act.inputTape = .neg))
        (fun t => decide (cfg.workTapePos t = (1 : ℤ) ∧ (act.workTapes t).2 = .neg))
        (fun t => decide (cfg.workTapePos t = -(1 : ℤ) - 1 ∧ (act.workTapes t).2 = .pos))
      have hres1 : res.1 =
          { cells.getD 0 (blankSimCell k) with
            inpHead := decide (0 = midInpPos (cfg := cfg) act)
            workPos := fun t => (act.apply cfg).workTapes t (0 : ℤ)
            workPosHead := fun t => decide (midWorkPos (cfg := cfg) act t = some (0 : ℤ))
            workNeg := fun t => (act.apply cfg).workTapes t (-(0 : ℤ) - 1)
            workNegHead := fun t =>
              decide (midWorkPos (cfg := cfg) act t = some (-(0 : ℤ) - 1)) } := by
        clear h1; simp only [res, applyRightCell_val]; rw [hc0]; congr 1
        · rw [hrel.hinpHead 0, hrel.hsent 0]
          simp only [midInpPos, decide_true, Bool.or_true, Bool.and_true]
          obtain ⟨d, hd⟩ : ∃ d, act.inputTape = d := ⟨_, rfl⟩
          simp only [hd]; cases d <;> (apply Bool.eq_iff_iff.mpr; simp); omega
        · funext t
          rw [hrel.hwPosHead t 0, hrel.hwPos t 0]; simp only [Action.apply, Nat.cast_zero]
          obtain ⟨w, hw⟩ : ∃ w, (act.workTapes t).1 = w := ⟨_, rfl⟩
          simp only [hw]; cases w with
          | none => simp
          | some sym =>
            by_cases h0 : cfg.workTapePos t = 0
            · simp [h0, Function.update]
            · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte,
                Function.update_of_ne (Ne.symm h0)]
        · funext t
          rw [hrel.hwPosHead t 0]; simp only [midWorkPos]
          obtain ⟨d, hd⟩ : ∃ d, (act.workTapes t).2 = d := ⟨_, rfl⟩
          simp only [hd]
          cases d <;> (
            apply Bool.eq_iff_iff.mpr
            simp only [reduceCtorEq, false_and, true_and, ↓reduceIte]
            (try split_ifs) <;> simp <;> omega)
        · funext t
          rw [hrel.hwNegHead t 0, hrel.hwNeg t 0]
          simp only [Action.apply, Nat.cast_zero, neg_zero, zero_sub]
          obtain ⟨w, hw⟩ : ∃ w, (act.workTapes t).1 = w := ⟨_, rfl⟩
          simp only [hw]; cases w with
          | none => simp
          | some sym =>
            by_cases hm1 : cfg.workTapePos t = -1
            · simp [hm1, Function.update]
            · simp only [decide_eq_false hm1, Bool.false_eq_true, ↓reduceIte,
                Function.update_of_ne (Ne.symm hm1)]
        · funext t
          rw [hrel.hwNegHead t 0]; simp only [midWorkPos]
          obtain ⟨d, hd⟩ : ∃ d, (act.workTapes t).2 = d := ⟨_, rfl⟩
          simp only [hd]
          cases d <;> (
            apply Bool.eq_iff_iff.mpr
            simp only [reduceCtorEq, false_and, true_and, ↓reduceIte]
            (try split_ifs) <;> simp <;> omega)
      have hres3 : res.2.2.1 =
          fun t => decide (cfg.workTapePos t = -1 ∧ (act.workTapes t).2 = .pos) := by
        funext t; simp only [res, applyRightCell_val]
        rw [hc0, hrel.hwNegHead t 0, hrel.hsent 0]; simp
      have hres4 : res.2.2.2 =
          fun t => decide (cfg.workTapePos t = 0 ∧ (act.workTapes t).2 = .neg) := by
        funext t; simp only [res, applyRightCell_val]
        rw [hc0, hrel.hwPosHead t 0, hrel.hsent 0]; simp
      let cfin := cm.set 0 res.1
      refine ⟨cfin, by simp [cfin, hlen], fun i => ?_, ?_⟩
      · by_cases hi0 : i = 0
        · rw [hi0, getD_set_eq _ _ _ _ h0len, hres1]; simp only [h0L, ↓reduceIte, Nat.cast_zero]
        · rw [getD_set_ne _ _ _ hi0]
          by_cases hiL : i < L
          · simp only [hiL, ↓reduceIte]; exact hgt i (by omega) hiL
          · simp only [hiL, ↓reduceIte]; exact hbl i (by omega)
      · have h1' : HalfDetPath (multiSimH tm) u 1
            ⟨some (.simApplyRight q cfg.inputSymbol cfg.workTapeSymbols out
              (decide (cfg.inputPos.val = 1 ∧ act.inputTape = .neg))
              (fun t => decide (cfg.workTapePos t = (1 : ℤ) ∧ (act.workTapes t).2 = .neg))
              (fun t => decide (cfg.workTapePos t = -(1 : ℤ) - 1 ∧ (act.workTapes t).2 = .pos))),
              cm, 0, rawPos⟩
            ⟨some (.simApplyLeft q cfg.inputSymbol cfg.workTapeSymbols out false
              (fun t => decide (cfg.workTapePos t = -1 ∧ (act.workTapes t).2 = .pos))
              (fun t => decide (cfg.workTapePos t = 0 ∧ (act.workTapes t).2 = .neg))),
              cfin, 0, rawPos⟩ := by
          simpa only [HalfAction.apply_localAct_stay, cfin, res, hres3, hres4, act] using h1
        simpa only [Nat.zero_add, Nat.cast_one] using h1'
    | succ m ih =>
      intro hmL cm hlen hle hgt hbl
      have hmlen : m + 1 < cm.length := by omega
      have hcm : cm.getD (m + 1) (blankSimCell k) = cells.getD (m + 1) (blankSimCell k) :=
        hle (m + 1) le_rfl
      have hsentm : (cm.getD (m + 1) (blankSimCell k)).sentinel = false := by
        rw [hcm, hrel.hsent (m + 1)]; rfl
      have h1 := HalfDetPath.single (H := multiSimH tm) (u := u)
        (q := .simApplyRight q cfg.inputSymbol cfg.workTapeSymbols out
          (decide (cfg.inputPos.val = m + 2 ∧ act.inputTape = .neg))
          (fun t => decide (cfg.workTapePos t = ((m + 2 : ℕ) : ℤ) ∧ (act.workTapes t).2 = .neg))
          (fun t => decide (cfg.workTapePos t = -((m + 2 : ℕ) : ℤ) - 1 ∧
            (act.workTapes t).2 = .pos)))
        (cells := cm) (head := m + 1) (rawPos := rawPos) hmlen
        (by rw [multiSimH_tr, multiSimH_blank, multiSimTr_simApplyRight, hsentm]; rfl)
      let res := applyRightCell act (cm.getD (m + 1) (blankSimCell k))
        (decide (cfg.inputPos.val = m + 2 ∧ act.inputTape = .neg))
        (fun t => decide (cfg.workTapePos t = ((m + 2 : ℕ) : ℤ) ∧ (act.workTapes t).2 = .neg))
        (fun t => decide (cfg.workTapePos t = -((m + 2 : ℕ) : ℤ) - 1 ∧ (act.workTapes t).2 = .pos))
      have hres1 : res.1 =
          { cells.getD (m + 1) (blankSimCell k) with
            inpHead := decide (m + 1 = midInpPos (cfg := cfg) act)
            workPos := fun t => (act.apply cfg).workTapes t ((m + 1 : ℕ) : ℤ)
            workPosHead := fun t =>
              decide (midWorkPos (cfg := cfg) act t = some ((m + 1 : ℕ) : ℤ))
            workNeg := fun t => (act.apply cfg).workTapes t (-((m + 1 : ℕ) : ℤ) - 1)
            workNegHead := fun t =>
              decide (midWorkPos (cfg := cfg) act t = some (-((m + 1 : ℕ) : ℤ) - 1)) } := by
        clear h1
        simp only [res, applyRightCell_val]; rw [hcm]; congr 1
        · rw [hrel.hinpHead (m + 1), hrel.hsent (m + 1)]
          simp only [midInpPos, show decide (m + 1 = 0) = false from rfl, Bool.or_false]
          obtain ⟨d, hd⟩ : ∃ d, act.inputTape = d := ⟨_, rfl⟩
          simp only [hd]; cases d <;> (apply Bool.eq_iff_iff.mpr; simp); omega
        · funext t
          rw [hrel.hwPosHead t (m + 1), hrel.hwPos t (m + 1)]; simp only [Action.apply]
          obtain ⟨w, hw⟩ : ∃ w, (act.workTapes t).1 = w := ⟨_, rfl⟩
          simp only [hw]; cases w with
          | none => simp
          | some sym =>
            by_cases heq : cfg.workTapePos t = ((m + 1 : ℕ) : ℤ)
            · simp [heq, Function.update]
            · simp only [decide_eq_false heq, Bool.false_eq_true, ↓reduceIte,
                Function.update_of_ne (Ne.symm heq)]
        · funext t
          rw [hrel.hwPosHead t (m + 1)]; simp only [midWorkPos]
          obtain ⟨d, hd⟩ : ∃ d, (act.workTapes t).2 = d := ⟨_, rfl⟩
          simp only [hd]
          cases d <;> (
            apply Bool.eq_iff_iff.mpr
            simp only [reduceCtorEq, false_and, true_and, ↓reduceIte]
            (try split_ifs) <;> simp <;> omega)
        · funext t
          rw [hrel.hwNegHead t (m + 1), hrel.hwNeg t (m + 1)]; simp only [Action.apply]
          obtain ⟨w, hw⟩ : ∃ w, (act.workTapes t).1 = w := ⟨_, rfl⟩
          simp only [hw]; cases w with
          | none => simp
          | some sym =>
            by_cases heq : cfg.workTapePos t = -((m + 1 : ℕ) : ℤ) - 1
            · simp [heq, Function.update]
            · simp only [decide_eq_false heq, Bool.false_eq_true, ↓reduceIte,
                Function.update_of_ne (Ne.symm heq)]
        · funext t
          rw [hrel.hwNegHead t (m + 1)]; simp only [midWorkPos]
          obtain ⟨d, hd⟩ : ∃ d, (act.workTapes t).2 = d := ⟨_, rfl⟩
          simp only [hd]
          cases d <;> (
            apply Bool.eq_iff_iff.mpr
            simp only [reduceCtorEq, false_and, true_and, ↓reduceIte]
            (try split_ifs) <;> simp <;> omega)
      have hres2 : res.2.1 = decide (cfg.inputPos.val = m + 1 ∧ act.inputTape = .neg) := by
        simp only [res, applyRightCell_val]
        rw [hcm, hrel.hinpHead (m + 1), hrel.hsent (m + 1)]; simp [eq_comm]
      have hres3 : res.2.2.1 =
          fun t => decide (cfg.workTapePos t = ((m + 1 : ℕ) : ℤ) ∧ (act.workTapes t).2 = .neg) := by
        funext t; simp only [res, applyRightCell_val]
        rw [hcm, hrel.hwPosHead t (m + 1), hrel.hsent (m + 1)]; simp
      have hres4 : res.2.2.2 =
          fun t => decide (cfg.workTapePos t = -((m + 1 : ℕ) : ℤ) - 1 ∧
            (act.workTapes t).2 = .pos) := by
        funext t; simp only [res, applyRightCell_val]
        rw [hcm, hrel.hwNegHead t (m + 1), hrel.hsent (m + 1)]; simp
      let cm' := cm.set (m + 1) res.1
      have h1' : HalfDetPath (multiSimH tm) u 1
          ⟨some (.simApplyRight q cfg.inputSymbol cfg.workTapeSymbols out
            (decide (cfg.inputPos.val = m + 2 ∧ act.inputTape = .neg))
            (fun t => decide (cfg.workTapePos t = ((m + 2 : ℕ) : ℤ) ∧ (act.workTapes t).2 = .neg))
            (fun t => decide (cfg.workTapePos t = -((m + 2 : ℕ) : ℤ) - 1 ∧
              (act.workTapes t).2 = .pos))), cm, m + 1, rawPos⟩
          ⟨some (.simApplyRight q cfg.inputSymbol cfg.workTapeSymbols out
            (decide (cfg.inputPos.val = m + 1 ∧ act.inputTape = .neg))
            (fun t => decide (cfg.workTapePos t = ((m + 1 : ℕ) : ℤ) ∧ (act.workTapes t).2 = .neg))
            (fun t => decide (cfg.workTapePos t = -((m + 1 : ℕ) : ℤ) - 1 ∧
              (act.workTapes t).2 = .pos))), cm', m, rawPos⟩ := by
        simpa only [HalfAction.apply_localAct_right, Nat.add_sub_cancel, cm', res,
          hres2, hres3, hres4, act] using h1
      obtain ⟨cfin, hfinlen, hfinget, hrest⟩ := ih (by omega) cm' (by simp [cm', hlen])
        (fun i hi => by rw [getD_set_ne _ _ _ (by omega)]; exact hle i (by omega))
        (fun i hi1 hi2 => by
          by_cases heq : i = m + 1
          · rw [heq, getD_set_eq _ _ _ _ hmlen, hres1]
          · rw [getD_set_ne _ _ _ heq]; exact hgt i (by omega) hi2)
        (fun i hi => by rw [getD_set_ne _ _ _ (by omega)]; exact hbl i hi)
      refine ⟨cfin, hfinlen, hfinget, ?_⟩
      have hp := h1'.trans hrest
      have hstep_eq : 1 + (m + 1) = m + 1 + 1 := by omega
      rwa [hstep_eq] at hp
  have hLpos : 0 < L := by have := hrel.hL_ge; omega
  have h0inp : decide (cfg.inputPos.val = L - 1 + 1 ∧ act.inputTape = .neg) = false := by
    have := hrel.hinpPos; simp; omega
  have h0pos : (fun t => decide (cfg.workTapePos t = ((L - 1 + 1 : ℕ) : ℤ) ∧
      (act.workTapes t).2 = .neg)) = fun _ => false := by
    funext t; simp only [decide_eq_false_iff_not, not_and]
    intro heq; have := hrel.hwPosBd t (by omega); omega
  have h0neg : (fun t => decide (cfg.workTapePos t = -((L - 1 + 1 : ℕ) : ℤ) - 1 ∧
      (act.workTapes t).2 = .pos)) = fun _ => false := by
    funext t; simp only [decide_eq_false_iff_not, not_and]
    intro heq; have := hrel.hwNegBd t (by omega); omega
  obtain ⟨cfin, hfinlen, hfinget, hpath⟩ :=
    hwalk (L - 1) (by omega) cells rfl (fun _ _ => rfl) (fun _ h1 h2 => by omega) hrel.hblank
  rw [h0inp, h0pos, h0neg, Nat.sub_add_cancel hLpos] at hpath
  exact ⟨cfin, hfinlen, hfinget, hpath⟩
private theorem detPath_simApplyLeft (u : List Bool) {input : List Bool}
    {cfg : Cfg k Bool State input} {L rawPos : ℕ} {cells cellsR : List (SimCell k)}
    (hrel : SimTapeRel k input cfg L cells) (hRlen : cellsR.length = cells.length)
    (hLlt : L < cells.length) (q : State) (out : OutReg)
    (hRget : ∀ i, cellsR.getD i (blankSimCell k) =
      if i < L then
        { cells.getD i (blankSimCell k) with
          inpHead := decide (i = midInpPos (cfg := cfg)
            (tm.tr q cfg.inputSymbol cfg.workTapeSymbols))
          workPos := fun t =>
            ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg).workTapes t (i : ℤ)
          workPosHead := fun t => decide (midWorkPos (cfg := cfg)
            (tm.tr q cfg.inputSymbol cfg.workTapeSymbols) t = some (i : ℤ))
          workNeg := fun t =>
            ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg).workTapes t (-(i : ℤ) - 1)
          workNegHead := fun t => decide (midWorkPos (cfg := cfg)
            (tm.tr q cfg.inputSymbol cfg.workTapeSymbols) t = some (-(i : ℤ) - 1)) }
      else blankSimCell k) :
    let act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    ∃ cells' L', L ≤ L' ∧ L' ≤ L + 1 ∧
      SimTapeRel k input (act.apply cfg) L' cells' ∧
      HalfDetPath (multiSimH tm) u (L + 1)
        ⟨some (.simApplyLeft q cfg.inputSymbol cfg.workTapeSymbols out false
          (fun t => decide (cfg.workTapePos t = -1 ∧ (act.workTapes t).2 = .pos))
          (fun t => decide (cfg.workTapePos t = 0 ∧ (act.workTapes t).2 = .neg))),
          cellsR, 0, rawPos⟩
        ⟨some (.simReturn act.state out), cells', L - 1, rawPos⟩ := by
  intro act
  have hinp_move : ∀ j : ℕ,
      (j = (act.apply cfg).inputPos.val) ↔
        ((j > 0 ∧ midInpPos (cfg := cfg) act = j - 1 ∧ act.inputTape = .pos ∧
          j - 1 < input.length + 1) ∨
         (midInpPos (cfg := cfg) act = j ∧ ¬ (act.inputTape = .pos ∧ j < input.length + 1))) := by
    intro j
    have hval := val_moveInputPos_eq cfg.inputPos act.inputTape
    simp only [Action.apply, midInpPos]
    have hlt := cfg.inputPos.isLt
    cases ha : act.inputTape <;> simp [ha, SignType.cast] at hval ⊢ <;> omega
  have hwPos_move : ∀ (t : Fin k) (j : ℕ),
      ((act.apply cfg).workTapePos t = (j : ℤ)) ↔
        (((j = 0 ∧ cfg.workTapePos t = -1 ∧ (act.workTapes t).2 = .pos) ∨
          (j > 0 ∧ midWorkPos (cfg := cfg) act t = some ((j - 1 : ℕ) : ℤ) ∧
            (act.workTapes t).2 = .pos)) ∨
         (midWorkPos (cfg := cfg) act t = some (j : ℤ) ∧ (act.workTapes t).2 ≠ .pos)) := by
    intro t j
    simp only [Action.apply, midWorkPos]
    cases j <;> cases (act.workTapes t).2 <;>
      (simp only [SignType.cast, reduceCtorEq, false_and, true_and, ↓reduceIte];
        (try split_ifs) <;> simp <;> omega)
  have hwNeg_move : ∀ (t : Fin k) (j : ℕ),
      ((act.apply cfg).workTapePos t = -(j : ℤ) - 1) ↔
        (((j = 0 ∧ cfg.workTapePos t = 0 ∧ (act.workTapes t).2 = .neg) ∨
          (j > 0 ∧ midWorkPos (cfg := cfg) act t = some (-((j - 1 : ℕ) : ℤ) - 1) ∧
            (act.workTapes t).2 = .neg)) ∨
         (midWorkPos (cfg := cfg) act t = some (-(j : ℤ) - 1) ∧ (act.workTapes t).2 ≠ .neg)) := by
    intro t j
    simp only [Action.apply, midWorkPos]
    cases j <;> cases (act.workTapes t).2 <;>
      (simp only [SignType.cast, reduceCtorEq, false_and, true_and, ↓reduceIte];
        (try split_ifs) <;> simp <;> omega)
  have hact : tm.tr q cfg.inputSymbol cfg.workTapeSymbols = act := rfl
  let cPosM (m : ℕ) (t : Fin k) : Bool :=
    decide ((m = 0 ∧ cfg.workTapePos t = -1 ∧ (act.workTapes t).2 = .pos) ∨
      (m > 0 ∧ midWorkPos (cfg := cfg) act t = some ((m - 1 : ℕ) : ℤ) ∧
        (act.workTapes t).2 = .pos))
  let cNegM (m : ℕ) (t : Fin k) : Bool :=
    decide ((m = 0 ∧ cfg.workTapePos t = 0 ∧ (act.workTapes t).2 = .neg) ∨
      (m > 0 ∧ midWorkPos (cfg := cfg) act t = some (-((m - 1 : ℕ) : ℤ) - 1) ∧
        (act.workTapes t).2 = .neg))
  have hbool2 : ∀ a b c : Bool, (a || (b && !(b && c))) = (a || (b && !c)) := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  have hbool3 : ∀ a b c d : Bool, (a || (b && !(b && c && d))) = (a || (b && !(c && d))) := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  have hwalk : ∀ m ≤ L, ∃ cm, cm.length = cells.length ∧
      (∀ i < m, cm.getD i (blankSimCell k) =
        { cells.getD i (blankSimCell k) with
          inpHead := decide (i = (act.apply cfg).inputPos.val)
          workPos := fun t => (act.apply cfg).workTapes t (i : ℤ)
          workPosHead := fun t => decide ((act.apply cfg).workTapePos t = (i : ℤ))
          workNeg := fun t => (act.apply cfg).workTapes t (-(i : ℤ) - 1)
          workNegHead := fun t => decide ((act.apply cfg).workTapePos t = -(i : ℤ) - 1) }) ∧
      (∀ i, m ≤ i → cm.getD i (blankSimCell k) = cellsR.getD i (blankSimCell k)) ∧
      HalfDetPath (multiSimH tm) u m
        ⟨some (.simApplyLeft q cfg.inputSymbol cfg.workTapeSymbols out false (cPosM 0) (cNegM 0)),
          cellsR, 0, rawPos⟩
        ⟨some (.simApplyLeft q cfg.inputSymbol cfg.workTapeSymbols out
          (decide (m > 0 ∧ midInpPos (cfg := cfg) act = m - 1 ∧ act.inputTape = .pos ∧
            m - 1 < input.length + 1)) (cPosM m) (cNegM m)), cm, m, rawPos⟩ := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨cellsR, hRlen, fun _ h => by omega, fun _ _ => rfl, by simpa using HalfDetPath.zero _⟩
    | succ m ih =>
      obtain ⟨cm, hlen, hlt, hge, hpath⟩ := ih (by omega)
      have hmL : m < L := by omega
      have hmlen : m < cm.length := by omega
      have hcm : cm.getD m (blankSimCell k) = cellsR.getD m (blankSimCell k) := hge m le_rfl
      have husedm : (cm.getD m (blankSimCell k)).used = true := by
        rw [hcm, hRget m]; simp only [hmL, ↓reduceIte]; rw [hrel.hused m]; simp [hmL]
      have h1 := HalfDetPath.single (H := multiSimH tm) (u := u)
        (q := .simApplyLeft q cfg.inputSymbol cfg.workTapeSymbols out
          (decide (m > 0 ∧ midInpPos (cfg := cfg) act = m - 1 ∧ act.inputTape = .pos ∧
            m - 1 < input.length + 1)) (cPosM m) (cNegM m))
        (cells := cm) (head := m) (rawPos := rawPos) hmlen
        (by rw [multiSimH_tr, multiSimH_blank, multiSimTr_simApplyLeft, husedm]; rfl)
      let res := applyLeftCell act (cm.getD m (blankSimCell k))
        (decide (m > 0 ∧ midInpPos (cfg := cfg) act = m - 1 ∧ act.inputTape = .pos ∧
          m - 1 < input.length + 1)) (cPosM m) (cNegM m)
      have hcanMove : ((cells.getD m (blankSimCell k)).sentinel ||
          (cells.getD m (blankSimCell k)).inpSym.isSome) = decide (m < input.length + 1) := by
        rw [hrel.hsent m]
        cases m with
        | zero => simp
        | succ m' =>
          by_cases hmi : m' < input.length
          · rw [hrel.hinpIn m' hmi]
            simp [show m' + 1 < input.length + 1 by omega]
          · rw [hrel.hinpOut (m' + 1) (by omega)]
            simp [show ¬ m' + 1 < input.length + 1 by omega]
      have hres1 : res.1 =
          { cells.getD m (blankSimCell k) with
            inpHead := decide (m = (act.apply cfg).inputPos.val)
            workPos := fun t => (act.apply cfg).workTapes t (m : ℤ)
            workPosHead := fun t => decide ((act.apply cfg).workTapePos t = (m : ℤ))
            workNeg := fun t => (act.apply cfg).workTapes t (-(m : ℤ) - 1)
            workNegHead := fun t => decide ((act.apply cfg).workTapePos t = -(m : ℤ) - 1) } := by
        clear h1 hpath
        simp only [res, applyLeftCell_val, cPosM, cNegM]; rw [hcm, hRget m]
        simp only [hmL, ↓reduceIte, hact]; congr 1
        · rw [hcanMove, hbool3]
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_iff, hinp_move m]
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, not_and_or,
            eq_comm (a := m)]
        · funext t
          rw [hbool2]
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_iff, hwPos_move t m]
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, decide_eq_false_iff_not]
        · funext t
          rw [hbool2]
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_iff, hwNeg_move t m]
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, decide_eq_false_iff_not]
      have hres2 : res.2.1 =
          decide (m + 1 > 0 ∧ midInpPos (cfg := cfg) act = m ∧ act.inputTape = .pos ∧
            m < input.length + 1) := by
        clear h1 hpath
        simp only [res, applyLeftCell_val]; rw [hcm, hRget m]
        simp only [hmL, ↓reduceIte, hcanMove, hact]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.succ_pos, true_and]
        have hsym : (m = midInpPos (cfg := cfg) act) ↔ (midInpPos (cfg := cfg) act = m) := eq_comm
        tauto
      have hres3 : res.2.2.1 = cPosM (m + 1) := by
        clear h1 hpath
        funext t; simp only [res, applyLeftCell_val, cPosM]; rw [hcm, hRget m]
        simp only [hmL, ↓reduceIte, hact]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.succ_ne_zero, false_and, false_or,
          Nat.succ_pos, true_and, Nat.add_sub_cancel]
      have hres4 : res.2.2.2 = cNegM (m + 1) := by
        clear h1 hpath
        funext t; simp only [res, applyLeftCell_val, cNegM]; rw [hcm, hRget m]
        simp only [hmL, ↓reduceIte, hact]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.succ_ne_zero, false_and, false_or,
          Nat.succ_pos, true_and, Nat.add_sub_cancel]
      let cm' := cm.set m res.1
      have hmlt1 : m + 1 < cm'.length := by simp [cm', hlen]; omega
      have h1' : HalfDetPath (multiSimH tm) u 1
          ⟨some (.simApplyLeft q cfg.inputSymbol cfg.workTapeSymbols out
            (decide (m > 0 ∧ midInpPos (cfg := cfg) act = m - 1 ∧ act.inputTape = .pos ∧
              m - 1 < input.length + 1)) (cPosM m) (cNegM m)), cm, m, rawPos⟩
          ⟨some (.simApplyLeft q cfg.inputSymbol cfg.workTapeSymbols out
            (decide (m + 1 > 0 ∧ midInpPos (cfg := cfg) act = m ∧ act.inputTape = .pos ∧
              m < input.length + 1)) (cPosM (m + 1)) (cNegM (m + 1))), cm', m + 1, rawPos⟩ := by
        simpa only [HalfAction.apply_localAct_left, hmlt1, ↓reduceIte, cm', res,
          hres2, hres3, hres4, act] using h1
      refine ⟨cm', by simp [cm', hlen], fun i hi => ?_, fun i hi => ?_, hpath.trans h1'⟩
      · by_cases him : i = m
        · rw [him, getD_set_eq _ _ _ _ hmlen, hres1]
        · rw [getD_set_ne _ _ _ him]; exact hlt i (by omega)
      · rw [getD_set_ne _ _ _ (by omega)]; exact hge i (by omega)
  obtain ⟨cL, hlenL, hltL, hgeL, hwalkL⟩ := hwalk L le_rfl
  have hc0Pos : cPosM 0 =
      fun t => decide (cfg.workTapePos t = -1 ∧ (act.workTapes t).2 = .pos) := by
    funext t; simp [cPosM]
  have hc0Neg : cNegM 0 =
      fun t => decide (cfg.workTapePos t = 0 ∧ (act.workTapes t).2 = .neg) := by
    funext t; simp [cNegM]
  have hcInp_eq : decide (L > 0 ∧ midInpPos (cfg := cfg) act = L - 1 ∧ act.inputTape = .pos ∧
      L - 1 < input.length + 1) = decide ((act.apply cfg).inputPos.val = L) := by
    have hmid_lt : midInpPos (cfg := cfg) act < L := by
      simp only [midInpPos]; have := hrel.hinpPos; split_ifs <;> omega
    rw [decide_eq_decide, eq_comm (a := (act.apply cfg).inputPos.val), hinp_move L]
    have hne : midInpPos (cfg := cfg) act ≠ L := by omega
    simp [hne]
  have hcPos_eq : cPosM L = fun t => decide ((act.apply cfg).workTapePos t = (L : ℤ)) := by
    funext t; have hLge := hrel.hL_ge
    have hmid_ne : midWorkPos (cfg := cfg) act t ≠ some (L : ℤ) := by
      simp only [midWorkPos]
      split_ifs with h1 h2 h3 h4
      · simp
      · simp
      · have := hrel.hwPosBd t (by omega); simp; omega
      · simp; omega
      · by_cases h0 : 0 ≤ cfg.workTapePos t
        · have := hrel.hwPosBd t h0; simp; omega
        · simp; omega
    dsimp only [cPosM]; rw [decide_eq_decide, hwPos_move t L]; simp [hmid_ne]
  have hcNeg_eq : cNegM L = fun t => decide ((act.apply cfg).workTapePos t = -(L : ℤ) - 1) := by
    funext t; have hLge := hrel.hL_ge
    have hmid_ne : midWorkPos (cfg := cfg) act t ≠ some (-(L : ℤ) - 1) := by
      simp only [midWorkPos]
      split_ifs with h1 h2 h3 h4
      · simp
      · simp
      · simp; omega
      · have := hrel.hwNegBd t (by omega); simp; omega
      · by_cases h0 : cfg.workTapePos t < 0
        · have := hrel.hwNegBd t h0; simp; omega
        · simp; omega
    dsimp only [cNegM]; rw [decide_eq_decide, hwNeg_move t L]; simp [hmid_ne]
  rw [hc0Pos, hc0Neg, hcInp_eq, hcPos_eq, hcNeg_eq] at hwalkL
  have hLlen' : L < cL.length := by omega
  have hcL_blank : cL.getD L (blankSimCell k) = blankSimCell k := by
    rw [hgeL L le_rfl, hRget L]; simp
  have hdone := HalfDetPath.single (H := multiSimH tm) (u := u)
    (q := .simApplyLeft q cfg.inputSymbol cfg.workTapeSymbols out
      (decide ((act.apply cfg).inputPos.val = L))
      (fun t => decide ((act.apply cfg).workTapePos t = (L : ℤ)))
      (fun t => decide ((act.apply cfg).workTapePos t = -(L : ℤ) - 1)))
    (cells := cL) (head := L) (rawPos := rawPos) hLlen'
    (by rw [multiSimH_tr, multiSimH_blank, multiSimTr_simApplyLeft, hcL_blank,
      blankSimCell_val]; rfl)
  let cInpL := decide ((act.apply cfg).inputPos.val = L)
  let cPosL : Fin k → Bool := fun t => decide ((act.apply cfg).workTapePos t = (L : ℤ))
  let cNegL : Fin k → Bool := fun t => decide ((act.apply cfg).workTapePos t = -(L : ℤ) - 1)
  let anyCarry := cInpL || decide (∃ t : Fin k, cPosL t = true ∨ cNegL t = true)
  let cellLTrue : SimCell k :=
    { blankSimCell k with
      used := true, inpHead := cInpL, workPosHead := cPosL, workNegHead := cNegL }
  let cellL := if anyCarry then cellLTrue else blankSimCell k
  let cfin := cL.set L cellL
  let L' := if anyCarry then L + 1 else L
  have hdone' : HalfDetPath (multiSimH tm) u 1
      ⟨some (.simApplyLeft q cfg.inputSymbol cfg.workTapeSymbols out cInpL cPosL cNegL),
        cL, L, rawPos⟩
      ⟨some (.simReturn act.state out), cfin, L - 1, rawPos⟩ := by
    simp only [HalfAction.apply_localAct_right] at hdone
    exact hdone
  -- Bound the new positions by `L + 1`
  have hinp_leL : (act.apply cfg).inputPos.val ≤ L := by
    have h1 := val_moveInputPos_le cfg.inputPos act.inputTape
    have h2 := hrel.hinpPos
    simp only [Action.apply]; omega
  have hwPos_leL : ∀ t, 0 ≤ (act.apply cfg).workTapePos t →
      ((act.apply cfg).workTapePos t).toNat ≤ L := by
    intro t h0
    simp only [Action.apply] at h0 ⊢
    cases hd : (act.workTapes t).2 with
    | zero =>
      simp only [hd, SignType.cast, add_zero] at h0 ⊢
      have := hrel.hwPosBd t h0; omega
    | neg =>
      simp only [hd, SignType.cast] at h0 ⊢
      have := hrel.hwPosBd t (by omega); omega
    | pos =>
      simp only [hd, SignType.cast] at h0 ⊢
      by_cases hc : 0 ≤ cfg.workTapePos t
      · have := hrel.hwPosBd t hc; omega
      · omega
  have hwNeg_leL : ∀ t, (act.apply cfg).workTapePos t < 0 →
      (-(act.apply cfg).workTapePos t - 1).toNat ≤ L := by
    intro t h0
    simp only [Action.apply] at h0 ⊢
    cases hd : (act.workTapes t).2 with
    | zero =>
      simp only [hd, SignType.cast, add_zero] at h0 ⊢
      have := hrel.hwNegBd t h0; omega
    | neg =>
      simp only [hd, SignType.cast] at h0 ⊢
      by_cases hc : cfg.workTapePos t < 0
      · have := hrel.hwNegBd t hc; omega
      · omega
    | pos =>
      simp only [hd, SignType.cast] at h0 ⊢
      have := hrel.hwNegBd t (by omega); omega
  have hwork_blank : ∀ (t : Fin k) (j : ℕ), L ≤ j →
      (act.apply cfg).workTapes t (j : ℤ) = none ∧
      (act.apply cfg).workTapes t (-(j : ℤ) - 1) = none := by
    intro t j hj
    have hpos_ne : cfg.workTapePos t ≠ (j : ℤ) := by
      intro heq; have := hrel.hwPosBd t (by omega); omega
    have hneg_ne : cfg.workTapePos t ≠ -(j : ℤ) - 1 := by
      intro heq; have := hrel.hwNegBd t (by omega); omega
    have hb := hrel.hblank j hj
    have hwP : cfg.workTapes t (j : ℤ) = none := by
      rw [← hrel.hwPos t j, hb]; rfl
    have hwN : cfg.workTapes t (-(j : ℤ) - 1) = none := by
      rw [← hrel.hwNeg t j, hb]; rfl
    simp only [Action.apply]
    cases (act.workTapes t).1 with
    | none => exact ⟨hwP, hwN⟩
    | some sym =>
      exact ⟨by simp [Function.update, Ne.symm hpos_ne, hwP],
        by simp [Function.update, Ne.symm hneg_ne, hwN]⟩
  have hget_fin : ∀ i, cfin.getD i (blankSimCell k) =
      if i < L then
        { cells.getD i (blankSimCell k) with
          inpHead := decide (i = (act.apply cfg).inputPos.val)
          workPos := fun t => (act.apply cfg).workTapes t (i : ℤ)
          workPosHead := fun t => decide ((act.apply cfg).workTapePos t = (i : ℤ))
          workNeg := fun t => (act.apply cfg).workTapes t (-(i : ℤ) - 1)
          workNegHead := fun t => decide ((act.apply cfg).workTapePos t = -(i : ℤ) - 1) }
      else if i = L then cellL
      else blankSimCell k := by
    intro i
    by_cases hiL : i = L
    · rw [hiL, getD_set_eq _ _ _ _ hLlen']; simp only [Nat.lt_irrefl, ↓reduceIte]
    · rw [getD_set_ne _ _ _ hiL]
      by_cases hlt : i < L
      · simp only [hlt, ↓reduceIte]; exact hltL i hlt
      · simp only [hlt, hiL, ↓reduceIte]; rw [hgeL i (by omega), hRget i]
        simp only [hlt, ↓reduceIte]
  have hsim' : SimTapeRel k input (act.apply cfg) L' cfin := by
    refine ⟨by have := hrel.hL_ge; dsimp only [L']; split_ifs <;> omega,
      by dsimp only [L', cfin]; simp only [List.length_set, hlenL]; split_ifs <;> omega,
      fun i => by
        have hLge := hrel.hL_ge
        rw [hget_fin i]; split_ifs with h1 h2
        · exact hrel.hsent i
        · rw [h2]; dsimp only [cellL, cellLTrue]; split_ifs <;> simp [blankSimCell_val] <;> omega
        · simp [blankSimCell_val]; omega,
      fun i => by
        rw [hget_fin i]; split_ifs with h1 h2
        · rw [hrel.hused i]; dsimp only [L']; split_ifs <;> simp [h1, Nat.lt_succ_of_lt h1]
        · rw [h2]; dsimp only [cellL, cellLTrue, L']; split_ifs <;> simp [blankSimCell_val]
        · dsimp only [L']; split_ifs <;> simp [blankSimCell_val] <;> omega,
      fun i hi => by
        rw [hget_fin i]
        have h1 : ¬ i < L := by dsimp only [L'] at hi; split_ifs at hi <;> omega
        by_cases h2 : i = L
        · rw [h2]
          have hna : anyCarry = false := by
            cases ha : anyCarry with
            | false => rfl
            | true => simp only [L', ha, ↓reduceIte] at hi; omega
          simp [cellL, hna]
        · simp [h1, h2],
      by
        rw [hget_fin 0]
        have h0L : 0 < L := by have := hrel.hL_ge; omega
        simp only [h0L, ↓reduceIte]; exact hrel.hinp0,
      fun i hi => by
        rw [hget_fin (i + 1)]
        have h1 : i + 1 < L := by
          by_contra hge
          have hb := hrel.hblank (i + 1) (by omega)
          have h := hrel.hinpIn i hi
          rw [hb] at h; simp [blankSimCell_val] at h
        simp only [h1, ↓reduceIte]; exact hrel.hinpIn i hi,
      fun i hi => by
        rw [hget_fin i]; split_ifs with h1 h2
        · exact hrel.hinpOut i hi
        · dsimp only [cellL, cellLTrue]; split_ifs <;> rfl
        · rfl,
      by
        dsimp only [L']
        cases ha : anyCarry with
        | true => simp only [↓reduceIte]; omega
        | false =>
          have hne : (act.apply cfg).inputPos.val ≠ L := by
            intro heq
            have hc : cInpL = true := decide_eq_true heq
            simp [anyCarry, hc] at ha
          simp only [Bool.false_eq_true, ↓reduceIte]; omega,
      fun i => by
        rw [hget_fin i]; split_ifs with h1 h2
        · rfl
        · rw [h2]; dsimp only [cellL, cellLTrue]
          cases ha : anyCarry with
          | true => simp only [↓reduceIte, cInpL, eq_comm]
          | false =>
            have hne : (act.apply cfg).inputPos.val ≠ L := by
              intro heq
              have hc : cInpL = true := decide_eq_true heq
              simp [anyCarry, hc] at ha
            simp only [Bool.false_eq_true, ↓reduceIte, blankSimCell_val,
              decide_eq_false (Ne.symm hne)]
        · simp only [blankSimCell_val]
          exact (decide_eq_false (by omega)).symm,
      fun t j => by
        rw [hget_fin j]; split_ifs with h1 h2
        · rfl
        · rw [h2]; dsimp only [cellL, cellLTrue]
          split_ifs <;> exact (hwork_blank t L le_rfl).1.symm
        · exact (hwork_blank t j (by omega)).1.symm,
      fun t j => by
        rw [hget_fin j]; split_ifs with h1 h2
        · rfl
        · rw [h2]; dsimp only [cellL, cellLTrue]
          split_ifs <;> exact (hwork_blank t L le_rfl).2.symm
        · exact (hwork_blank t j (by omega)).2.symm,
      fun t j => by
        rw [hget_fin j]; split_ifs with h1 h2
        · rfl
        · rw [h2]; dsimp only [cellL, cellLTrue]
          cases ha : anyCarry with
          | true => simp only [↓reduceIte, cPosL]
          | false =>
            have hne : (act.apply cfg).workTapePos t ≠ (L : ℤ) := by
              intro heq
              have hc : cPosL t = true := decide_eq_true heq
              have hex : ∃ i : Fin k, cPosL i = true ∨ cNegL i = true := ⟨t, Or.inl hc⟩
              simp [anyCarry, hex] at ha
            simp only [Bool.false_eq_true, ↓reduceIte, blankSimCell_val, decide_eq_false hne]
        · have hne : (act.apply cfg).workTapePos t ≠ (j : ℤ) := by
            intro heq; have := hwPos_leL t (by omega); omega
          simp only [blankSimCell_val, decide_eq_false hne],
      fun t j => by
        rw [hget_fin j]; split_ifs with h1 h2
        · rfl
        · rw [h2]; dsimp only [cellL, cellLTrue]
          cases ha : anyCarry with
          | true => simp only [↓reduceIte, cNegL]
          | false =>
            have hne : (act.apply cfg).workTapePos t ≠ -(L : ℤ) - 1 := by
              intro heq
              have hc : cNegL t = true := decide_eq_true heq
              have hex : ∃ i : Fin k, cPosL i = true ∨ cNegL i = true := ⟨t, Or.inr hc⟩
              simp [anyCarry, hex] at ha
            simp only [Bool.false_eq_true, ↓reduceIte, blankSimCell_val, decide_eq_false hne]
        · have hne : (act.apply cfg).workTapePos t ≠ -(j : ℤ) - 1 := by
            intro heq; have := hwNeg_leL t (by omega); omega
          simp only [blankSimCell_val, decide_eq_false hne],
      fun t h0 => by
        have hle := hwPos_leL t h0
        dsimp only [L']
        cases ha : anyCarry with
        | true => simp only [↓reduceIte]; omega
        | false =>
          have hne : ((act.apply cfg).workTapePos t).toNat ≠ L := by
            intro heq
            have hzeq : (act.apply cfg).workTapePos t = (L : ℤ) := by omega
            have hc : cPosL t = true := decide_eq_true hzeq
            have hex : ∃ i : Fin k, cPosL i = true ∨ cNegL i = true := ⟨t, Or.inl hc⟩
            simp [anyCarry, hex] at ha
          simp only [Bool.false_eq_true, ↓reduceIte]; omega,
      fun t h0 => by
        have hle := hwNeg_leL t h0
        dsimp only [L']
        cases ha : anyCarry with
        | true => simp only [↓reduceIte]; omega
        | false =>
          have hne : (-(act.apply cfg).workTapePos t - 1).toNat ≠ L := by
            intro heq
            have hzeq : (act.apply cfg).workTapePos t = -(L : ℤ) - 1 := by omega
            have hc : cNegL t = true := decide_eq_true hzeq
            have hex : ∃ i : Fin k, cPosL i = true ∨ cNegL i = true := ⟨t, Or.inr hc⟩
            simp [anyCarry, hex] at ha
          simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
  exact ⟨cfin, L', by dsimp only [L']; split_ifs <;> omega,
    by dsimp only [L']; split_ifs <;> omega, hsim', hwalkL.trans hdone'⟩

/-- Complete deterministic single-step simulation of one live step of `tm`. -/
private theorem detPath_simStep (u : List Bool) {input : List Bool} {cfg : Cfg k Bool State input}
    {q : State} (hq : cfg.state = some q) {L rawPos : ℕ} {cells : List (SimCell k)}
    (hrel : SimTapeRel k input cfg L cells) :
    let cfg' := tm.step cfg
    ∃ cells' L' s,
      L' ≤ L + 1 ∧
      s = 4 * L + 1 ∧
      SimTapeRel k input cfg' L' cells' ∧
      HalfDetPath (multiSimH tm) u s
        ⟨some (.simRead q (outRegOf cfg.output) none (fun _ => none)), cells, 0, rawPos⟩
        ⟨some (.simReturn cfg'.state (outRegOf cfg'.output)), cells', 0, rawPos⟩ := by
  intro cfg'
  have hcfg' : cfg' = (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg :=
    tm.step_of_state hq
  have hout' : outRegOf cfg'.output =
      (outRegOf cfg.output).update (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).output := by
    rw [hcfg']; exact outRegOf_append_option cfg.output _
  obtain ⟨c1, hLlt1, hget1, hd1⟩ := detPath_simRead tm u hrel q (outRegOf cfg.output)
  have hrel1 : SimTapeRel k input cfg L c1 := by
    refine ⟨hrel.hL_ge, by omega, fun i => by rw [hget1]; exact hrel.hsent i,
      fun i => by rw [hget1]; exact hrel.hused i,
      fun i hi => by rw [hget1]; exact hrel.hblank i hi,
      by rw [hget1]; exact hrel.hinp0,
      fun i hi => by rw [hget1]; exact hrel.hinpIn i hi,
      fun i hi => by rw [hget1]; exact hrel.hinpOut i hi,
      hrel.hinpPos, fun i => by rw [hget1]; exact hrel.hinpHead i,
      fun i j => by rw [hget1]; exact hrel.hwPos i j,
      fun i j => by rw [hget1]; exact hrel.hwNeg i j,
      fun i j => by rw [hget1]; exact hrel.hwPosHead i j,
      fun i j => by rw [hget1]; exact hrel.hwNegHead i j,
      hrel.hwPosBd, hrel.hwNegBd⟩
  obtain ⟨c2, hlen2, hget2, hd2⟩ :=
    detPath_simApplyRight tm u hrel1 hLlt1 q (outRegOf cfg'.output)
  obtain ⟨c3, L', hLL', hL'le, hsim3, hd3⟩ :=
    detPath_simApplyLeft tm u hrel1 hlen2 hLlt1 q (outRegOf cfg'.output) hget2
  have hret := detPath_walkRight_to_sentinel tm (u := u)
    (q := .simReturn (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).state (outRegOf cfg'.output))
    (cells := c3) (head := L - 1) (rawPos := rawPos)
    (by have h1 := hsim3.hL_le; have h2 := hrel.hL_ge; omega) hsim3.hsent
    (fun c hc => by simp [hc])
  rw [← hout'] at hd1
  have hpath := ((hd1.trans hd2).trans hd3).trans hret
  have hst' : (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).state = cfg'.state := by
    rw [hcfg']; rfl
  rw [hst'] at hpath
  rw [← hcfg'] at hsim3
  have hs_eq : L + 1 + L + (L + 1) + (L - 1) = 4 * L + 1 := by
    have := hrel.hL_ge; omega
  rw [hs_eq] at hpath
  exact ⟨c3, L', 4 * L + 1, hL'le, rfl, hsim3, hpath⟩

private theorem rejectLoop_never_halts (u : List Bool) :
    ∀ (s : ℕ) {cells : List (SimCell k)} {head rawPos : ℕ}
      {c_end : HalfCfg (SimQ k State) (SimCell k)},
      (multiSimH tm).ReachesIn u s ⟨some .rejectLoop, cells, head, rawPos⟩ c_end →
      c_end.state ≠ none := by
  intro s; induction s with
  | zero => intro _ _ _ _ hR; cases hR; simp
  | succ s ih =>
    intro _ _ _ _ hR; rcases hR with _ | ⟨⟨_, hmem⟩, hrest⟩
    simp only [multiSimH_tr, multiSimTr_rejectLoop, List.mem_singleton] at hmem; subst hmem
    exact ih (by simpa only [HalfAction.apply_localAct_stay] using hrest)

private theorem phase3_forward (u : List Bool) {input : List Bool} :
    ∀ (t : ℕ) {cfg : Cfg k Bool State input} {q : State} {L rawPos : ℕ}
      {cells : List (SimCell k)},
      cfg.state = some q →
      SimTapeRel k input cfg L cells →
      (tm.runFrom cfg t).Halted →
      (tm.runFrom cfg t).output = [true] →
      ∃ s ≤ t * (4 * (L + t) + 2) + 1,
        (multiSimH tm).HaltsFromIn u
          ⟨some (.simRead q (outRegOf cfg.output) none (fun _ => none)), cells, 0, rawPos⟩ s := by
  intro t
  induction t with
  | zero =>
    intro cfg q _ _ _ hq _ hhalt _
    simp [runFrom_zero, Cfg.Halted, hq] at hhalt
  | succ t ih =>
    intro cfg q L rawPos cells hq hrel hhalt hout
    obtain ⟨c1, L1, s1, hL1, hs1, hsim1, hd1⟩ := detPath_simStep tm u hq hrel
    have h0len : 0 < c1.length := by have h1 := hsim1.hL_ge; have h2 := hsim1.hL_le; omega
    have hset0 : c1.set 0 (c1.getD 0 (blankSimCell k)) = c1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0len, Option.getD_some]
      exact List.set_getElem_self h0len
    have hrun : tm.runFrom cfg (t + 1) = tm.runFrom (tm.step cfg) t := by
      simp [runFrom_succ]
    rw [hrun] at hhalt hout
    cases hst' : (tm.step cfg).state with
    | none =>
      have hhalt_eq : tm.runFrom (tm.step cfg) t = tm.step cfg :=
        tm.runFrom_eq_of_halt (tm.step cfg) (Nat.zero_le t) (by simpa [runFrom_zero] using hst')
      rw [hhalt_eq] at hout
      have houtReg : outRegOf (tm.step cfg).output = .oneTrue :=
        (outRegOf_eq_oneTrue_iff _).mpr hout
      rw [hst', houtReg] at hd1
      have hfin := HalfDetPath.single (H := multiSimH tm) (u := u)
        (q := .simReturn none .oneTrue) (cells := c1) (head := 0) (rawPos := rawPos) h0len
        (by rw [multiSimH_tr, multiSimH_blank, multiSimTr_simReturn, hsim1.hsent 0]; rfl)
      simp only [HalfAction.apply_localAct_stay, hset0] at hfin
      refine ⟨s1 + 1, ?_, ⟨_, (hd1.trans hfin).toReachesIn, rfl⟩⟩
      have h1 : 4 * L + 2 ≤ 4 * (L + (t + 1)) + 2 := by omega
      have h2 : 4 * (L + (t + 1)) + 2 ≤ (t + 1) * (4 * (L + (t + 1)) + 2) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    | some q' =>
      rw [hst'] at hd1
      have hcont := HalfDetPath.single (H := multiSimH tm) (u := u)
        (q := .simReturn (some q') (outRegOf (tm.step cfg).output))
        (cells := c1) (head := 0) (rawPos := rawPos) h0len
        (by rw [multiSimH_tr, multiSimH_blank, multiSimTr_simReturn, hsim1.hsent 0]; rfl)
      simp only [HalfAction.apply_localAct_stay, hset0] at hcont
      obtain ⟨s2, hs2, c_end, hR2, hend⟩ := ih hst' hsim1 hhalt hout
      refine ⟨s1 + 1 + s2, ?_, c_end, (hd1.trans hcont).toReachesIn.trans hR2, hend⟩
      have hmono : t * (4 * (L1 + t) + 2) ≤ t * (4 * (L + (t + 1)) + 2) :=
        Nat.mul_le_mul_left t (by omega)
      have h1step : s1 + 1 ≤ 4 * (L + (t + 1)) + 2 := by omega
      have hsucc : (t + 1) * (4 * (L + (t + 1)) + 2) =
          t * (4 * (L + (t + 1)) + 2) + (4 * (L + (t + 1)) + 2) := by ring
      omega

private theorem phase3_backward (u : List Bool) {input : List Bool} :
    ∀ (s : ℕ) {cfg : Cfg k Bool State input} {q : State} {L rawPos : ℕ}
      {cells : List (SimCell k)} {c_end : HalfCfg (SimQ k State) (SimCell k)},
      cfg.state = some q →
      SimTapeRel k input cfg L cells →
      (multiSimH tm).ReachesIn u s
        ⟨some (.simRead q (outRegOf cfg.output) none (fun _ => none)), cells, 0, rawPos⟩ c_end →
      c_end.state = none →
      ∃ t, (tm.runFrom cfg t).Halted ∧ (tm.runFrom cfg t).output = [true] := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro cfg q L rawPos cells c_end hq hrel hR hst
    obtain ⟨c1, L1, s1, _, hs1, hsim1, hd1⟩ := detPath_simStep tm u hq hrel
    obtain ⟨hle1, hR1⟩ := hd1.split_halting hR hst
    have h0len : 0 < c1.length := by have h1 := hsim1.hL_ge; have h2 := hsim1.hL_le; omega
    have hset0 : c1.set 0 (c1.getD 0 (blankSimCell k)) = c1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0len, Option.getD_some]
      exact List.set_getElem_self h0len
    cases hst' : (tm.step cfg).state with
    | none =>
      rw [hst'] at hR1
      by_cases hout : outRegOf (tm.step cfg).output = .oneTrue
      · exact ⟨1, by simpa [runFrom_succ, runFrom_zero, Cfg.Halted] using hst',
          by simpa [runFrom_succ, runFrom_zero] using (outRegOf_eq_oneTrue_iff _).mp hout⟩
      · have htr_rej : (multiSimH tm).tr (.simReturn none (outRegOf (tm.step cfg).output))
            (c1.getD 0 (blankSimCell k)) =
            [.localAct (c1.getD 0 (blankSimCell k)) .stay (some .rejectLoop)] := by
          simp only [multiSimH_tr, multiSimTr_simReturn]
          rw [hsim1.hsent 0]
          simp only [decide_true, ↓reduceIte, hout]
        have hrej := HalfDetPath.single (H := multiSimH tm) (u := u)
          (q := .simReturn none (outRegOf (tm.step cfg).output))
          (cells := c1) (head := 0) (rawPos := rawPos) h0len htr_rej
        simp only [HalfAction.apply_localAct_stay, hset0] at hrej
        obtain ⟨_, hR2⟩ := hrej.split_halting hR1 hst
        exact absurd hst (rejectLoop_never_halts tm u _ hR2)
    | some q' =>
      rw [hst'] at hR1
      have hcont := HalfDetPath.single (H := multiSimH tm) (u := u)
        (q := .simReturn (some q') (outRegOf (tm.step cfg).output))
        (cells := c1) (head := 0) (rawPos := rawPos) h0len
        (by rw [multiSimH_tr, multiSimH_blank, multiSimTr_simReturn, hsim1.hsent 0]; rfl)
      simp only [HalfAction.apply_localAct_stay, hset0] at hcont
      obtain ⟨hle2, hR2⟩ := hcont.split_halting hR1 hst
      have hlt : s - s1 - 1 < s := by have := hrel.hL_ge; omega
      obtain ⟨t, ht_halt, ht_out⟩ := ih (s - s1 - 1) hlt hst' hsim1 hR2 hst
      refine ⟨t + 1, ?_, ?_⟩
      · simpa [runFrom_succ] using ht_halt
      · simpa [runFrom_succ] using ht_out

/-- **Forward soundness of `multiSimH`**: if `tm` accepts `frame (extractZ u) ++ v` in `t` steps
(halts with output `[true]`), then `multiSimH tm` halts on `u` in an explicit polynomial number
of steps in `|(extractLenInfo u).1|`, `|extractZ u|`, `|v|`, and `t`. -/
theorem multiSimH_forward (u v : List Bool) (t : ℕ)
    (hhalt : (tm.runFrom (tm.initCfg (frame (extractZ u) ++ v)) t).Halted)
    (hout : (tm.runFrom (tm.initCfg (frame (extractZ u) ++ v)) t).output = [true]) :
    let b := (extractLenInfo u).1.length
    let z := (extractZ u).length
    (multiSimH tm).HaltsWithin u
      ((b + 1) * (2 * b + 5) + z * (2 * b + 4 * z + 12) + (2 * b + 4 * z + 2 * v.length + 17) +
        (t * (4 * (b + 2 * z + v.length + 4 + t) + 2) + 1)) := by
  intro b z
  obtain ⟨c1, L1, s1, hL1, hs1, hrel1, hlt1, hd1⟩ := phase1_detPath tm u
  have hflen : (frame (extractZ u)).length = 2 * z + 1 := by simp [length_frame, z]
  obtain ⟨c2, L2, s2, hL2, hs2, hsim2, hR2⟩ :=
    phase2_forward tm u v hrel1 (by omega) hlt1
  have hout0 : outRegOf (tm.initCfg (frame (extractZ u) ++ v)).output = .empty := rfl
  rw [← hout0] at hR2
  obtain ⟨s3, hs3, c_end, hR3, hend⟩ :=
    phase3_forward tm u t (q := tm.q₀) rfl hsim2 hhalt hout
  refine ⟨s1 + s2 + s3, ?_, c_end, (hd1.toReachesIn.trans hR2).trans hR3, hend⟩
  have hL1' : L1 ≤ b + 2 * z + 3 := hL1
  have hs1' : s1 ≤ (b + 1) * (2 * b + 5) + z * (2 * b + 4 * z + 12) +
      (2 * b + 2 * z + 10) := hs1
  have hL2_le : L2 ≤ b + 2 * z + v.length + 4 := by omega
  have hs3_le : s3 ≤ t * (4 * (b + 2 * z + v.length + 4 + t) + 2) + 1 := by
    have := Nat.mul_le_mul_left t
      (show 4 * (L2 + t) + 2 ≤ 4 * (b + 2 * z + v.length + 4 + t) + 2 by omega)
    omega
  omega

/-- **Backward soundness of `multiSimH`**: if `multiSimH tm` halts on raw input `u`, then there
exists some witness `v : List Bool` such that `tm` accepts `frame (extractZ u) ++ v` (halts with
output `[true]`). -/
theorem multiSimH_backward (u : List Bool) (h : (multiSimH tm).Halts u) :
    ∃ v : List Bool, tm.Computes (frame (extractZ u) ++ v) [true] := by
  obtain ⟨s, c_end, hR, hend⟩ := h
  obtain ⟨c1, L1, s1, _, _, hrel1, hlt1, hd1⟩ := phase1_detPath tm u
  obtain ⟨_, hR1⟩ := hd1.split_halting hR hend
  have hflen : 1 ≤ (frame (extractZ u)).length := by simp [length_frame]
  obtain ⟨v, c2, L2, s2, hsim2, hR2⟩ := phase2_backward tm u (s - s1) hrel1 hflen hlt1 hR1 hend
  have hout0 : outRegOf (tm.initCfg (frame (extractZ u) ++ v)).output = .empty := rfl
  rw [← hout0] at hR2
  obtain ⟨t, ht_halt, ht_out⟩ := phase3_backward tm u s2 (q := tm.q₀) rfl hsim2 hR2 hend
  exact ⟨v, t, ht_halt, ht_out⟩

end SimProof
end Papers.lipics_stacs_2019_20

