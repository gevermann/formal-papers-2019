module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Bournez and Arnaud Durand, "Recursion
   Schemes, Discrete Differential Equations and Characterization of Polynomial Time Computations",
   lipics-mfcs-2019-23, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.23. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2019_23.TMTapeRM
import Mathlib.Tactic.Ring

/-!
# Work-Tape Action Compilation for Multi-Tape Turing Machine Simulation

This helper module implements and verifies the compiled register-machine subroutines updating
all work-tape heads and base-4 stacks (`bWorkAll`, `blockWF_workAll`, `blockRuns_workAll`)
used by `Papers.lipics_mfcs_2019_23.TMSimulation`.
-/

public section

namespace Papers.lipics_mfcs_2019_23

open Turing Turing.MultiTapeTM

section TMWorkInternal

private def bShiftWorkSide {p k : ℕ} (pushSide popSide headReg : Fin (regDim p k + 1)) :
    RMProgram (regDim p k) :=
  blockSeq (bMul4PushReg pushSide rTmp headReg)
    (blockSeq (bDivMod4 popSide rQuo rRem rQ1 rR1 rPow rHalf rZero rOne rCmp)
      (blockSeq (bCopy popSide rQuo) (bCopy headReg rRem)))

private def bWorkOne {p k : ℕ} (i : Fin k) (act : Option (Option Bool) × SignType) :
    RMProgram (regDim p k) :=
  let bW := match act.1 with
    | none => []
    | some s => bSetConst (wHead i) rOne (symCode s)
  let bM := match act.2 with
    | .zero => []
    | .pos => bShiftWorkSide (wLeft i) (wRight i) (wHead i)
    | .neg => bShiftWorkSide (wRight i) (wLeft i) (wHead i)
  blockSeq bW bM

/-- Compiled register-machine block updating all work tapes in list `l` according to `workAct`. -/
def bWorkAll {p k : ℕ} (workAct : Fin k → Option (Option Bool) × SignType) :
    List (Fin k) → RMProgram (regDim p k)
  | [] => []
  | i :: rest => blockSeq (bWorkOne i (workAct i)) (bWorkAll workAct rest)

private theorem blockWF_shiftWorkSide {p k : ℕ} (pushSide popSide headReg : Fin (regDim p k + 1)) :
    BlockWF (bShiftWorkSide (p := p) (k := k) pushSide popSide headReg) :=
  blockWF_seq (blockWF_mul4PushReg _ _ _)
    (blockWF_seq (blockWF_divMod4 _ _ _ _ _ _ _ _ _ _)
      (blockWF_seq (blockWF_copy _ _) (blockWF_copy _ _)))

private theorem blockWF_workOne {p k : ℕ} (i : Fin k) (act : Option (Option Bool) × SignType) :
    BlockWF (bWorkOne (p := p) (k := k) i act) := by
  refine blockWF_seq ?_ ?_
  · cases act.1 with
    | none => intro _ hx; simp at hx
    | some _ => exact blockWF_setConst _ _ _
  · cases act.2 with
    | zero => intro _ hx; simp at hx
    | pos => exact blockWF_shiftWorkSide _ _ _
    | neg => exact blockWF_shiftWorkSide _ _ _

/-- Well-formedness of `bWorkAll`. -/
theorem blockWF_workAll {p k : ℕ} (workAct : Fin k → Option (Option Bool) × SignType)
    (l : List (Fin k)) : BlockWF (bWorkAll (p := p) (k := k) workAct l) := by
  induction l with
  | nil => intro _ hx; simp [bWorkAll] at hx
  | cons i rest ih => exact blockWF_seq (blockWF_workOne i (workAct i)) ih

private theorem blockRuns_workOne {p k : ℕ} (i : Fin k) (act : Option (Option Bool) × SignType)
    (g : ℤ → Option Bool) (pos : ℤ) {B : ℕ} (_hBpos : 1 ≤ B)
    (r : Fin (regDim p k + 1) → ℕ)
    (hz : r rZero = 0) (h1 : r rOne = 1)
    (hh : r (wHead i) = symCode (g pos))
    (hl : WorkSideOK g pos (-1) (r (wLeft i)))
    (hr : WorkSideOK g pos 1 (r (wRight i)))
    (hbl : r (wLeft i) < B) (hbr : r (wRight i) < B) :
    let g' := match act.1 with | none => g | some s => Function.update g pos s
    let pos' := pos + (act.2 : ℤ)
    ∃ r_end st, st ≤ 2 * divMod2Bound B + 16 ∧
      BlockRuns (bWorkOne (p := p) (k := k) i act) r r_end st ∧
      r_end (wHead i) = symCode (g' pos') ∧
      WorkSideOK g' pos' (-1) (r_end (wLeft i)) ∧
      WorkSideOK g' pos' 1 (r_end (wRight i)) ∧
      r_end (wLeft i) < 4 * B ∧ r_end (wRight i) < 4 * B ∧
      (∀ j : Fin (regDim p k + 1), NonScratch (p := p) (k := k) j →
        j ≠ wLeft i → j ≠ wHead i → j ≠ wRight i → r_end j = r j) := by
  let g' := match act.1 with | none => g | some s => Function.update g pos s
  let pos' := pos + (act.2 : ℤ)
  have hw1 : ∃ r1 st1, st1 ≤ 3 ∧
      BlockRuns (match act.1 with | none => [] | some s => bSetConst (wHead i) rOne (symCode s))
        r r1 st1 ∧
      r1 rZero = 0 ∧ r1 rOne = 1 ∧
      r1 (wHead i) = symCode (g' pos) ∧
      WorkSideOK g' pos (-1) (r1 (wLeft i)) ∧
      WorkSideOK g' pos 1 (r1 (wRight i)) ∧
      r1 (wLeft i) < B ∧ r1 (wRight i) < B ∧
      (∀ j : Fin (regDim p k + 1), NonScratch (p := p) (k := k) j →
        j ≠ wHead i → r1 j = r j) := by
    cases hwa : act.1 with
    | none =>
      refine ⟨r, 0, by omega, blockRuns_empty r, hz, h1, ?_, ?_, ?_, hbl, hbr, fun _ _ _ => rfl⟩
      · simp [g', hwa, hh]
      · simp [g', hwa, hl]
      · simp [g', hwa, hr]
    | some s =>
      have hrun := blockRuns_setConst (k := regDim p k) (wHead i) rOne
        (Fin.ne_of_val_ne (by simp [wHead_val, rOne_val]; omega)) (symCode s) r h1
      have hsym_lt := symCode_lt s
      have hne_z : wHead (p := p) i ≠ rZero :=
        Fin.ne_of_val_ne (by simp [wHead_val, rZero_val]; omega)
      have hne_1 : wHead (p := p) i ≠ rOne :=
        Fin.ne_of_val_ne (by simp [wHead_val, rOne_val]; omega)
      have hne_l : wHead (p := p) i ≠ wLeft i := Fin.ne_of_val_ne (by simp [wHead_val, wLeft_val])
      have hne_r : wHead (p := p) i ≠ wRight i := Fin.ne_of_val_ne (by simp [wHead_val, wRight_val])
      refine ⟨Function.update r (wHead i) (symCode s), 1 + symCode s, by omega, hrun,
        by simp [hne_z.symm, hz], by simp [hne_1.symm, h1],
        by simp [g', hwa], ?_, ?_, by simp [hne_l.symm, hbl], by simp [hne_r.symm, hbr],
        fun j _ hj => by simp [hj]⟩
      · simp only [g', hwa, Function.update_of_ne hne_l.symm]
        exact workSideOK_update_head g pos (-1) (Or.inr rfl) s _ hl
      · simp only [g', hwa, Function.update_of_ne hne_r.symm]
        exact workSideOK_update_head g pos 1 (Or.inl rfl) s _ hr
  obtain ⟨r1, st1, hst1, hrunW, hr1z, hr1_1, hr1_h, hr1_l, hr1_r, hr1_bl, hr1_br, hr1_oth⟩ := hw1
  have hShift : ∀ (pushSide popSide : Fin (regDim p k + 1)) (dir : ℤ)
      (hdir : dir = 1 ∨ dir = -1)
      (hpu_w : p + 19 ≤ pushSide.val) (hpo_w : p + 19 ≤ popSide.val)
      (hpp : pushSide ≠ popSide) (hph : pushSide ≠ wHead i) (hoh : popSide ≠ wHead i)
      (hpuOK : WorkSideOK g' pos (-dir) (r1 pushSide))
      (hpoOK : WorkSideOK g' pos dir (r1 popSide))
      (hpuLt : r1 pushSide < B) (hpoLt : r1 popSide < B),
      ∃ r2 st2, st2 ≤ 2 * divMod2Bound B + 13 ∧
        BlockRuns (bShiftWorkSide (p := p) (k := k) pushSide popSide (wHead i)) r1 r2 st2 ∧
        r2 (wHead i) = symCode (g' (pos + dir)) ∧
        WorkSideOK g' (pos + dir) (-dir) (r2 pushSide) ∧
        WorkSideOK g' (pos + dir) dir (r2 popSide) ∧
        r2 pushSide < 4 * B ∧ r2 popSide < 4 * B ∧
        (∀ j : Fin (regDim p k + 1), NonScratch (p := p) (k := k) j →
          j ≠ pushSide → j ≠ popSide → j ≠ wHead i → r2 j = r1 j) := by
    intro pushSide popSide dir hdir hpu_w hpo_w hpp hph hoh hpuOK hpoOK hpuLt hpoLt
    have hp_sc := nonScratch_ne_scratch (Or.inr hpu_w : NonScratch (p := p) (k := k) pushSide)
    have ho_sc := nonScratch_ne_scratch (Or.inr hpo_w : NonScratch (p := p) (k := k) popSide)
    have hh_sc := nonScratch_ne_scratch (nonScratch_work (p := p) i).2.1
    have hp1 := blockRuns_mul4PushReg (k := regDim p k) pushSide rTmp (wHead i)
      hp_sc.2.2.2.2.2.1 hph hh_sc.2.2.2.2.2.1.symm r1
    let u1 := Function.update (Function.update r1 rTmp (2 * r1 pushSide))
      pushSide (4 * r1 pushSide + r1 (wHead i))
    have hu1_z : u1 rZero = 0 := by
      have hz_ne : rZero (p := p) (k := k) ≠ pushSide :=
        Fin.ne_of_val_ne (by simp [rZero_val]; omega)
      simp [u1, hz_ne, (nonScratch_ne_scratch nonScratch_fixed.1).2.2.2.2.2.1, hr1z]
    have hu1_1 : u1 rOne = 1 := by
      have h1_ne : rOne (p := p) (k := k) ≠ pushSide :=
        Fin.ne_of_val_ne (by simp [rOne_val]; omega)
      simp [u1, h1_ne, (nonScratch_ne_scratch nonScratch_fixed.2.1).2.2.2.2.2.1, hr1_1]
    have hu1_pop : u1 popSide = r1 popSide := by
      simp [u1, hpp.symm, ho_sc.2.2.2.2.2.1]
    have hu1_push : u1 pushSide = 4 * r1 pushSide + symCode (g' pos) := by
      simp [u1, hr1_h]
    obtain ⟨u2, st_dm, hst_dm, hrun_dm, hq_dm, hr_dm, hoth_dm⟩ :=
      blockRuns_divMod4_std (p := p) (k := k) popSide
        ho_sc.1 ho_sc.2.1 ho_sc.2.2.2.2.2.2.1 ho_sc.2.2.2.2.2.2.2.1
        ho_sc.2.2.1 ho_sc.2.2.2.1
        (Fin.ne_of_val_ne (by simp [rZero_val]; omega) : popSide ≠ rZero)
        (Fin.ne_of_val_ne (by simp [rOne_val]; omega) : popSide ≠ rOne)
        ho_sc.2.2.2.2.1 u1 hu1_z hu1_1
    have hrun_cp1 := blockRuns_copy (k := regDim p k) popSide rQuo ho_sc.1 u2
    let u3 := Function.update u2 popSide (u2 rQuo)
    have hrun_cp2 := blockRuns_copy (k := regDim p k) (wHead i) rRem hh_sc.2.1 u3
    let r2 := Function.update u3 (wHead i) (u3 rRem)
    have hrun := blockRuns_seq hp1 (blockRuns_seq hrun_dm (blockRuns_seq hrun_cp1 hrun_cp2))
    have hpop_res := workSideOK_pop g' pos dir hdir (r1 popSide) hpoOK
    have hpush_res := workSideOK_push g' pos (-dir)
      (by rcases hdir with rfl | rfl <;> simp) (r1 pushSide) hpuOK
    have hsub_eq : pos - (-dir) = pos + dir := by ring
    rw [hsub_eq] at hpush_res
    have hu2_push : u2 pushSide = u1 pushSide :=
      hoth_dm pushSide hp_sc.1 hp_sc.2.1 hp_sc.2.2.2.2.2.2.1 hp_sc.2.2.2.2.2.2.2.1
        hp_sc.2.2.1 hp_sc.2.2.2.1 hp_sc.2.2.2.2.1
    have hr2_push : r2 pushSide = 4 * r1 pushSide + symCode (g' pos) := by
      simp [r2, u3, hph, hpp, hu2_push, hu1_push]
    have hr2_pop : r2 popSide = r1 popSide / 4 := by
      simp [r2, u3, hoh, hq_dm, hu1_pop]
    have hr2_head : r2 (wHead i) = r1 popSide % 4 := by
      have hne_rem : (rRem (p := p) (k := k)) ≠ popSide := ho_sc.2.1.symm
      simp [r2, u3, hne_rem, hr_dm, hu1_pop]
    have hsym_lt := symCode_lt (g' pos)
    have hbd_dm : st_dm ≤ 2 * divMod2Bound B + 2 := by
      have hsz : (u1 popSide).size ≤ B.size := by rw [hu1_pop]; exact Nat.size_le_size hpoLt.le
      have hmono := divMod2Bound_mono_size hsz
      omega
    refine ⟨r2, 7 + (st_dm + (2 + 2)), by omega, hrun,
      by rw [hr2_head, hpop_res.1], by rw [hr2_push]; exact hpush_res,
      by rw [hr2_pop]; exact hpop_res.2, by omega, by omega, fun j hj hjp1 hjp2 hjh => ?_⟩
    have hj_sc := nonScratch_ne_scratch hj
    have hu2_j := hoth_dm j hj_sc.1 hj_sc.2.1 hj_sc.2.2.2.2.2.2.1 hj_sc.2.2.2.2.2.2.2.1
      hj_sc.2.2.1 hj_sc.2.2.2.1 hj_sc.2.2.2.2.1
    simp [r2, u3, u1, hjh, hjp2, hjp1, hj_sc.2.2.2.2.2.1, hu2_j]
  cases hmv : act.2 with
  | zero =>
    have hseq : BlockRuns (bWorkOne (p := p) (k := k) i act) r r1 (st1 + 0) := by
      dsimp only [bWorkOne]; rw [hmv]; exact blockRuns_seq hrunW (blockRuns_empty r1)
    refine ⟨r1, st1 + 0, by omega, hseq, ?_, ?_, ?_,
      by omega, by omega, fun j hj _ hnh _ => hr1_oth j hj hnh⟩
    · simpa using hr1_h
    · simpa using hr1_l
    · simpa using hr1_r
  | pos =>
    obtain ⟨r2, st2, hst2, hrunM, hr2_h, hr2_l, hr2_r, hr2_bl, hr2_br, hr2_oth⟩ :=
      hShift (wLeft i) (wRight i) 1 (Or.inl rfl)
        (by rw [wLeft_val]; omega) (by rw [wRight_val]; omega)
        (Fin.ne_of_val_ne (by simp [wLeft_val, wRight_val]))
        (Fin.ne_of_val_ne (by simp [wLeft_val, wHead_val]))
        (Fin.ne_of_val_ne (by simp [wRight_val, wHead_val]))
        hr1_l hr1_r hr1_bl hr1_br
    have hseq : BlockRuns (bWorkOne (p := p) (k := k) i act) r r2 (st1 + st2) := by
      dsimp only [bWorkOne]; rw [hmv]; exact blockRuns_seq hrunW hrunM
    refine ⟨r2, st1 + st2, by omega, hseq, ?_, ?_, ?_, hr2_bl, hr2_br,
      fun j hj hjl hjh hjr => (hr2_oth j hj hjl hjr hjh).trans (hr1_oth j hj hjh)⟩
    · simpa [pos', hmv] using hr2_h
    · simpa [pos', hmv] using hr2_l
    · simpa [pos', hmv] using hr2_r
  | neg =>
    obtain ⟨r2, st2, hst2, hrunM, hr2_h, hr2_r, hr2_l, hr2_br, hr2_bl, hr2_oth⟩ :=
      hShift (wRight i) (wLeft i) (-1) (Or.inr rfl)
        (by rw [wRight_val]; omega) (by rw [wLeft_val]; omega)
        (Fin.ne_of_val_ne (by simp [wRight_val, wLeft_val]))
        (Fin.ne_of_val_ne (by simp [wRight_val, wHead_val]))
        (Fin.ne_of_val_ne (by simp [wLeft_val, wHead_val]))
        hr1_r hr1_l hr1_br hr1_bl
    have hseq : BlockRuns (bWorkOne (p := p) (k := k) i act) r r2 (st1 + st2) := by
      dsimp only [bWorkOne]; rw [hmv]; exact blockRuns_seq hrunW hrunM
    refine ⟨r2, st1 + st2, by omega, hseq, ?_, ?_, ?_, hr2_bl, hr2_br,
      fun j hj hjl hjh hjr => (hr2_oth j hj hjr hjl hjh).trans (hr1_oth j hj hjh)⟩
    · simpa [pos', hmv] using hr2_h
    · simpa [pos', hmv] using hr2_l
    · simpa [pos', hmv] using hr2_r

/-- Simulation correctness and step bound for `bWorkAll`. -/
theorem blockRuns_workAll {p k : ℕ} {State : Type*} {input : List Bool}
    (act : Action k Bool State) (cfg : Cfg k Bool State input) {B : ℕ} (hBpos : 1 ≤ B)
    (l : List (Fin k)) (hnodup : l.Nodup)
    (r : Fin (regDim p k + 1) → ℕ)
    (hz : r rZero = 0) (h1 : r rOne = 1)
    (hhead : ∀ i ∈ l, r (wHead i) = symCode (cfg.workTapeSymbols i))
    (hleft : ∀ i ∈ l, WorkSideOK (cfg.workTapes i) (cfg.workTapePos i) (-1) (r (wLeft i)))
    (hright : ∀ i ∈ l, WorkSideOK (cfg.workTapes i) (cfg.workTapePos i) 1 (r (wRight i)))
    (hbd : ∀ i ∈ l, r (wLeft i) < B ∧ r (wRight i) < B) :
    ∃ r_end st, st ≤ l.length * (2 * divMod2Bound B + 16) ∧
      BlockRuns (bWorkAll (p := p) (k := k) act.workTapes l) r r_end st ∧
      (∀ i ∈ l,
        r_end (wHead i) = symCode ((act.apply cfg).workTapeSymbols i) ∧
        WorkSideOK ((act.apply cfg).workTapes i) ((act.apply cfg).workTapePos i) (-1)
          (r_end (wLeft i)) ∧
        WorkSideOK ((act.apply cfg).workTapes i) ((act.apply cfg).workTapePos i) 1
          (r_end (wRight i)) ∧
        r_end (wLeft i) < 4 * B ∧ r_end (wRight i) < 4 * B) ∧
      (∀ j : Fin (regDim p k + 1), NonScratch (p := p) (k := k) j →
        (∀ i ∈ l, j ≠ wLeft i ∧ j ≠ wHead i ∧ j ≠ wRight i) → r_end j = r j) := by
  induction l generalizing r with
  | nil =>
    refine ⟨r, 0, Nat.zero_le _, blockRuns_empty r, fun _ hi => by simp at hi, fun _ _ _ => rfl⟩
  | cons i rest ih =>
    simp only [List.nodup_cons] at hnodup
    obtain ⟨r₁, st₁, hst₁, hrun₁, hh₁, hl₁, hr₁, hbl₁, hbr₁, hoth₁⟩ :=
      blockRuns_workOne (p := p) i (act.workTapes i) (cfg.workTapes i) (cfg.workTapePos i) hBpos r
        hz h1 (hhead i (by simp)) (hleft i (by simp)) (hright i (by simp))
        (hbd i (by simp)).1 (hbd i (by simp)).2
    have hdisj : ∀ j ∈ rest,
        wLeft (p := p) i ≠ wLeft j ∧ wLeft (p := p) i ≠ wHead j ∧ wLeft (p := p) i ≠ wRight j ∧
        wHead (p := p) i ≠ wLeft j ∧ wHead (p := p) i ≠ wHead j ∧ wHead (p := p) i ≠ wRight j ∧
        wRight (p := p) i ≠ wLeft j ∧ wRight (p := p) i ≠ wHead j ∧ wRight (p :=
          p) i ≠ wRight j := by
      intro j hj
      have hne : j.val ≠ i.val := fun h => hnodup.1 (Fin.ext h ▸ hj)
      refine ⟨Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_,
        Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_,
        Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_⟩ <;>
        (simp [wLeft_val, wHead_val, wRight_val]; omega)
    have h_pres_rest : ∀ j ∈ rest,
        r₁ (wHead j) = r (wHead j) ∧ r₁ (wLeft j) = r (wLeft j) ∧ r₁ (wRight j) = r (wRight j) := by
      intro j hj
      have hd := hdisj j hj
      exact ⟨hoth₁ _ (nonScratch_work j).2.1 hd.2.1.symm hd.2.2.2.2.1.symm hd.2.2.2.2.2.2.2.1.symm,
        hoth₁ _ (nonScratch_work j).1 hd.1.symm hd.2.2.2.1.symm hd.2.2.2.2.2.2.1.symm,
        hoth₁ _ (nonScratch_work j).2.2 hd.2.2.1.symm hd.2.2.2.2.2.1.symm hd.2.2.2.2.2.2.2.2.symm⟩
    have hr₁z : r₁ rZero = 0 :=
      (hoth₁ _ nonScratch_fixed.1 (Fin.ne_of_val_ne (by simp [rZero_val, wLeft_val]; omega))
        (Fin.ne_of_val_ne (by simp [rZero_val, wHead_val]; omega))
        (Fin.ne_of_val_ne (by simp [rZero_val, wRight_val]; omega))).trans hz
    have hr₁1 : r₁ rOne = 1 :=
      (hoth₁ _ nonScratch_fixed.2.1 (Fin.ne_of_val_ne (by simp [rOne_val, wLeft_val]; omega))
        (Fin.ne_of_val_ne (by simp [rOne_val, wHead_val]; omega))
        (Fin.ne_of_val_ne (by simp [rOne_val, wRight_val]; omega))).trans h1
    obtain ⟨r₂, st₂, hst₂, hrun₂, hres₂, hoth₂⟩ :=
      ih hnodup.2 r₁ hr₁z hr₁1
        (fun j hj => (h_pres_rest j hj).1.trans (hhead j (by simp [hj])))
        (fun j hj => (h_pres_rest j hj).2.1 ▸ hleft j (by simp [hj]))
        (fun j hj => (h_pres_rest j hj).2.2 ▸ hright j (by simp [hj]))
        (fun j hj => ⟨(h_pres_rest j hj).2.1 ▸ (hbd j (by simp [hj])).1,
          (h_pres_rest j hj).2.2 ▸ (hbd j (by simp [hj])).2⟩)
    have h_pres_i : r₂ (wLeft i) = r₁ (wLeft i) ∧ r₂ (wHead i) = r₁ (wHead i) ∧
        r₂ (wRight i) = r₁ (wRight i) := by
      refine ⟨hoth₂ _ (nonScratch_work i).1 fun j hj => ?_,
        hoth₂ _ (nonScratch_work i).2.1 fun j hj => ?_,
        hoth₂ _ (nonScratch_work i).2.2 fun j hj => ?_⟩
      · exact ⟨(hdisj j hj).1, (hdisj j hj).2.1, (hdisj j hj).2.2.1⟩
      · exact ⟨(hdisj j hj).2.2.2.1, (hdisj j hj).2.2.2.2.1, (hdisj j hj).2.2.2.2.2.1⟩
      · exact ⟨(hdisj j hj).2.2.2.2.2.2.1, (hdisj j hj).2.2.2.2.2.2.2.1,
          (hdisj j hj).2.2.2.2.2.2.2.2⟩
    refine ⟨r₂, st₁ + st₂, by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
      blockRuns_seq hrun₁ hrun₂, fun m hm => ?_, fun j hj hnot => ?_⟩
    · rcases List.mem_cons.mp hm with rfl | hm
      · have hact_eq : (act.apply cfg).workTapes m =
            match (act.workTapes m).1 with
            | none => cfg.workTapes m
            | some s => Function.update (cfg.workTapes m) (cfg.workTapePos m) s := by
          cases hwm : (act.workTapes m).1 <;> simp [Action.apply, hwm]
        have hpos_eq : (act.apply cfg).workTapePos m = cfg.workTapePos m + (act.workTapes m).2 :=
          rfl
        have hsym_eq : (act.apply cfg).workTapeSymbols m =
            (act.apply cfg).workTapes m ((act.apply cfg).workTapePos m) := rfl
        rw [hsym_eq, hact_eq, hpos_eq, h_pres_i.2.1, h_pres_i.1, h_pres_i.2.2]
        exact ⟨hh₁, hl₁, hr₁, hbl₁, hbr₁⟩
      · exact hres₂ m hm
    · exact (hoth₂ j hj fun m hm => hnot m (by simp [hm])).trans
        (hoth₁ j hj (hnot i (by simp)).1 (hnot i (by simp)).2.1 (hnot i (by simp)).2.2)

end TMWorkInternal

end Papers.lipics_mfcs_2019_23
