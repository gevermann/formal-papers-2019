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
public import Papers.lipics_mfcs_2019_23.TMWorkRM
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Simulation of Multi-Tape Turing Machines by Register Machines

This module compiles any deterministic binary multi-tape Turing machine running in polynomial
time on `encPi encNat` into a polynomial-time register machine (`RMComputableInPolyTime`),
proving `rmComputableInPolyTime_of_computableInPolyTime` for Theorem 38 of Bournez–Durand
(MFCS 2019).
-/

public section

namespace Papers.lipics_mfcs_2019_23

open Turing Turing.MultiTapeTM

section CompilerInternal

/-! ### Transition Decision Tree (`bSwitch`, `compileWorkTree`) -/

private def bSwitch {K : ℕ} (reg rZero rOne t1 t2 : Fin (K + 1)) :
    List (ℕ × RMProgram K) → RMProgram K
  | [] => []
  | (c, B) :: rest =>
    bIfEqConst reg rZero rOne t1 t2 c B (bSwitch reg rZero rOne t1 t2 rest)

private theorem blockWF_switch {K : ℕ} (reg rZero rOne t1 t2 : Fin (K + 1))
    (cases : List (ℕ × RMProgram K)) (hwf : ∀ x ∈ cases, BlockWF x.2) :
    BlockWF (bSwitch reg rZero rOne t1 t2 cases) := by
  induction cases with
  | nil => intro _ hx; simp [bSwitch] at hx
  | cons a rest ih =>
    exact blockWF_ifEqConst reg rZero rOne t1 t2 a.1 (hwf a (by simp))
      (ih fun x hx => hwf x (by simp [hx]))

private def switchCost {K : ℕ} : List (ℕ × RMProgram K) → ℕ
  | [] => 0
  | (c, _) :: rest => (2 + (1 + c) + (1 + ((1 + c) + (1 + 1)))) + 2 + switchCost rest

private theorem blockRuns_switch {p k : ℕ} (reg : Fin (regDim p k + 1))
    (hreg_ns : NonScratch (p := p) (k := k) reg)
    (cases : List (ℕ × RMProgram (regDim p k)))
    (hnodup : (cases.map Prod.fst).Nodup)
    (hwf : ∀ x ∈ cases, BlockWF x.2)
    (c : ℕ) (B : RMProgram (regDim p k)) (hmem : (c, B) ∈ cases)
    {M : ℕ} {Pred : (Fin (regDim p k + 1) → ℕ) → Prop}
    {r : Fin (regDim p k + 1) → ℕ}
    (hB : ∀ s, AgreeCore (p := p) (k := k) r s →
      ∃ r_end st, st ≤ M ∧ BlockRuns B s r_end st ∧ Pred r_end ∧ r_end rZero = 0)
    (hz : r rZero = 0) (h1 : r rOne = 1) (heq : r reg = c) :
    ∃ r_end st, st ≤ switchCost cases + M ∧
      BlockRuns (bSwitch reg rZero rOne rCmp rTmp cases) r r_end st ∧
      Pred r_end ∧ r_end rZero = 0 := by
  induction cases generalizing r with
  | nil => simp at hmem
  | cons a rest ih =>
    rcases a with ⟨c', B'⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    have hrCmp_ne : (rCmp (p := p) (k := k)) ≠ rTmp :=
      Fin.ne_of_val_ne (by simp [rCmp_val, rTmp_val])
    have hreg_nc : rCmp ≠ reg := (nonScratch_ne_scratch hreg_ns).2.2.2.2.1.symm
    have hreg_nt : rTmp ≠ reg := (nonScratch_ne_scratch hreg_ns).2.2.2.2.2.1.symm
    have ho_nc : (rCmp (p := p) (k := k)) ≠ rOne :=
      (nonScratch_ne_scratch nonScratch_fixed.2.1).2.2.2.2.1.symm
    have ho_nt : (rTmp (p := p) (k := k)) ≠ rOne :=
      (nonScratch_ne_scratch nonScratch_fixed.2.1).2.2.2.2.2.1.symm
    let s' := Function.update (Function.update r rTmp (c' - r reg))
      rCmp ((r reg - c') + (c' - r reg))
    have hs'_agree : AgreeCore (p := p) (k := k) r s' := by
      intro j hj
      have hns := nonScratch_ne_scratch hj
      simp [s', hns.2.2.2.2.1, hns.2.2.2.2.2.1]
    by_cases hcc : c' = c
    · subst hcc
      have hBeq : B' = B := by
        rcases List.mem_cons.mp hmem with h | h
        · exact (Prod.ext_iff.mp h).2.symm
        · exact absurd ⟨(c', B), h, rfl⟩ hnodup.1
      subst hBeq
      obtain ⟨r_end, st, hst, hrunB, hPred, hzEnd⟩ := hB s' hs'_agree
      have hrun := blockRuns_ifEqConst_true (k := regDim p k) reg rZero rOne rCmp rTmp c'
        hrCmp_ne hreg_nc hreg_nt ho_nc ho_nt h1 heq
        (blockWF_switch reg rZero rOne rCmp rTmp rest fun x hx => hwf x (by simp [hx])) hrunB
      refine ⟨r_end, _, ?_, hrun, hPred, hzEnd⟩
      simp only [switchCost]; omega
    · have hmem_rest : (c, B) ∈ rest := by
        rcases List.mem_cons.mp hmem with h | h
        · exact (hcc (congrArg Prod.fst h).symm).elim
        · exact h
      have hs'_z : s' rZero = 0 := (hs'_agree _ nonScratch_fixed.1).trans hz
      have hs'_1 : s' rOne = 1 := (hs'_agree _ nonScratch_fixed.2.1).trans h1
      have hs'_reg : s' reg = c := (hs'_agree _ hreg_ns).trans heq
      have hB' : ∀ s, AgreeCore (p := p) (k := k) s' s →
          ∃ r_end st, st ≤ M ∧ BlockRuns B s r_end st ∧ Pred r_end ∧ r_end rZero = 0 :=
        fun s hs => hB s (agreeCore_trans hs'_agree hs)
      obtain ⟨r_end, st_r, hst_r, hrunR, hPred, hzEnd⟩ :=
        ih hnodup.2 (fun x hx => hwf x (by simp [hx])) hmem_rest hB' hs'_z hs'_1 hs'_reg
      have hrun := blockRuns_ifEqConst_false (k := regDim p k) reg rZero rOne rCmp rTmp c'
        hrCmp_ne hreg_nc hreg_nt ho_nc ho_nt h1 (by rw [heq]; exact Ne.symm hcc)
        (hwf (c', B') (by simp)) hrunR hzEnd
      refine ⟨r_end, _, ?_, hrun, hPred, hzEnd⟩
      simp only [switchCost]; omega

private def compileWorkTree {p k : ℕ}
    (leaf : ∀ n, (Fin n → Option Bool) → RMProgram (regDim p k)) :
    ∀ n : ℕ, (Fin n → Fin (regDim p k + 1)) → RMProgram (regDim p k)
  | 0, _ => leaf 0 Fin.elim0
  | n + 1, fHead =>
    bSwitch (fHead (Fin.last n)) rZero rOne rCmp rTmp
      [ (0, compileWorkTree (fun m w => leaf (m + 1) (Fin.snoc w none)) n (Fin.init fHead)),
        (1, compileWorkTree (fun m w => leaf (m + 1) (Fin.snoc w (some false)))
          n (Fin.init fHead)),
        (2, compileWorkTree (fun m w => leaf (m + 1) (Fin.snoc w (some true)))
          n (Fin.init fHead)) ]

private theorem blockWF_compileWorkTree {p k : ℕ} :
    ∀ (n : ℕ) (leaf : ∀ m, (Fin m → Option Bool) → RMProgram (regDim p k))
      (fHead : Fin n → Fin (regDim p k + 1)),
      (∀ w, BlockWF (leaf n w)) →
      BlockWF (compileWorkTree leaf n fHead) := by
  intro n
  induction n with
  | zero => intro leaf _ hwf; exact hwf Fin.elim0
  | succ n ih =>
    intro leaf fHead hwf
    refine blockWF_switch _ _ _ _ _ _ ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ih _ (Fin.init fHead) fun w => hwf (Fin.snoc w none)
    · exact ih _ (Fin.init fHead) fun w => hwf (Fin.snoc w (some false))
    · exact ih _ (Fin.init fHead) fun w => hwf (Fin.snoc w (some true))

private theorem blockRuns_compileWorkTree {p k : ℕ} :
    ∀ (n : ℕ) (leaf : ∀ m, (Fin m → Option Bool) → RMProgram (regDim p k))
      (fHead : Fin n → Fin (regDim p k + 1)),
      (∀ i, NonScratch (p := p) (k := k) (fHead i)) →
      (∀ w, BlockWF (leaf n w)) →
      ∀ (w : Fin n → Option Bool)
        {M : ℕ} {Pred : (Fin (regDim p k + 1) → ℕ) → Prop}
        {r : Fin (regDim p k + 1) → ℕ},
        r rZero = 0 → r rOne = 1 →
        (∀ i, r (fHead i) = symCode (w i)) →
        (∀ s, AgreeCore (p := p) (k := k) r s →
          ∃ r_end st, st ≤ M ∧ BlockRuns (leaf n w) s r_end st ∧ Pred r_end ∧ r_end rZero = 0) →
      ∃ r_end st, st ≤ n * 35 + M ∧
        BlockRuns (compileWorkTree leaf n fHead) r r_end st ∧ Pred r_end ∧ r_end rZero = 0 := by
  intro n
  induction n with
  | zero =>
    intro leaf _ _ _ w M Pred r _ _ _ hleaf
    have hweq : w = Fin.elim0 := Subsingleton.elim _ _
    subst hweq
    obtain ⟨r_end, st, hst, hrun, hPred, hzEnd⟩ := hleaf r (agreeCore_refl r)
    exact ⟨r_end, st, by omega, hrun, hPred, hzEnd⟩
  | succ n ih =>
    intro leaf fHead hns hwf w M Pred r hz h1 hmatch hleaf
    let c0 := compileWorkTree (fun m v => leaf (m + 1) (Fin.snoc v none)) n (Fin.init fHead)
    let c1 :=
      compileWorkTree (fun m v => leaf (m + 1) (Fin.snoc v (some false))) n (Fin.init fHead)
    let c2 :=
      compileWorkTree (fun m v => leaf (m + 1) (Fin.snoc v (some true))) n (Fin.init fHead)
    have hnodup : ([(0, c0), (1, c1), (2, c2)].map Prod.fst).Nodup := by simp
    have hwf_cases : ∀ x ∈ [(0, c0), (1, c1), (2, c2)], BlockWF x.2 := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact blockWF_compileWorkTree n _ (Fin.init fHead) fun v => hwf (Fin.snoc v none)
      · exact blockWF_compileWorkTree n _ (Fin.init fHead) fun v => hwf (Fin.snoc v (some false))
      · exact blockWF_compileWorkTree n _ (Fin.init fHead) fun v => hwf (Fin.snoc v (some true))
    have hsc : switchCost [(0, c0), (1, c1), (2, c2)] ≤ 35 := by simp [switchCost]
    have hcall : ∀ (lastVal : Option Bool) (cLast : ℕ) (Bsub : RMProgram (regDim p k)),
        symCode lastVal = cLast → w (Fin.last n) = lastVal →
        Bsub = compileWorkTree (fun m v => leaf (m + 1) (Fin.snoc v lastVal)) n
          (Fin.init fHead) →
        (cLast, Bsub) ∈ [(0, c0), (1, c1), (2, c2)] →
        ∃ r_end st, st ≤ (n + 1) * 35 + M ∧
          BlockRuns (compileWorkTree leaf (n + 1) fHead) r r_end st ∧ Pred r_end ∧
            r_end rZero = 0 := by
      intro lastVal cLast Bsub hsym hlast hBeq hmem
      have hreg : r (fHead (Fin.last n)) = cLast := by rw [hmatch, hlast, hsym]
      have hB : ∀ s, AgreeCore (p := p) (k := k) r s →
          ∃ r_end st, st ≤ n * 35 + M ∧
            BlockRuns Bsub s r_end st ∧ Pred r_end ∧ r_end rZero = 0 := by
        intro s hs
        rw [hBeq]
        refine ih (fun m v => leaf (m + 1) (Fin.snoc v lastVal)) (Fin.init fHead)
          (fun i => hns (Fin.castSucc i)) (fun v => hwf (Fin.snoc v lastVal)) (Fin.init w)
          ((hs _ nonScratch_fixed.1).trans hz) ((hs _ nonScratch_fixed.2.1).trans h1)
          (fun i => (hs _ (hns (Fin.castSucc i))).trans (hmatch (Fin.castSucc i))) ?_
        intro s' hs'
        have hsnoc : Fin.snoc (Fin.init w) lastVal = w := by
          rw [← hlast]; exact Fin.snoc_init_self w
        rw [hsnoc]
        exact hleaf s' (agreeCore_trans hs hs')
      obtain ⟨r_end, st, hst, hrun, hPred, hzEnd⟩ :=
        blockRuns_switch (fHead (Fin.last n)) (hns (Fin.last n)) [(0, c0), (1, c1), (2, c2)]
          hnodup hwf_cases cLast Bsub hmem hB hz h1 hreg
      exact ⟨r_end, st, by rw [Nat.succ_mul]; omega, hrun, hPred, hzEnd⟩
    cases hlast : w (Fin.last n) with
    | none => exact hcall none 0 c0 rfl hlast rfl (by simp)
    | some b => cases b with
      | false => exact hcall (some false) 1 c1 rfl hlast rfl (by simp)
      | true => exact hcall (some true) 2 c2 rfl hlast rfl (by simp)

/-! ### Compiled Single-Action Execution (`bCompileAction`) -/

private def bInputMove {p k : ℕ} : SignType → RMProgram (regDim p k)
  | .zero => []
  | .pos =>
    blockSeq (bDivMod4 rInRight rQuo rRem rQ1 rR1 rPow rHalf rZero rOne rCmp)
      (bIfEqConst rRem rZero rOne rCmp rTmp 3 []
        (blockSeq (bMul4PushReg rInLeft rTmp rInHead)
          (blockSeq (bCopy rInRight rQuo) (bCopy rInHead rRem))))
  | .neg =>
    blockSeq (bDivMod4 rInLeft rQuo rRem rQ1 rR1 rPow rHalf rZero rOne rCmp)
      (bIfEqConst rRem rZero rOne rCmp rTmp 3 []
        (blockSeq (bMul4PushReg rInRight rTmp rInHead)
          (blockSeq (bCopy rInLeft rQuo) (bCopy rInHead rRem))))

private def bOutputStep {p k : ℕ} : Option Bool → RMProgram (regDim p k)
  | none => []
  | some false => bMul2 rOutPow rTmp
  | some true => blockSeq (bAdd rOut rOutPow) (bMul2 rOutPow rTmp)

private def bStateStep {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) :
    Option State → RMProgram (regDim p k)
  | none => bSetZero rState
  | some q' => bSetConst rState rOne ((e q').val + 1)

private def bCompileAction {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State))
    (act : Action k Bool State) : RMProgram (regDim p k) :=
  blockSeq (bWorkAll act.workTapes (List.finRange k))
    (blockSeq (bInputMove act.inputTape)
      (blockSeq (bOutputStep act.output) (bStateStep e act.state)))

private theorem blockWF_compileAction {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) (act : Action k Bool State) :
    BlockWF (bCompileAction (p := p) (k := k) e act) := by
  refine blockWF_seq (blockWF_workAll _ _)
    (blockWF_seq ?_ (blockWF_seq ?_ ?_))
  · cases act.inputTape with
    | zero => intro _ hx; simp [bInputMove] at hx
    | pos =>
      exact blockWF_seq (blockWF_divMod4 _ _ _ _ _ _ _ _ _ _)
        (blockWF_ifEqConst _ _ _ _ _ _ (fun _ hx => by simp at hx)
          (blockWF_seq (blockWF_mul4PushReg _ _ _)
            (blockWF_seq (blockWF_copy _ _) (blockWF_copy _ _))))
    | neg =>
      exact blockWF_seq (blockWF_divMod4 _ _ _ _ _ _ _ _ _ _)
        (blockWF_ifEqConst _ _ _ _ _ _ (fun _ hx => by simp at hx)
          (blockWF_seq (blockWF_mul4PushReg _ _ _)
            (blockWF_seq (blockWF_copy _ _) (blockWF_copy _ _))))
  · cases act.output with
    | none => intro _ hx; simp [bOutputStep] at hx
    | some b => cases b with
      | false => exact blockWF_mul2 _ _
      | true => exact blockWF_seq (blockWF_add _ _) (blockWF_mul2 _ _)
  · cases act.state with
    | none => exact blockWF_setZero _
    | some _ => exact blockWF_setConst _ _ _

private theorem blockRuns_inputMove {p : ℕ} {k : ℕ} {input : List Bool}
    (pos : Fin (input.length + 2)) (m : SignType)
    (r : Fin (regDim p k + 1) → ℕ)
    (hz : r rZero = 0) (h1 : r rOne = 1)
    (hh : r rInHead = symCode (inSymAt input pos.val))
    (hl : r rInLeft = evalSentStack4 (inLeftList input pos.val))
    (hr : r rInRight = evalSentStack4 (inRightList input pos.val)) :
    let pos' := moveInputPos pos m
    ∃ r_end st, st ≤ 2 * divMod2Bound (4 ^ (input.length + 2)) + 40 ∧
      BlockRuns (bInputMove (p := p) (k := k) m) r r_end st ∧
      r_end rInHead = symCode (inSymAt input pos'.val) ∧
      r_end rInLeft = evalSentStack4 (inLeftList input pos'.val) ∧
      r_end rInRight = evalSentStack4 (inRightList input pos'.val) ∧
      (∀ j : Fin (regDim p k + 1), NonScratch (p := p) (k := k) j →
        j ≠ rInLeft → j ≠ rInHead → j ≠ rInRight → r_end j = r j) := by
  have hne_rem_c : rRem (p := p) (k := k) ≠ rCmp :=
    Fin.ne_of_val_ne (by simp [rRem_val, rCmp_val])
  have hne_rem_t : rRem (p := p) (k := k) ≠ rTmp :=
    Fin.ne_of_val_ne (by simp [rRem_val, rTmp_val])
  have hne_rem_1 : rRem (p := p) (k := k) ≠ rOne :=
    Fin.ne_of_val_ne (by simp [rRem_val, rOne_val])
  have hne_ct : rCmp (p := p) (k := k) ≠ rTmp :=
    Fin.ne_of_val_ne (by simp [rCmp_val, rTmp_val])
  have hne_c1 : rCmp (p := p) (k := k) ≠ rOne :=
    Fin.ne_of_val_ne (by simp [rCmp_val, rOne_val])
  have hne_t1 : rTmp (p := p) (k := k) ≠ rOne :=
    Fin.ne_of_val_ne (by simp [rTmp_val, rOne_val])
  have hil_ns := nonScratch_ne_scratch (nonScratch_fixed (p := p) (k := k)).2.2.2.2.2.1
  have hih_ns := nonScratch_ne_scratch (nonScratch_fixed (p := p) (k := k)).2.2.2.2.2.2.1
  have hir_ns := nonScratch_ne_scratch (nonScratch_fixed (p := p) (k := k)).2.2.2.2.2.2.2
  have hil_ih : (rInLeft (p := p) (k := k)) ≠ rInHead :=
    Fin.ne_of_val_ne (by simp [rInLeft_val, rInHead_val])
  have hil_ir : (rInLeft (p := p) (k := k)) ≠ rInRight :=
    Fin.ne_of_val_ne (by simp [rInLeft_val, rInRight_val])
  have hir_ih : (rInRight (p := p) (k := k)) ≠ rInHead :=
    Fin.ne_of_val_ne (by simp [rInRight_val, rInHead_val])
  cases hm : m with
  | zero =>
    refine ⟨r, 0, by omega, blockRuns_empty r, ?_, ?_, ?_, fun _ _ _ _ _ => rfl⟩ <;>
      simp [moveInputPos_zero, hh, hl, hr]
  | pos =>
    obtain ⟨u1, st1, hst1, hrun1, hq1, hr1, hoth1⟩ :=
      blockRuns_divMod4_std (p := p) (k := k) rInRight
        hir_ns.1 hir_ns.2.1 hir_ns.2.2.2.2.2.2.1 hir_ns.2.2.2.2.2.2.2.1
        hir_ns.2.2.1 hir_ns.2.2.2.1 (Fin.ne_of_val_ne (by simp [rInRight_val, rZero_val]))
        (Fin.ne_of_val_ne (by simp [rInRight_val, rOne_val])) hir_ns.2.2.2.2.1 r hz h1
    have hu1_1 : u1 rOne = 1 :=
      (hoth1 rOne (Fin.ne_of_val_ne (by simp [rOne_val,
        rQuo_val])) (Fin.ne_of_val_ne (by simp [rOne_val,
        rRem_val]))
        (Fin.ne_of_val_ne (by simp [rOne_val, rQ1_val])) (Fin.ne_of_val_ne (by simp [rOne_val,
          rR1_val]))
        (Fin.ne_of_val_ne (by simp [rOne_val, rPow_val])) (Fin.ne_of_val_ne (by simp [rOne_val,
          rHalf_val]))
        (Fin.ne_of_val_ne (by simp [rOne_val, rCmp_val]))).trans h1
    have hu1_bd : st1 ≤ 2 * divMod2Bound (4 ^ (input.length + 2)) + 2 := by
      have := divMod2Bound_mono_size
        (Nat.size_le_size (hr ▸ (evalSentStack4_inRight_lt input (pos := pos)).le))
      omega
    have hwf_else : BlockWF (blockSeq (bMul4PushReg (k := regDim p k) rInLeft rTmp rInHead)
        (blockSeq (bCopy rInRight rQuo) (bCopy rInHead rRem))) :=
      blockWF_seq (blockWF_mul4PushReg _ _ _) (blockWF_seq (blockWF_copy _ _) (blockWF_copy _ _))
    have hu1_rem : u1 rRem = evalSentStack4 (inRightList input pos.val) % 4 := by rw [hr1, hr]
    by_cases hbound : pos.val = input.length + 1
    · have hp_pos : moveInputPos pos .pos = pos := by
        have hpeq : pos = ⟨input.length + 1, by omega⟩ := Fin.ext hbound
        calc moveInputPos pos .pos
            = moveInputPos ⟨input.length + 1, by omega⟩ .pos := by rw [hpeq]
          _ = ⟨input.length + 1, by omega⟩ := moveInputPos_rightBoundary
          _ = pos := hpeq.symm
      have hrem3 : u1 rRem = 3 := by rw [hu1_rem, (inRightList_eq_nil_iff input pos).mpr hbound]
      let u2 := Function.update (Function.update u1 rTmp (3 - u1 rRem)) rCmp
        ((u1 rRem - 3) + (3 - u1 rRem))
      have hrun_if := blockRuns_ifEqConst_true (k := regDim p k) rRem rZero rOne rCmp rTmp 3
        hne_ct hne_rem_c.symm hne_rem_t.symm hne_c1 hne_t1 hu1_1 hrem3 hwf_else
        (blockRuns_empty u2)
      refine ⟨u2, st1 + (2 + (1 + 3) + (1 + ((1 + 3) + (1 + 1))) + (1 + 0)), by omega,
        blockRuns_seq hrun1 hrun_if, ?_, ?_, ?_, fun j hj _ _ _ => ?_⟩
      all_goals
        have hu1_ns : ∀ j : Fin (regDim p k + 1), NonScratch (p := p) (k := k) j → u1 j = r j := by
          intro j hj
          have hs := nonScratch_ne_scratch hj
          exact hoth1 j hs.1 hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.1 hs.2.2.2.1
            hs.2.2.2.2.1
      · rw [hp_pos]
        simp [u2, hih_ns.2.2.2.2.1, hih_ns.2.2.2.2.2.1,
          hu1_ns _ nonScratch_fixed.2.2.2.2.2.2.1, hh]
      · rw [hp_pos]
        simp [u2, hil_ns.2.2.2.2.1, hil_ns.2.2.2.2.2.1,
          hu1_ns _ nonScratch_fixed.2.2.2.2.2.1, hl]
      · rw [hp_pos]
        simp [u2, hir_ns.2.2.2.2.1, hir_ns.2.2.2.2.2.1,
          hu1_ns _ nonScratch_fixed.2.2.2.2.2.2.2, hr]
      · have hs := nonScratch_ne_scratch hj
        simp [u2, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hu1_ns j hj]
    · have hp_pos : (moveInputPos pos .pos).val = pos.val + 1 := by
        rw [moveInputPos_pos_of_ne_right pos hbound]
      have hne3 : u1 rRem ≠ 3 := by
        rw [hu1_rem]; intro hc; exact hbound ((inRightList_eq_nil_iff input pos).mp hc)
      let u2 := Function.update (Function.update u1 rTmp (3 - u1 rRem)) rCmp
        ((u1 rRem - 3) + (3 - u1 rRem))
      have hpush := blockRuns_mul4PushReg (k := regDim p k) rInLeft rTmp rInHead
        hil_ns.2.2.2.2.2.1 hil_ih hih_ns.2.2.2.2.2.1.symm u2
      let u3 := Function.update (Function.update u2 rTmp (2 * u2 rInLeft))
        rInLeft (4 * u2 rInLeft + u2 rInHead)
      have hcp1 := blockRuns_copy (k := regDim p k) rInRight rQuo hir_ns.1 u3
      let u4 := Function.update u3 rInRight (u3 rQuo)
      have hcp2 := blockRuns_copy (k := regDim p k) rInHead rRem hih_ns.2.1 u4
      let u5 := Function.update u4 rInHead (u4 rRem)
      have hbody := blockRuns_seq hpush (blockRuns_seq hcp1 hcp2)
      have hz_u5 : u5 rZero = 0 := by
        have hz_ns := nonScratch_ne_scratch (nonScratch_fixed (p := p) (k := k)).1
        have hz_u1 : u1 rZero = r rZero := hoth1 _ hz_ns.1 hz_ns.2.1 hz_ns.2.2.2.2.2.2.1
          hz_ns.2.2.2.2.2.2.2.1 hz_ns.2.2.1 hz_ns.2.2.2.1 hz_ns.2.2.2.2.1
        have hz_ih : (rZero (p := p) (k := k)) ≠ rInHead :=
          Fin.ne_of_val_ne (by simp [rZero_val, rInHead_val])
        have hz_ir : (rZero (p := p) (k := k)) ≠ rInRight :=
          Fin.ne_of_val_ne (by simp [rZero_val, rInRight_val])
        have hz_il : (rZero (p := p) (k := k)) ≠ rInLeft :=
          Fin.ne_of_val_ne (by simp [rZero_val, rInLeft_val])
        simp only [u5, u4, u3, u2, Function.update_of_ne hz_ih, Function.update_of_ne hz_ir,
          Function.update_of_ne hz_il, Function.update_of_ne hz_ns.2.2.2.2.1,
          Function.update_of_ne hz_ns.2.2.2.2.2.1, hz_u1, hz]
      have hrun_if := blockRuns_ifEqConst_false (k := regDim p k) rRem rZero rOne rCmp rTmp 3
        hne_ct hne_rem_c.symm hne_rem_t.symm hne_c1 hne_t1 hu1_1 hne3
        (@blockWF_empty (regDim p k)) hbody hz_u5
      have hm_eq := inRightList_moveRight input hbound
      have hlt_sym : symCode (inSymAt input (pos.val + 1)) < 4 :=
        Nat.lt_trans (symCode_lt _) (by decide)
      have hdiv_r : evalSentStack4 (inRightList input pos.val) / 4 =
          evalSentStack4 (inRightList input (pos.val + 1)) ∧
          evalSentStack4 (inRightList input pos.val) % 4 =
            symCode (inSymAt input (pos.val + 1)) := by
        rw [hm_eq, evalSentStack4_cons]; omega
      have hu1_ns : ∀ j : Fin (regDim p k + 1), NonScratch (p := p) (k := k) j → u1 j = r j := by
        intro j hj
        have hs := nonScratch_ne_scratch hj
        exact hoth1 j hs.1 hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.1 hs.2.2.2.1
          hs.2.2.2.2.1
      refine ⟨u5, st1 + (2 + (1 + 3) + (1 + ((1 + 3) + (1 + 1))) + (1 + (7 + (2 + 2)) + 1)),
        by omega, blockRuns_seq hrun1 hrun_if, ?_, ?_, ?_, fun j hj hjl hjh hjr => ?_⟩
      · rw [hp_pos]
        simp only [u5, Function.update_self, u4, Function.update_of_ne hir_ns.2.1.symm,
          u3, Function.update_of_ne hil_ns.2.1.symm,
          u2, Function.update_of_ne hne_rem_c, Function.update_of_ne hne_rem_t,
          hr1, hr, hdiv_r.2]
      · rw [hp_pos]
        simp only [u5, Function.update_of_ne hil_ih, u4, Function.update_of_ne hil_ir,
          u3, Function.update_self, u2, Function.update_of_ne hil_ns.2.2.2.2.1,
          Function.update_of_ne hil_ns.2.2.2.2.2.1, Function.update_of_ne hih_ns.2.2.2.2.1,
          Function.update_of_ne hih_ns.2.2.2.2.2.1,
          hu1_ns _ nonScratch_fixed.2.2.2.2.2.1, hu1_ns _ nonScratch_fixed.2.2.2.2.2.2.1,
          hl, hh, inLeftList_succ, evalSentStack4_cons]
      · have hq_tmp : (rQuo (p := p) (k := k)) ≠ rTmp :=
          Fin.ne_of_val_ne (by simp [rQuo_val, rTmp_val])
        have hq_cmp : (rQuo (p := p) (k := k)) ≠ rCmp :=
          Fin.ne_of_val_ne (by simp [rQuo_val, rCmp_val])
        rw [hp_pos]
        simp only [u5, Function.update_of_ne hir_ih, u4, Function.update_self,
          u3, Function.update_of_ne hil_ns.1.symm, Function.update_of_ne hq_tmp,
          u2, Function.update_of_ne hq_cmp, hq1, hr, hdiv_r.1]
      · have hs := nonScratch_ne_scratch hj
        simp [u5, u4, u3, u2, hjh, hjr, hjl, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hu1_ns j hj]
  | neg =>
    obtain ⟨u1, st1, hst1, hrun1, hq1, hr1, hoth1⟩ :=
      blockRuns_divMod4_std (p := p) (k := k) rInLeft
        hil_ns.1 hil_ns.2.1 hil_ns.2.2.2.2.2.2.1 hil_ns.2.2.2.2.2.2.2.1
        hil_ns.2.2.1 hil_ns.2.2.2.1 (Fin.ne_of_val_ne (by simp [rInLeft_val, rZero_val]))
        (Fin.ne_of_val_ne (by simp [rInLeft_val, rOne_val])) hil_ns.2.2.2.2.1 r hz h1
    have hu1_1 : u1 rOne = 1 :=
      (hoth1 rOne (Fin.ne_of_val_ne (by simp [rOne_val,
        rQuo_val])) (Fin.ne_of_val_ne (by simp [rOne_val,
        rRem_val]))
        (Fin.ne_of_val_ne (by simp [rOne_val, rQ1_val])) (Fin.ne_of_val_ne (by simp [rOne_val,
          rR1_val]))
        (Fin.ne_of_val_ne (by simp [rOne_val, rPow_val])) (Fin.ne_of_val_ne (by simp [rOne_val,
          rHalf_val]))
        (Fin.ne_of_val_ne (by simp [rOne_val, rCmp_val]))).trans h1
    have hu1_bd : st1 ≤ 2 * divMod2Bound (4 ^ (input.length + 2)) + 2 := by
      have := divMod2Bound_mono_size
        (Nat.size_le_size (hl ▸ (evalSentStack4_inLeft_lt input (pos := pos)).le))
      omega
    have hwf_else : BlockWF (blockSeq (bMul4PushReg (k := regDim p k) rInRight rTmp rInHead)
        (blockSeq (bCopy rInLeft rQuo) (bCopy rInHead rRem))) :=
      blockWF_seq (blockWF_mul4PushReg _ _ _) (blockWF_seq (blockWF_copy _ _) (blockWF_copy _ _))
    have hu1_rem : u1 rRem = evalSentStack4 (inLeftList input pos.val) % 4 := by rw [hr1, hl]
    by_cases hbound : pos.val = 0
    · have hp_neg : moveInputPos pos .neg = pos := by
        have hpeq : pos = 0 := Fin.ext hbound
        calc moveInputPos pos .neg
            = moveInputPos 0 .neg := by rw [hpeq]
          _ = 0 := moveInputPos_leftBoundary
          _ = pos := hpeq.symm
      have hrem3 : u1 rRem = 3 := by rw [hu1_rem, (inLeftList_eq_nil_iff input pos).mpr hbound]
      let u2 := Function.update (Function.update u1 rTmp (3 - u1 rRem)) rCmp
        ((u1 rRem - 3) + (3 - u1 rRem))
      have hrun_if := blockRuns_ifEqConst_true (k := regDim p k) rRem rZero rOne rCmp rTmp 3
        hne_ct hne_rem_c.symm hne_rem_t.symm hne_c1 hne_t1 hu1_1 hrem3 hwf_else
        (blockRuns_empty u2)
      refine ⟨u2, st1 + (2 + (1 + 3) + (1 + ((1 + 3) + (1 + 1))) + (1 + 0)), by omega,
        blockRuns_seq hrun1 hrun_if, ?_, ?_, ?_, fun j hj _ _ _ => ?_⟩
      all_goals
        have hu1_ns : ∀ j : Fin (regDim p k + 1), NonScratch (p := p) (k := k) j → u1 j = r j := by
          intro j hj
          have hs := nonScratch_ne_scratch hj
          exact hoth1 j hs.1 hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.1 hs.2.2.2.1
            hs.2.2.2.2.1
      · rw [hp_neg]
        simp [u2, hih_ns.2.2.2.2.1, hih_ns.2.2.2.2.2.1,
          hu1_ns _ nonScratch_fixed.2.2.2.2.2.2.1, hh]
      · rw [hp_neg]
        simp [u2, hil_ns.2.2.2.2.1, hil_ns.2.2.2.2.2.1,
          hu1_ns _ nonScratch_fixed.2.2.2.2.2.1, hl]
      · rw [hp_neg]
        simp [u2, hir_ns.2.2.2.2.1, hir_ns.2.2.2.2.2.1,
          hu1_ns _ nonScratch_fixed.2.2.2.2.2.2.2, hr]
      · have hs := nonScratch_ne_scratch hj
        simp [u2, hs.2.2.2.2.1, hu1_ns j hj, hs.2.2.2.2.2.1]
    · have hp_ne0 : pos ≠ 0 := fun h => hbound (congrArg Fin.val h)
      have hp_neg : (moveInputPos pos .neg).val = pos.val - 1 := by
        rw [moveInputPos_neg_of_ne_left pos hp_ne0]
      have hne3 : u1 rRem ≠ 3 := by
        rw [hu1_rem]; intro hc; exact hbound ((inLeftList_eq_nil_iff input pos).mp hc)
      let u2 := Function.update (Function.update u1 rTmp (3 - u1 rRem)) rCmp
        ((u1 rRem - 3) + (3 - u1 rRem))
      have hpush := blockRuns_mul4PushReg (k := regDim p k) rInRight rTmp rInHead
        hir_ns.2.2.2.2.2.1 hir_ih hih_ns.2.2.2.2.2.1.symm u2
      let u3 := Function.update (Function.update u2 rTmp (2 * u2 rInRight))
        rInRight (4 * u2 rInRight + u2 rInHead)
      have hcp1 := blockRuns_copy (k := regDim p k) rInLeft rQuo hil_ns.1 u3
      let u4 := Function.update u3 rInLeft (u3 rQuo)
      have hcp2 := blockRuns_copy (k := regDim p k) rInHead rRem hih_ns.2.1 u4
      let u5 := Function.update u4 rInHead (u4 rRem)
      have hbody := blockRuns_seq hpush (blockRuns_seq hcp1 hcp2)
      have hz_u5 : u5 rZero = 0 := by
        have hz_ns := nonScratch_ne_scratch (nonScratch_fixed (p := p) (k := k)).1
        have hz_u1 : u1 rZero = r rZero := hoth1 _ hz_ns.1 hz_ns.2.1 hz_ns.2.2.2.2.2.2.1
          hz_ns.2.2.2.2.2.2.2.1 hz_ns.2.2.1 hz_ns.2.2.2.1 hz_ns.2.2.2.2.1
        have hz_ih : (rZero (p := p) (k := k)) ≠ rInHead :=
          Fin.ne_of_val_ne (by simp [rZero_val, rInHead_val])
        have hz_il : (rZero (p := p) (k := k)) ≠ rInLeft :=
          Fin.ne_of_val_ne (by simp [rZero_val, rInLeft_val])
        have hz_ir : (rZero (p := p) (k := k)) ≠ rInRight :=
          Fin.ne_of_val_ne (by simp [rZero_val, rInRight_val])
        simp only [u5, u4, u3, u2, Function.update_of_ne hz_ih, Function.update_of_ne hz_il,
          Function.update_of_ne hz_ir, Function.update_of_ne hz_ns.2.2.2.2.1,
          Function.update_of_ne hz_ns.2.2.2.2.2.1, hz_u1, hz]
      have hrun_if := blockRuns_ifEqConst_false (k := regDim p k) rRem rZero rOne rCmp rTmp 3
        hne_ct hne_rem_c.symm hne_rem_t.symm hne_c1 hne_t1 hu1_1 hne3
        (@blockWF_empty (regDim p k)) hbody hz_u5
      have hm_eq := inRightList_moveLeft input hbound
      obtain ⟨pm, hpm⟩ := Nat.exists_eq_succ_of_ne_zero hbound
      have hleft_cons : inLeftList input pos.val =
          symCode (inSymAt input (pos.val - 1)) :: inLeftList input (pos.val - 1) := by
        rw [hpm]; rfl
      have hlt_sym : symCode (inSymAt input (pos.val - 1)) < 4 :=
        Nat.lt_trans (symCode_lt _) (by decide)
      have hdiv_l : evalSentStack4 (inLeftList input pos.val) / 4 =
          evalSentStack4 (inLeftList input (pos.val - 1)) ∧
          evalSentStack4 (inLeftList input pos.val) % 4 =
            symCode (inSymAt input (pos.val - 1)) := by
        rw [hleft_cons, evalSentStack4_cons]; omega
      have hu1_ns : ∀ j : Fin (regDim p k + 1), NonScratch (p := p) (k := k) j → u1 j = r j := by
        intro j hj
        have hs := nonScratch_ne_scratch hj
        exact hoth1 j hs.1 hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.1 hs.2.2.2.1
          hs.2.2.2.2.1
      refine ⟨u5, st1 + (2 + (1 + 3) + (1 + ((1 + 3) + (1 + 1))) + (1 + (7 + (2 + 2)) + 1)),
        by omega, blockRuns_seq hrun1 hrun_if, ?_, ?_, ?_, fun j hj hjl hjh hjr => ?_⟩
      · rw [hp_neg]
        simp only [u5, Function.update_self, u4, Function.update_of_ne hil_ns.2.1.symm,
          u3, Function.update_of_ne hir_ns.2.1.symm,
          u2, Function.update_of_ne hne_rem_c, Function.update_of_ne hne_rem_t,
          hr1, hl, hdiv_l.2]
      · have hq_tmp : (rQuo (p := p) (k := k)) ≠ rTmp :=
          Fin.ne_of_val_ne (by simp [rQuo_val, rTmp_val])
        have hq_cmp : (rQuo (p := p) (k := k)) ≠ rCmp :=
          Fin.ne_of_val_ne (by simp [rQuo_val, rCmp_val])
        rw [hp_neg]
        simp only [u5, Function.update_of_ne hil_ih, u4, Function.update_self,
          u3, Function.update_of_ne hir_ns.1.symm, Function.update_of_ne hq_tmp,
          u2, Function.update_of_ne hq_cmp, hq1, hl, hdiv_l.1]
      · rw [hp_neg]
        simp only [u5, Function.update_of_ne hir_ih, u4, Function.update_of_ne hil_ir.symm,
          u3, Function.update_self, u2, Function.update_of_ne hir_ns.2.2.2.2.1,
          Function.update_of_ne hir_ns.2.2.2.2.2.1, Function.update_of_ne hih_ns.2.2.2.2.1,
          Function.update_of_ne hih_ns.2.2.2.2.2.1,
          hu1_ns _ nonScratch_fixed.2.2.2.2.2.2.2, hu1_ns _ nonScratch_fixed.2.2.2.2.2.2.1,
          hr, hh, hm_eq, evalSentStack4_cons]
      · have hs := nonScratch_ne_scratch hj
        simp [u5, u4, u3, u2, hjh, hjr, hjl, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hu1_ns j hj]

private theorem foldr_bit_append_singleton (L : List Bool) (b : Bool) :
    (L ++ [b]).foldr Nat.bit 0 = L.foldr Nat.bit 0 + b.toNat * 2 ^ L.length := by
  induction L with
  | nil => simp [Nat.bit_val]
  | cons x xs ih =>
    simp only [List.cons_append, List.foldr_cons, ih, Nat.bit_val, List.length_cons, pow_succ']
    ring

private theorem blockRuns_outputStep {p k : ℕ} (outOpt : Option Bool) (L : List Bool)
    (r : Fin (regDim p k + 1) → ℕ)
    (ho : r rOut = L.foldr Nat.bit 0) (hop : r rOutPow = 2 ^ L.length) :
    ∃ r_end st, st ≤ 4 ∧
      BlockRuns (bOutputStep (p := p) (k := k) outOpt) r r_end st ∧
      r_end rOut = (L ++ outOpt.toList).foldr Nat.bit 0 ∧
      r_end rOutPow = 2 ^ (L ++ outOpt.toList).length ∧
      (∀ j : Fin (regDim p k + 1), NonScratch (p := p) (k := k) j →
        j ≠ rOut → j ≠ rOutPow → r_end j = r j) := by
  have hne_op_tmp := (nonScratch_ne_scratch (nonScratch_fixed (p := p) (k :=
    k)).2.2.2.2.1).2.2.2.2.2.1
  have hne_o_op : rOut (p := p) (k := k) ≠ rOutPow :=
    Fin.ne_of_val_ne (by simp [rOut_val, rOutPow_val])
  cases outOpt with
  | none =>
    exact ⟨r, 0, by omega, blockRuns_empty r, by simpa using ho, by simpa using hop,
      fun _ _ _ _ => rfl⟩
  | some b => cases b with
    | false =>
      have hrun := blockRuns_mul2 (k := regDim p k) rOutPow rTmp hne_op_tmp r
      let r' := Function.update (Function.update r rTmp (r rOutPow)) rOutPow (2 * r rOutPow)
      refine ⟨r', 3, by omega, hrun, ?_, ?_, fun j hj _ hjop => ?_⟩
      · have hne_o_tmp :=
          (nonScratch_ne_scratch (nonScratch_fixed (p := p) (k := k)).2.2.2.1).2.2.2.2.2.1
        simp only [r', Function.update_of_ne hne_o_op, Function.update_of_ne hne_o_tmp, ho,
          Option.toList_some, foldr_bit_append_singleton, Bool.toNat_false, zero_mul, add_zero]
      · simp only [r', Function.update_self, hop, Option.toList_some, List.length_append,
          List.length_singleton, pow_succ']
      · simp [r', hjop, (nonScratch_ne_scratch hj).2.2.2.2.2.1]
    | true =>
      have h1 := blockRuns_add (k := regDim p k) rOut rOutPow r
      let r1 := Function.update r rOut (r rOut + r rOutPow)
      have h2 := blockRuns_mul2 (k := regDim p k) rOutPow rTmp hne_op_tmp r1
      let r' := Function.update (Function.update r1 rTmp (r1 rOutPow)) rOutPow (2 * r1 rOutPow)
      refine ⟨r', 1 + 3, by omega, blockRuns_seq h1 h2, ?_, ?_, fun j hj hjo hjop => ?_⟩
      · have hne_o_tmp :=
          (nonScratch_ne_scratch (nonScratch_fixed (p := p) (k := k)).2.2.2.1).2.2.2.2.2.1
        simp only [r', r1, Function.update_of_ne hne_o_op, Function.update_of_ne hne_o_tmp,
          Function.update_self, ho, hop, Option.toList_some, foldr_bit_append_singleton,
          Bool.toNat_true, one_mul]
      · simp only [r', r1, Function.update_self, Function.update_of_ne hne_o_op.symm, hop,
          Option.toList_some, List.length_append, List.length_singleton, pow_succ']
      · simp [r', r1, hjop, hjo, (nonScratch_ne_scratch hj).2.2.2.2.2.1]

private theorem blockRuns_stateStep {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) (stOpt : Option State)
    (r : Fin (regDim p k + 1) → ℕ) (h1 : r rOne = 1) :
    ∃ r_end st, st ≤ Fintype.card State + 2 ∧
      BlockRuns (bStateStep (p := p) (k := k) e stOpt) r r_end st ∧
      r_end rState = (match stOpt with | none => 0 | some q => (e q).val + 1) ∧
      (∀ j, j ≠ rState → r_end j = r j) := by
  cases stOpt with
  | none =>
    exact ⟨Function.update r rState 0, 1, by omega, blockRuns_setZero rState r,
      by simp, fun j hj => Function.update_of_ne hj _ _⟩
  | some q' =>
    have hlt := (e q').isLt
    exact ⟨Function.update r rState ((e q').val + 1), 1 + ((e q').val + 1), by omega,
      blockRuns_setConst rState rOne (Fin.ne_of_val_ne (by simp [rState_val,
        rOne_val])) _ r h1,
      by simp, fun j hj => Function.update_of_ne hj _ _⟩

private theorem blockRuns_compileAction {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) {input : List Bool} {tm : MultiTapeTM k Bool State}
    {cfg : Cfg k Bool State input} {q : State} (hq : cfg.state = some q)
    {B : ℕ} (hBpos : 1 ≤ B) (r : Fin (regDim p k + 1) → ℕ)
    (hinv : CfgInv (p := p) e tm cfg r)
    (hbd : ∀ i : Fin k, r (wLeft i) < B ∧ r (wRight i) < B) :
    let act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    ∃ r_end st,
      st ≤ k * (2 * divMod2Bound B + 16) +
        (2 * divMod2Bound (4 ^ (input.length + 2)) + 40) + 4 + (Fintype.card State + 2) ∧
      BlockRuns (bCompileAction (p := p) (k := k) e act) r r_end st ∧
      CfgInv (p := p) e tm (tm.step cfg) r_end ∧
      (∀ i : Fin k, r_end (wLeft i) < 4 * B ∧ r_end (wRight i) < 4 * B) := by
  intro act
  have hstep_eq : tm.step cfg = act.apply cfg := tm.step_of_state hq
  rw [hstep_eq]
  obtain ⟨r1, st1, hst1, hrun1, hres1, hoth1⟩ :=
    blockRuns_workAll (p := p) act cfg hBpos (List.finRange k) (List.nodup_finRange k) r
      hinv.zero hinv.one (fun i _ => hinv.wHead i) (fun i _ => hinv.wLeft i)
      (fun i _ => hinv.wRight i) (fun i _ => hbd i)
  have hr1_ns : ∀ j : Fin (regDim p k + 1), j.val < p + 8 → r1 j = r j := by
    intro j hj
    refine hoth1 j (Or.inl hj) fun i _ => ⟨?_, ?_, ?_⟩
    all_goals exact Fin.ne_of_val_ne (by simp [wLeft_val, wHead_val, wRight_val]; omega)
  have hr1_z : r1 rZero = 0 := (hr1_ns _ (by simp [rZero_val])).trans hinv.zero
  have hr1_1 : r1 rOne = 1 := (hr1_ns _ (by simp [rOne_val])).trans hinv.one
  have hr1_ih : r1 rInHead = symCode (inSymAt input cfg.inputPos.val) := by
    rw [hr1_ns _ (by simp [rInHead_val]), hinv.inHead, inputSymbol_eq_inSymAt]
  have hr1_il : r1 rInLeft = evalSentStack4 (inLeftList input cfg.inputPos.val) :=
    (hr1_ns _ (by simp [rInLeft_val])).trans hinv.inLeft
  have hr1_ir : r1 rInRight = evalSentStack4 (inRightList input cfg.inputPos.val) :=
    (hr1_ns _ (by simp [rInRight_val])).trans hinv.inRight
  obtain ⟨r2, st2, hst2, hrun2, hr2_ih, hr2_il, hr2_ir, hoth2⟩ :=
    blockRuns_inputMove (p := p) (k := k) cfg.inputPos act.inputTape r1 hr1_z hr1_1
      hr1_ih hr1_il hr1_ir
  have hr2_o : r2 rOut = cfg.output.foldr Nat.bit 0 := by
    rw [hoth2 _ nonScratch_fixed.2.2.2.1 (Fin.ne_of_val_ne (by simp [rOut_val, rInLeft_val]))
      (Fin.ne_of_val_ne (by simp [rOut_val, rInHead_val])) (Fin.ne_of_val_ne (by simp [rOut_val,
        rInRight_val])),
      hr1_ns _ (by simp [rOut_val]), hinv.out]
  have hr2_op : r2 rOutPow = 2 ^ cfg.output.length := by
    rw [hoth2 _ nonScratch_fixed.2.2.2.2.1 (Fin.ne_of_val_ne (by simp [rOutPow_val, rInLeft_val]))
      (Fin.ne_of_val_ne (by simp [rOutPow_val, rInHead_val]))
      (Fin.ne_of_val_ne (by simp [rOutPow_val, rInRight_val])),
      hr1_ns _ (by simp [rOutPow_val]), hinv.outPow]
  obtain ⟨r3, st3, hst3, hrun3, hr3_o, hr3_op, hoth3⟩ :=
    blockRuns_outputStep (p := p) (k := k) act.output cfg.output r2 hr2_o hr2_op
  have hr3_1 : r3 rOne = 1 :=
    (hoth3 _ nonScratch_fixed.2.1 (Fin.ne_of_val_ne (by simp [rOne_val, rOut_val]))
      (Fin.ne_of_val_ne (by simp [rOne_val, rOutPow_val]))).trans
      ((hoth2 _ nonScratch_fixed.2.1 (Fin.ne_of_val_ne (by simp [rOne_val, rInLeft_val]))
        (Fin.ne_of_val_ne (by simp [rOne_val, rInHead_val]))
        (Fin.ne_of_val_ne (by simp [rOne_val, rInRight_val]))).trans hr1_1)
  obtain ⟨r4, st4, hst4, hrun4, hr4_st, hoth4⟩ := blockRuns_stateStep (p := p) (k := k) e
    act.state r3 hr3_1
  have hkeep34 : ∀ j : Fin (regDim p k + 1), NonScratch (p := p) (k := k) j →
      j ≠ rState → j ≠ rOut → j ≠ rOutPow → r4 j = r2 j := by
    intro j hj hst ho hop
    exact (hoth4 j hst).trans (hoth3 j hj ho hop)
  have hInv : CfgInv (p := p) e tm (act.apply cfg) r4 := by
    refine ⟨?_, ?_, hr4_st, ?_, ?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · rw [hkeep34 _ nonScratch_fixed.1 (Fin.ne_of_val_ne (by simp [rZero_val, rState_val]))
        (Fin.ne_of_val_ne (by simp [rZero_val, rOut_val])) (Fin.ne_of_val_ne (by simp [rZero_val,
          rOutPow_val]))]
      exact (hoth2 _ nonScratch_fixed.1 (Fin.ne_of_val_ne (by simp [rZero_val, rInLeft_val]))
        (Fin.ne_of_val_ne (by simp [rZero_val, rInHead_val]))
        (Fin.ne_of_val_ne (by simp [rZero_val, rInRight_val]))).trans hr1_z
    · rw [hoth4 _ (Fin.ne_of_val_ne (by simp [rOne_val, rState_val]))]; exact hr3_1
    · rw [hoth4 _ (Fin.ne_of_val_ne (by simp [rOut_val, rState_val]))]; exact hr3_o
    · rw [hoth4 _ (Fin.ne_of_val_ne (by simp [rOutPow_val, rState_val]))]; exact hr3_op
    · rw [hkeep34 _ nonScratch_fixed.2.2.2.2.2.2.1 (Fin.ne_of_val_ne (by simp [rInHead_val,
      rState_val]))
        (Fin.ne_of_val_ne (by simp [rInHead_val, rOut_val]))
        (Fin.ne_of_val_ne (by simp [rInHead_val, rOutPow_val])), hr2_ih, inputSymbol_eq_inSymAt]
      rfl
    · rw [hkeep34 _ nonScratch_fixed.2.2.2.2.2.1 (Fin.ne_of_val_ne (by simp [rInLeft_val,
      rState_val]))
        (Fin.ne_of_val_ne (by simp [rInLeft_val, rOut_val]))
        (Fin.ne_of_val_ne (by simp [rInLeft_val, rOutPow_val]))]
      exact hr2_il
    · rw [hkeep34 _ nonScratch_fixed.2.2.2.2.2.2.2 (Fin.ne_of_val_ne (by simp [rInRight_val,
      rState_val]))
        (Fin.ne_of_val_ne (by simp [rInRight_val, rOut_val]))
        (Fin.ne_of_val_ne (by simp [rInRight_val, rOutPow_val]))]
      exact hr2_ir
    · have hkeep := hkeep34 _ (nonScratch_work i).2.1
        (Fin.ne_of_val_ne (by simp [wHead_val, rState_val]; omega))
        (Fin.ne_of_val_ne (by simp [wHead_val, rOut_val]))
        (Fin.ne_of_val_ne (by simp [wHead_val, rOutPow_val]; omega))
      have h2 := hoth2 _ (nonScratch_work i).2.1
        (Fin.ne_of_val_ne (by simp [wHead_val, rInLeft_val]; omega))
        (Fin.ne_of_val_ne (by simp [wHead_val, rInHead_val]; omega))
        (Fin.ne_of_val_ne (by simp [wHead_val, rInRight_val]; omega))
      rw [hkeep, h2]; exact (hres1 i (List.mem_finRange i)).1
    · have hkeep := hkeep34 _ (nonScratch_work i).1
        (Fin.ne_of_val_ne (by simp [wLeft_val, rState_val]; omega))
        (Fin.ne_of_val_ne (by simp [wLeft_val, rOut_val]))
        (Fin.ne_of_val_ne (by simp [wLeft_val, rOutPow_val]; omega))
      have h2 := hoth2 _ (nonScratch_work i).1
        (Fin.ne_of_val_ne (by simp [wLeft_val, rInLeft_val]; omega))
        (Fin.ne_of_val_ne (by simp [wLeft_val, rInHead_val]; omega))
        (Fin.ne_of_val_ne (by simp [wLeft_val, rInRight_val]; omega))
      rw [hkeep, h2]; exact (hres1 i (List.mem_finRange i)).2.1
    · have hkeep := hkeep34 _ (nonScratch_work i).2.2
        (Fin.ne_of_val_ne (by simp [wRight_val, rState_val]; omega))
        (Fin.ne_of_val_ne (by simp [wRight_val, rOut_val]))
        (Fin.ne_of_val_ne (by simp [wRight_val, rOutPow_val]; omega))
      have h2 := hoth2 _ (nonScratch_work i).2.2
        (Fin.ne_of_val_ne (by simp [wRight_val, rInLeft_val]; omega))
        (Fin.ne_of_val_ne (by simp [wRight_val, rInHead_val]; omega))
        (Fin.ne_of_val_ne (by simp [wRight_val, rInRight_val]; omega))
      rw [hkeep, h2]; exact (hres1 i (List.mem_finRange i)).2.2.1
  have hbd4 : ∀ i : Fin k, r4 (wLeft i) < 4 * B ∧ r4 (wRight i) < 4 * B := by
    intro i
    have hkl := hkeep34 _ (nonScratch_work i).1
      (Fin.ne_of_val_ne (by simp [wLeft_val, rState_val]; omega))
      (Fin.ne_of_val_ne (by simp [wLeft_val, rOut_val]))
      (Fin.ne_of_val_ne (by simp [wLeft_val, rOutPow_val]; omega))
    have h2l := hoth2 _ (nonScratch_work i).1
      (Fin.ne_of_val_ne (by simp [wLeft_val, rInLeft_val]; omega))
      (Fin.ne_of_val_ne (by simp [wLeft_val, rInHead_val]; omega))
      (Fin.ne_of_val_ne (by simp [wLeft_val, rInRight_val]; omega))
    have hkr := hkeep34 _ (nonScratch_work i).2.2
      (Fin.ne_of_val_ne (by simp [wRight_val, rState_val]; omega))
      (Fin.ne_of_val_ne (by simp [wRight_val, rOut_val]))
      (Fin.ne_of_val_ne (by simp [wRight_val, rOutPow_val]; omega))
    have h2r := hoth2 _ (nonScratch_work i).2.2
      (Fin.ne_of_val_ne (by simp [wRight_val, rInLeft_val]; omega))
      (Fin.ne_of_val_ne (by simp [wRight_val, rInHead_val]; omega))
      (Fin.ne_of_val_ne (by simp [wRight_val, rInRight_val]; omega))
    rw [hkl, h2l, hkr, h2r]
    exact ⟨(hres1 i (List.mem_finRange i)).2.2.2.1, (hres1 i (List.mem_finRange i)).2.2.2.2⟩
  rw [List.length_finRange] at hst1
  exact ⟨r4, st1 + (st2 + (st3 + st4)), by omega,
    blockRuns_seq hrun1 (blockRuns_seq hrun2 (blockRuns_seq hrun3 hrun4)), hInv, hbd4⟩

/-! ### Compiled TM Step & Bisimulation Uniqueness -/

private noncomputable def compileInSwitch {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) (tm : MultiTapeTM k Bool State) (q : State) :
    RMProgram (regDim p k) :=
  bSwitch rInHead rZero rOne rCmp rTmp
    [ (0, compileWorkTree (fun n w => if h : n = k then
        bCompileAction e (tm.tr q none (fun i => w (Fin.cast h.symm i))) else []) k wHead),
      (1, compileWorkTree (fun n w => if h : n = k then
        bCompileAction e (tm.tr q (some false) (fun i => w (Fin.cast h.symm i))) else []) k wHead),
      (2, compileWorkTree (fun n w => if h : n = k then
        bCompileAction e (tm.tr q (some true) (fun i => w (Fin.cast h.symm i))) else []) k wHead) ]

private noncomputable def bTMStep {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) (tm : MultiTapeTM k Bool State) :
    RMProgram (regDim p k) :=
  bSwitch rState rZero rOne rCmp rTmp
    ((List.finRange (Fintype.card State)).map fun qIdx =>
      (qIdx.val + 1, compileInSwitch e tm (e.symm qIdx)))

private theorem blockWF_compileInSwitch {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) (tm : MultiTapeTM k Bool State) (q : State) :
    BlockWF (compileInSwitch (p := p) (k := k) e tm q) := by
  refine blockWF_switch _ _ _ _ _ _ fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    refine blockWF_compileWorkTree k _ wHead fun w => ?_ <;>
    simp [blockWF_compileAction]

private theorem blockWF_tmStep {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) (tm : MultiTapeTM k Bool State) :
    BlockWF (bTMStep (p := p) (k := k) e tm) := by
  refine blockWF_switch _ _ _ _ _ _ fun x hx => ?_
  simp only [List.mem_map] at hx
  rcases hx with ⟨qIdx, _, rfl⟩
  exact blockWF_compileInSwitch e tm (e.symm qIdx)

private theorem blockRuns_tmStep {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) {input : List Bool} {tm : MultiTapeTM k Bool State}
    {cfg : Cfg k Bool State input} {q : State} (hq : cfg.state = some q)
    {B : ℕ} (hBpos : 1 ≤ B) (r : Fin (regDim p k + 1) → ℕ)
    (hinv : CfgInv (p := p) e tm cfg r)
    (hbd : ∀ i : Fin k, r (wLeft i) < B ∧ r (wRight i) < B) :
    ∃ r_end st,
      st ≤ 10 * (Fintype.card State + 1) ^ 2 + 35 + k * 35 +
        (k * (2 * divMod2Bound B + 16) + (2 * divMod2Bound (4 ^ (input.length + 2)) + 40) +
          4 + (Fintype.card State + 2)) ∧
      BlockRuns (bTMStep (p := p) (k := k) e tm) r r_end st ∧
      CfgInv (p := p) e tm (tm.step cfg) r_end ∧
      (∀ i : Fin k, r_end (wLeft i) < 4 * B ∧ r_end (wRight i) < 4 * B) := by
  let qIdx := e q
  let casesSt := (List.finRange (Fintype.card State)).map fun idx =>
    (idx.val + 1, compileInSwitch (p := p) (k := k) e tm (e.symm idx))
  have hnodupSt : (casesSt.map Prod.fst).Nodup := by
    simp only [casesSt, List.map_map]
    have hmap : (List.finRange (Fintype.card State)).map
        (Prod.fst ∘ fun idx : Fin (Fintype.card State) =>
          (idx.val + 1, compileInSwitch (p := p) (k := k) e tm (e.symm idx))) =
        (List.range (Fintype.card State)).map Nat.succ := by
      refine List.ext_getElem (by simp) fun i hi _ => by simp
    rw [hmap]
    exact List.nodup_range.map Nat.succ_injective
  have hwfSt : ∀ x ∈ casesSt, BlockWF x.2 := fun x hx => by
    simp only [casesSt, List.mem_map] at hx
    rcases hx with ⟨idx, _, rfl⟩
    exact blockWF_compileInSwitch e tm (e.symm idx)
  have hmemSt : (qIdx.val + 1, compileInSwitch (p := p) (k := k) e tm q) ∈ casesSt := by
    simp only [casesSt, List.mem_map]
    exact ⟨qIdx, List.mem_finRange qIdx, by simp [qIdx]⟩
  have hcostSt : switchCost casesSt ≤ 10 * (Fintype.card State + 1) ^ 2 := by
    have hfold : ∀ (n : ℕ) (f : Fin n → RMProgram (regDim p k)),
        switchCost ((List.finRange n).map fun idx => (idx.val + 1, f idx)) ≤
          10 * (n + 1) ^ 2 := by
      intro n
      induction n with
      | zero => intro _; simp [switchCost]
      | succ m ih =>
        intro f
        rw [List.finRange_succ_last, List.map_append, List.map_singleton]
        have hsc_app : ∀ (L₁ L₂ : List (ℕ × RMProgram (regDim p k))),
            switchCost (L₁ ++ L₂) = switchCost L₁ + switchCost L₂ := by
          intro L₁ L₂
          induction L₁ with | nil => simp [switchCost] | cons a t ht => simp [switchCost, ht]; omega
        rw [hsc_app]
        have hlast : switchCost [(m + 1, f (Fin.last m))] ≤ 2 * m + 12 := by
          simp [switchCost]; omega
        have hih := ih (fun idx => f idx.castSucc)
        simp only [List.map_map, Function.comp_def, Fin.val_castSucc] at hih ⊢
        nlinarith
    exact hfold (Fintype.card State) (fun idx => compileInSwitch e tm (e.symm idx))
  let M_action := k * (2 * divMod2Bound B + 16) +
    (2 * divMod2Bound (4 ^ (input.length + 2)) + 40) + 4 + (Fintype.card State + 2)
  have hIn : ∀ s, AgreeCore (p := p) (k := k) r s →
      ∃ r_end st, st ≤ 35 + (k * 35 + M_action) ∧
        BlockRuns (compileInSwitch (p := p) (k := k) e tm q) s r_end st ∧
        (CfgInv (p := p) e tm (tm.step cfg) r_end ∧
          (∀ i : Fin k, r_end (wLeft i) < 4 * B ∧ r_end (wRight i) < 4 * B)) ∧
        r_end rZero = 0 := by
    intro s hs
    have hsInv : CfgInv (p := p) e tm cfg s := cfgInv_of_agreeCore e hinv hs
    have hsBd : ∀ i : Fin k, s (wLeft i) < B ∧ s (wRight i) < B := fun i =>
      ⟨(hs _ (nonScratch_work i).1).symm ▸ (hbd i).1,
       (hs _ (nonScratch_work i).2.2).symm ▸ (hbd i).2⟩
    let b0 := compileWorkTree (fun n w => if h : n = k then
      bCompileAction (p := p) (k := k) e (tm.tr q none (fun i => w (Fin.cast h.symm i))) else [])
      k wHead
    let b1 := compileWorkTree (fun n w => if h : n = k then
      bCompileAction (p := p) (k :=
        k) e (tm.tr q (some false) (fun i => w (Fin.cast h.symm i))) else [])
      k wHead
    let b2 := compileWorkTree (fun n w => if h : n = k then
      bCompileAction (p := p) (k :=
        k) e (tm.tr q (some true) (fun i => w (Fin.cast h.symm i))) else [])
      k wHead
    have hnodupIn : ([(0, b0), (1, b1), (2, b2)].map Prod.fst).Nodup := by simp
    have hwfIn : ∀ x ∈ [(0, b0), (1, b1), (2, b2)], BlockWF x.2 := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        refine blockWF_compileWorkTree k _ wHead fun w => ?_ <;>
        simp [blockWF_compileAction]
    have hcallIn : ∀ (inSym : Option Bool) (cIn : ℕ) (Bsub : RMProgram (regDim p k)),
        symCode inSym = cIn → cfg.inputSymbol = inSym →
        Bsub = compileWorkTree (fun n w => if h : n = k then
          bCompileAction (p := p) (k :=
            k) e (tm.tr q inSym (fun i => w (Fin.cast h.symm i))) else [])
          k wHead →
        (cIn, Bsub) ∈ [(0, b0), (1, b1), (2, b2)] →
        ∃ r_end st, st ≤ 35 + (k * 35 + M_action) ∧
          BlockRuns (compileInSwitch (p := p) (k := k) e tm q) s r_end st ∧
          (CfgInv (p := p) e tm (tm.step cfg) r_end ∧
            (∀ i : Fin k, r_end (wLeft i) < 4 * B ∧ r_end (wRight i) < 4 * B)) ∧
          r_end rZero = 0 := by
      intro inSym cIn Bsub hsym hin hBeq hmem
      have hsReg : s rInHead = cIn := by rw [hsInv.inHead, hin, hsym]
      have hTree : ∀ s2, AgreeCore (p := p) (k := k) s s2 →
          ∃ r_end st, st ≤ k * 35 + M_action ∧ BlockRuns Bsub s2 r_end st ∧
            (CfgInv (p := p) e tm (tm.step cfg) r_end ∧
              (∀ i : Fin k, r_end (wLeft i) < 4 * B ∧ r_end (wRight i) < 4 * B)) ∧
            r_end rZero = 0 := by
        intro s2 hs2
        have hs2Inv := cfgInv_of_agreeCore e hsInv hs2
        have hs2Bd : ∀ i : Fin k, s2 (wLeft i) < B ∧ s2 (wRight i) < B := fun i =>
          ⟨(hs2 _ (nonScratch_work i).1).symm ▸ (hsBd i).1,
           (hs2 _ (nonScratch_work i).2.2).symm ▸ (hsBd i).2⟩
        rw [hBeq]
        refine blockRuns_compileWorkTree k _ wHead (fun i => (nonScratch_work i).2.1)
          (fun w => by simp [blockWF_compileAction]) cfg.workTapeSymbols hs2Inv.zero hs2Inv.one
          hs2Inv.wHead ?_
        intro s3 hs3
        have hs3Inv := cfgInv_of_agreeCore e hs2Inv hs3
        have hs3Bd : ∀ i : Fin k, s3 (wLeft i) < B ∧ s3 (wRight i) < B := fun i =>
          ⟨(hs3 _ (nonScratch_work i).1).symm ▸ (hs2Bd i).1,
           (hs3 _ (nonScratch_work i).2.2).symm ▸ (hs2Bd i).2⟩
        simp only [dite_true]
        rw [← hin]
        obtain ⟨r_end, st_act, hst_act, hrun_act, hInv_end, hbd_end⟩ :=
          blockRuns_compileAction e hq hBpos s3 hs3Inv hs3Bd
        exact ⟨r_end, st_act, hst_act, hrun_act, ⟨hInv_end, hbd_end⟩, hInv_end.zero⟩
      obtain ⟨r_end, st, hst, hrun, hPred, hzEnd⟩ :=
        blockRuns_switch rInHead nonScratch_fixed.2.2.2.2.2.2.1 [(0, b0), (1, b1), (2, b2)]
          hnodupIn hwfIn cIn Bsub hmem hTree hsInv.zero hsInv.one hsReg
      have hscIn : switchCost [(0, b0), (1, b1), (2, b2)] ≤ 35 := by simp [switchCost]
      exact ⟨r_end, st, by omega, hrun, hPred, hzEnd⟩
    cases hin : cfg.inputSymbol with
    | none => exact hcallIn none 0 b0 rfl hin rfl (by simp)
    | some b => cases b with
      | false => exact hcallIn (some false) 1 b1 rfl hin rfl (by simp)
      | true => exact hcallIn (some true) 2 b2 rfl hin rfl (by simp)
  have hrSt : r rState = qIdx.val + 1 := by rw [hinv.state, hq]
  obtain ⟨r_end, st, hst, hrun, ⟨hInv_end, hbd_end⟩, _⟩ :=
    blockRuns_switch rState nonScratch_fixed.2.2.1 casesSt hnodupSt hwfSt
      (qIdx.val + 1) (compileInSwitch e tm q) hmemSt hIn hinv.zero hinv.one hrSt
  exact ⟨r_end, st, by omega, hrun, hInv_end, hbd_end⟩

private def TMRelEq {k : ℕ} {State : Type*} {input : List Bool}
    (c₁ c₂ : Cfg k Bool State input) : Prop :=
  c₁.state = c₂.state ∧ c₁.inputPos = c₂.inputPos ∧
  ∀ i : Fin k, ∀ x : ℤ, c₁.workTapes i (c₁.workTapePos i + x) =
    c₂.workTapes i (c₂.workTapePos i + x)

private theorem tmRelEq_of_cfgInv {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) {input : List Bool} {tm : MultiTapeTM k Bool State}
    {c₁ c₂ : Cfg k Bool State input} {r : Fin (regDim p k + 1) → ℕ}
    (h₁ : CfgInv (p := p) e tm c₁ r) (h₂ : CfgInv (p := p) e tm c₂ r) :
    TMRelEq c₁ c₂ := by
  refine ⟨?_, ?_, fun i x => ?_⟩
  · have hs := h₁.state.symm.trans h₂.state
    cases hs1 : c₁.state with
    | none =>
      cases hs2 : c₂.state with
      | none => rfl
      | some _ => rw [hs1, hs2] at hs; simp at hs
    | some _ =>
      cases hs2 : c₂.state with
      | none => rw [hs1, hs2] at hs; simp at hs
      | some _ =>
        rw [hs1, hs2] at hs
        simp only [Nat.add_right_cancel_iff] at hs
        rw [e.injective (Fin.ext hs)]
  · have hl := h₁.inLeft.symm.trans h₂.inLeft
    have hlen := evalSentStack4_length_eq
      (fun d hd => lt_trans (inLeftList_lt input c₁.inputPos.val d hd) (by omega))
      (fun d hd => lt_trans (inLeftList_lt input c₂.inputPos.val d hd) (by omega)) hl
    simp only [inLeftList_length] at hlen
    exact Fin.ext hlen
  · rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -x - 1)
      have hx : x = (-1 : ℤ) * (n + 1 : ℕ) := by omega
      rw [hx]
      exact workSideOK_unique (Or.inr rfl) (h₁.wLeft i) (h₂.wLeft i) n
    · simpa [Cfg.workTapeSymbols] using symCode_inj ((h₁.wHead i).symm.trans (h₂.wHead i))
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x - 1)
      have hx : x = (1 : ℤ) * (n + 1 : ℕ) := by omega
      rw [hx]
      exact workSideOK_unique (Or.inl rfl) (h₁.wRight i) (h₂.wRight i) n

private theorem tmRelEq_step {k : ℕ} {State : Type*} {input : List Bool}
    (tm : MultiTapeTM k Bool State) {c₁ c₂ : Cfg k Bool State input} (h : TMRelEq c₁ c₂) :
    TMRelEq (tm.step c₁) (tm.step c₂) := by
  rcases h with ⟨hst, hpos, hw⟩
  cases hq : c₁.state with
  | none =>
    rw [tm.step_of_halt hq, tm.step_of_halt (hst.symm.trans hq)]
    exact ⟨hst, hpos, hw⟩
  | some q =>
    have hq2 : c₂.state = some q := hst.symm.trans hq
    have hin : c₁.inputSymbol = c₂.inputSymbol := by
      rw [inputSymbol_eq_inSymAt, inputSymbol_eq_inSymAt, hpos]
    have hws : c₁.workTapeSymbols = c₂.workTapeSymbols := funext fun i => by
      simpa [Cfg.workTapeSymbols] using hw i 0
    let a := tm.tr q c₁.inputSymbol c₁.workTapeSymbols
    have ha1 : tm.step c₁ = a.apply c₁ := tm.step_of_state hq
    have ha2 : tm.step c₂ = a.apply c₂ := by rw [tm.step_of_state hq2, ← hin, ← hws]
    rw [ha1, ha2]
    refine ⟨rfl, by simp [Action.apply, hpos], fun i x => ?_⟩
    simp only [Action.apply]
    have heq1 : c₁.workTapePos i + (a.workTapes i).2 + x =
        c₁.workTapePos i + (x + (a.workTapes i).2) := by ring
    have heq2 : c₂.workTapePos i + (a.workTapes i).2 + x =
        c₂.workTapePos i + (x + (a.workTapes i).2) := by ring
    rw [heq1, heq2]
    cases (a.workTapes i).1 with
    | none => exact hw i (x + (a.workTapes i).2)
    | some s =>
      by_cases hx0 : x + (a.workTapes i).2 = 0
      · have h1 : c₁.workTapePos i + (x + (a.workTapes i).2) = c₁.workTapePos i := by omega
        have h2 : c₂.workTapePos i + (x + (a.workTapes i).2) = c₂.workTapePos i := by omega
        simp [h1, h2]
      · have h1 : c₁.workTapePos i + (x + (a.workTapes i).2) ≠ c₁.workTapePos i := by omega
        have h2 : c₂.workTapePos i + (x + (a.workTapes i).2) ≠ c₂.workTapePos i := by omega
        simp [Function.update_of_ne h1, Function.update_of_ne h2, hw i (x + (a.workTapes i).2)]

private theorem tmRunFrom_succ {k : ℕ} {State : Type*} {input : List Bool}
    (tm : MultiTapeTM k Bool State) (c : Cfg k Bool State input) (t : ℕ) :
    tm.runFrom c (t + 1) = tm.step (tm.runFrom c t) := by
  change tm.step^[t + 1] c = tm.step (tm.step^[t] c)
  exact Function.iterate_succ_apply' tm.step t c

private theorem tmRunFrom_add {k : ℕ} {State : Type*} {input : List Bool}
    (tm : MultiTapeTM k Bool State) (c : Cfg k Bool State input) (a b : ℕ) :
    tm.runFrom (tm.runFrom c a) b = tm.runFrom c (a + b) := by
  change tm.step^[b] (tm.step^[a] c) = tm.step^[a + b] c
  rw [← Function.iterate_add_apply, Nat.add_comm]

private theorem tmRelEq_runFrom {k : ℕ} {State : Type*} {input : List Bool}
    (tm : MultiTapeTM k Bool State) {c₁ c₂ : Cfg k Bool State input} (h : TMRelEq c₁ c₂) (t : ℕ) :
    TMRelEq (tm.runFrom c₁ t) (tm.runFrom c₂ t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [tmRunFrom_succ, tmRunFrom_succ]
    exact tmRelEq_step tm ih

private theorem tmRun_ne_of_lt_le_halted {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) {input : List Bool} (tm : MultiTapeTM k Bool State)
    {T : ℕ} (hhalt : (tm.runFrom (tm.initCfg input) T).state = none)
    {u₁ u₂ : ℕ} (hu1 : u₁ < u₂) (_hu2 : u₂ ≤ T) {r : Fin (regDim p k + 1) → ℕ}
    (h1 : CfgInv (p := p) e tm (tm.runFrom (tm.initCfg input) u₁) r)
    (h2 : CfgInv (p := p) e tm (tm.runFrom (tm.initCfg input) u₂) r)
    (hlive : r rState ≠ 0) : False := by
  let d := u₂ - u₁
  have hd : 1 ≤ d := by omega
  have hrel0 : TMRelEq (tm.runFrom (tm.initCfg input) u₁)
      (tm.runFrom (tm.initCfg input) (u₁ + d)) := by
    rw [show u₁ + d = u₂ by omega]
    exact tmRelEq_of_cfgInv e h1 h2
  have hrelM : ∀ m : ℕ, TMRelEq (tm.runFrom (tm.initCfg input) u₁)
      (tm.runFrom (tm.initCfg input) (u₁ + m * d)) := by
    intro m
    induction m with
    | zero => simp only [zero_mul, add_zero]; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    | succ m ih =>
      have hadd : u₁ + (m + 1) * d = (u₁ + m * d) + d := by ring
      rw [hadd]
      have h1' : TMRelEq (tm.runFrom (tm.runFrom (tm.initCfg input) u₁) d)
          (tm.runFrom (tm.runFrom (tm.initCfg input) (u₁ + m * d)) d) :=
        tmRelEq_runFrom tm ih d
      have hstep : ∀ a b : ℕ, tm.runFrom (tm.runFrom (tm.initCfg input) a) b =
          tm.runFrom (tm.initCfg input) (a + b) := fun a b => tmRunFrom_add tm _ a b
      rw [hstep, hstep] at h1'
      exact ⟨hrel0.1.trans h1'.1, hrel0.2.1.trans h1'.2.1,
        fun i x => (hrel0.2.2 i x).trans (h1'.2.2 i x)⟩
  have hbig : T ≤ u₁ + (T + 1) * d := by
    have hmul : 1 * (T + 1) ≤ d * (T + 1) := Nat.mul_le_mul_right _ hd
    have hcomm : d * (T + 1) = (T + 1) * d := Nat.mul_comm d (T + 1)
    omega
  have hnone := runFrom_eq_of_halt tm (tm.initCfg input) hbig hhalt
  have hst := (hrelM (T + 1)).1
  rw [hnone, hhalt] at hst
  have hst1 := h1.state
  rw [hst] at hst1
  exact hlive hst1

/-! ### Main Polynomial-Time TM-to-RM Theorem -/

private theorem rmComputesInTime_of_tm_bound {p k : ℕ} {State : Type*} [Finite State]
    (tm : MultiTapeTM k Bool State) (f : (Fin p → ℕ) → ℕ) (c_t d_t : ℕ)
    (hcomp : ∀ y : Fin p → ℕ,
      let input := encPi encNat y
      let T := c_t * (input.length + 1) ^ d_t
      (tm.runFrom (tm.initCfg input) T).Halted ∧
      (tm.runFrom (tm.initCfg input) T).output = encNat (f y)) :
    ∃ (c : ℕ) (prog : RMProgram (regDim p k)),
      RMComputesInTime (show p ≤ regDim p k by simp [regDim]; omega) prog f
        (fun y => (∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ c) := by
  classical
  have : Fintype State := Fintype.ofFinite State
  let e := Fintype.equivFin State
  let mainBlock : RMProgram (regDim p k) :=
    blockSeq (bLoadInput (p := p) (k := k) e tm.q₀)
      (blockWhileNZ rState rZero (bTMStep (p := p) (k := k) e tm))
  let prog : RMProgram (regDim p k) := mainBlock ++ [.halt]
  -- Choose clean polynomial degree `c`:
  let K_in : ℕ := 3 * (p + 2)
  let K_T : ℕ := (c_t + 2) * K_in ^ d_t
  let K_load : ℕ := (e tm.q₀).val + 50 + p * 500 + 80 * K_in ^ 2 + 20
  let K_M : ℕ := 10 * (Fintype.card State + 1) ^ 2 + 100 * k + 100 * (k + 1) * K_T ^ 2 +
    100 * K_in ^ 2 + Fintype.card State + 105
  let c : ℕ := (K_load + K_T * K_M) + 3 * d_t + 3
  refine ⟨c, prog, ?_⟩
  intro y
  let input := encPi encNat y
  let T := c_t * (input.length + 1) ^ d_t
  obtain ⟨hhalt, hout⟩ := hcomp y
  have hh0 : (tm.runFrom (tm.initCfg input) T).state = none := hhalt
  -- Step 1: Run `bLoadInput`:
  obtain ⟨rInitTM, stLoad, hstLoad, hrunLoad, hInvLoad⟩ :=
    blockRuns_loadInput (p := p) (k := k) e tm y
  -- Define `Inv` and `meas` for `blockWhileNZ rState rZero (bTMStep e tm)`:
  let Inv (r : Fin (regDim p k + 1) → ℕ) : Prop :=
    ∃ u ≤ T, CfgInv (p := p) e tm (tm.runFrom (tm.initCfg input) u) r ∧
      (∀ i : Fin k, r (wLeft i) < 4 ^ u ∧ r (wRight i) < 4 ^ u)
  let meas (r : Fin (regDim p k + 1) → ℕ) : ℕ :=
    if h : ∃ u ≤ T, CfgInv (p := p) e tm (tm.runFrom (tm.initCfg input) u) r ∧ r rState ≠ 0 then
      T - Nat.find h
    else 0
  let M_step :=
    10 * (Fintype.card State + 1) ^ 2 + 35 + k * 35 +
      (k * (2 * divMod2Bound (4 ^ T) + 16) +
        (2 * divMod2Bound (4 ^ (input.length + 2)) + 40) + 4 + (Fintype.card State + 2))
  have hInv_init : Inv rInitTM := by
    refine ⟨0, Nat.zero_le T, hInvLoad, fun i => ?_⟩
    simp only [pow_zero]
    have hw_zero : ∀ {pos d : ℤ} {val : ℕ},
        WorkSideOK (fun _ => none) pos d val → val = 0 := by
      intro pos d val ⟨N, _, hv⟩
      rw [hv]
      exact Finset.sum_eq_zero fun n _ => by simp [symCode_none]
    exact ⟨by rw [hw_zero (hInvLoad.wLeft i)]; omega,
      by rw [hw_zero (hInvLoad.wRight i)]; omega⟩
  have hStep : ∀ s, Inv s → s rState ≠ 0 → s rZero = 0 →
      ∃ s' st, st ≤ M_step ∧ BlockRuns (bTMStep (p := p) (k := k) e tm) s s' st ∧
        Inv s' ∧ s' rZero = 0 ∧ meas s' < meas s := by
    intro s ⟨u, huT, hsInv, hsBd⟩ hnz hsz
    have hq_ne : (tm.runFrom (tm.initCfg input) u).state ≠ none := by
      intro hc
      have hst := hsInv.state
      rw [hc] at hst
      exact hnz hst
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hq_ne
    have hu_lt : u < T := by
      rcases lt_or_eq_of_le huT with hlt | rfl
      · exact hlt
      · exact (hq_ne hh0).elim
    obtain ⟨s', st, hst, hrun, hs'Inv, hs'Bd⟩ :=
      blockRuns_tmStep (p := p) e hq (Nat.one_le_pow _ _ (by omega) : 1 ≤ 4 ^ u) s hsInv hsBd
    have hst_bd : st ≤ M_step := by
      have h4pow : 4 ^ u ≤ 4 ^ T := Nat.pow_le_pow_right (by omega) huT
      have hm := divMod2Bound_mono_size (Nat.size_le_size h4pow)
      have hm2 : k * (2 * divMod2Bound (4 ^ u) + 16) ≤
          k * (2 * divMod2Bound (4 ^ T) + 16) := Nat.mul_le_mul_left k (by omega)
      dsimp only [M_step] at *
      omega
    have hrun_succ : tm.step (tm.runFrom (tm.initCfg input) u) =
        tm.runFrom (tm.initCfg input) (u + 1) :=
      (tmRunFrom_succ tm (tm.initCfg input) u).symm
    rw [hrun_succ] at hs'Inv
    have hs'Bd' : ∀ i : Fin k, s' (wLeft i) < 4 ^ (u + 1) ∧ s' (wRight i) < 4 ^ (u + 1) := by
      intro i; rw [pow_succ']; exact hs'Bd i
    have hex_s :
        ∃ w ≤ T, CfgInv (p := p) e tm (tm.runFrom (tm.initCfg input) w) s ∧ s rState ≠ 0 :=
      ⟨u, huT, hsInv, hnz⟩
    have hfind_s : Nat.find hex_s = u := by
      have hspec := Nat.find_spec hex_s
      have hle : Nat.find hex_s ≤ u := Nat.find_min' hex_s ⟨huT, hsInv, hnz⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact False.elim (tmRun_ne_of_lt_le_halted e tm hh0 hlt huT hspec.2.1 hsInv hnz)
      · exact heq
    have hmeas_lt : meas s' < meas s := by
      have hmeas_s : meas s = T - u := by
        simp only [meas, eq_true hex_s, dite_true, hfind_s]
      rw [hmeas_s]
      by_cases hex' :
          ∃ w ≤ T, CfgInv (p := p) e tm (tm.runFrom (tm.initCfg input) w) s' ∧ s' rState ≠ 0
      · have hfind' : Nat.find hex' = u + 1 := by
          have hspec' := Nat.find_spec hex'
          have hnz' : s' rState ≠ 0 := hspec'.2.2
          have hle' : Nat.find hex' ≤ u + 1 := Nat.find_min' hex' ⟨hu_lt, hs'Inv, hnz'⟩
          rcases lt_or_eq_of_le hle' with hlt | heq
          · exact False.elim (tmRun_ne_of_lt_le_halted e tm hh0 hlt hu_lt hspec'.2.1 hs'Inv hnz')
          · exact heq
        have hmeas_s' : meas s' = T - (u + 1) := by
          simp only [meas, eq_true hex', dite_true, hfind']
        rw [hmeas_s']
        omega
      · have hmeas_s' : meas s' = 0 := by
          simp only [meas, eq_false hex', dite_false]
        rw [hmeas_s']
        omega
    exact ⟨s', st, hst_bd, hrun, ⟨u + 1, hu_lt, hs'Inv, hs'Bd'⟩, hs'Inv.zero, hmeas_lt⟩
  obtain ⟨rEnd, stLoop, hstLoop, hrunLoop, ⟨uEnd, huEndT, hEndInv, _⟩, hEndSt, _⟩ :=
    blockRuns_whileNZ Inv meas M_step (blockWF_tmStep e tm) hStep hInv_init hInvLoad.zero
  have hMain := blockRuns_seq hrunLoad hrunLoop
  have hSlice : ∀ j < mainBlock.length,
      prog.getD (0 + j) .halt = (mainBlock.getD j .halt).shift 0 := by
    intro j hj
    have hget : prog.getD (0 + j) .halt = mainBlock.getD j .halt := by
      simp only [Nat.zero_add, prog, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    rw [hget]
    cases mainBlock.getD j .halt <;> simp [RMInstr.shift_addReg, RMInstr.shift_subReg,
      RMInstr.shift_setZero, RMInstr.shift_setOne, RMInstr.shift_jz, RMInstr.shift_halt]
  have hRel :=
    (rmRun_relocate prog mainBlock 0 hSlice (rmInit y).regs rEnd (stLoad + stLoop) hMain).1
  simp only [Nat.zero_add] at hRel
  have hhlt_pc : prog.getD mainBlock.length .halt = .halt := by
    simp [prog, List.getD_eq_getElem?_getD]
  have heq_cfg : (tm.runFrom (tm.initCfg input) uEnd).output = encNat (f y) := by
    have hnone_u : (tm.runFrom (tm.initCfg input) uEnd).state = none := by
      have hst := hEndInv.state
      rw [hEndSt] at hst
      cases hs : (tm.runFrom (tm.initCfg input) uEnd).state with
      | none => rfl
      | some q => rw [hs] at hst; simp at hst
    have heqT := runFrom_eq_of_halt tm (tm.initCfg input) huEndT hnone_u
    rw [← hout, heqT]
  have hOutVal : rEnd rOut = f y := by
    rw [hEndInv.out, heq_cfg, encNat_apply, Nat.foldr_bit_bits]
  let S := ∑ j : Fin p, bitLen (y j : ℤ) + 2
  have hS_ge2 : 2 ≤ S := by omega
  have hS_ge1 : 1 ≤ S := by omega
  have hbitLen_ge_size : ∀ j : Fin p, (y j).size ≤ bitLen (y j : ℤ) := by
    intro j; exact le_max_right 1 (y j).size
  have hin_len : input.length ≤ p * (2 * S + 1) := by
    have hle := length_encPi_le encNat y (bound := S) fun j => by
      have hsz : (encNat (y j)).length = (y j).size := by
        rw [encNat_apply, Nat.size_eq_bits_len]
      rw [hsz]
      have h1 := hbitLen_ge_size j
      have h2 : bitLen (y j : ℤ) ≤ ∑ i : Fin p, bitLen (y i : ℤ) :=
        Finset.single_le_sum (f := fun i : Fin p => bitLen (y i : ℤ))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    dsimp only [input]
    simpa only [Fintype.card_fin] using hle
  have hin_S : input.length + 3 ≤ K_in * S := by
    have hp1 : p ≤ p * S := Nat.le_mul_of_pos_right p hS_ge1
    have h4 : 6 ≤ 6 * S := by omega
    dsimp only [K_in]
    calc input.length + 3 ≤ p * (2 * S + 1) + 3 := Nat.add_le_add_right hin_len 3
      _ = 2 * p * S + p + 3 := by ring
      _ ≤ 2 * p * S + p * S + 6 * S := by omega
      _ = 3 * (p + 2) * S := by ring
  have hT_S : T + 1 ≤ K_T * S ^ d_t := by
    dsimp only [K_T, T]
    have hin1 : input.length + 1 ≤ K_in * S := by omega
    have hpow_ge1 : 1 ≤ K_in ^ d_t * S ^ d_t :=
      Nat.mul_pos (pow_pos (by dsimp only [K_in]; omega) d_t) (pow_pos hS_ge1 d_t)
    calc c_t * (input.length + 1) ^ d_t + 1
        ≤ c_t * (K_in * S) ^ d_t + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin1 _)) 1
      _ = c_t * (K_in ^ d_t * S ^ d_t) + 1 := by rw [mul_pow]
      _ ≤ (c_t + 1) * (K_in ^ d_t * S ^ d_t) + 1 * (K_in ^ d_t * S ^ d_t) := by
          have h1 : c_t * (K_in ^ d_t * S ^ d_t) ≤ (c_t + 1) * (K_in ^ d_t * S ^ d_t) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
          omega
      _ = (c_t + 2) * K_in ^ d_t * S ^ d_t := by ring
  have hTotal_le : stLoad + stLoop ≤ S ^ c := by
    have hmeas0 : meas rInitTM ≤ T := by dsimp only [meas]; split_ifs <;> omega
    have h4in : (4 ^ (input.length + 2)).size = 2 * input.length + 5 := by
      have h4eq : 4 ^ (input.length + 2) = 2 ^ (2 * (input.length + 2)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      rw [h4eq, Nat.size_pow]
      omega
    have hdivIn : divMod2Bound (4 ^ (input.length + 2)) ≤ 40 * K_in ^ 2 * S ^ 2 := by
      rw [divMod2Bound_eq]
      rw [h4in]
      have hlen2 : 2 * input.length + 5 ≤ 2 * (K_in * S) := by omega
      have h9 : (2 * input.length + 5) * 9 + 17 ≤ (2 * (K_in * S)) * 9 + 17 := by omega
      have hmul := Nat.mul_le_mul hlen2 h9
      have hKS : 12 ≤ K_in * S := by dsimp only [K_in]; nlinarith
      have h34 : 34 * (K_in * S) + 7 ≤ 4 * (K_in ^ 2 * S ^ 2) := by nlinarith
      calc 6 + ((2 * input.length + 5) * ((2 * input.length + 5) * 9 + 17) + 1)
          ≤ 6 + ((2 * (K_in * S)) * ((2 * (K_in * S)) * 9 + 17) + 1) :=
            Nat.add_le_add_left (Nat.add_le_add_right hmul 1) 6
        _ = 36 * (K_in ^ 2 * S ^ 2) + (34 * (K_in * S) + 7) := by ring
        _ ≤ 36 * (K_in ^ 2 * S ^ 2) + 4 * (K_in ^ 2 * S ^ 2) := Nat.add_le_add_left h34 _
        _ = 40 * K_in ^ 2 * S ^ 2 := by ring
    have hsum_sz : ∑ j : Fin p, ((y j).size + 1) ^ 3 * 500 ≤ p * 500 * S ^ 3 := by
      calc ∑ j : Fin p, ((y j).size + 1) ^ 3 * 500
          ≤ ∑ _j : Fin p, S ^ 3 * 500 := by
            refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ ?_
            refine Nat.pow_le_pow_left ?_ 3
            have := hbitLen_ge_size j
            have hle : bitLen (y j : ℤ) ≤ ∑ i : Fin p, bitLen (y i : ℤ) :=
              Finset.single_le_sum (f := fun i : Fin p => bitLen (y i : ℤ))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega
        _ = p * 500 * S ^ 3 := by simp [mul_comm, mul_assoc]
    have hLoad_S : stLoad ≤ K_load * S ^ 3 := by
      have hS3 : 1 ≤ S ^ 3 := Nat.one_le_pow _ _ hS_ge1
      have hS2 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS_ge1 (by omega)
      have h1 : (e tm.q₀).val + 50 ≤ ((e tm.q₀).val + 50) * S ^ 3 :=
        Nat.le_mul_of_pos_right _ (pow_pos hS_ge1 3)
      have h2in : 2 * divMod2Bound (4 ^ (input.length + 2)) ≤ 80 * K_in ^ 2 * S ^ 2 := by
        calc 2 * divMod2Bound (4 ^ (input.length + 2))
            ≤ 2 * (40 * K_in ^ 2 * S ^ 2) := Nat.mul_le_mul_left 2 hdivIn
          _ = 80 * K_in ^ 2 * S ^ 2 := by ring
      have h2 : 2 * divMod2Bound (4 ^ (input.length + 2)) + 10 ≤
          (80 * K_in ^ 2 + 20) * S ^ 3 := by
        have hb : 80 * K_in ^ 2 * S ^ 2 ≤ 80 * K_in ^ 2 * S ^ 3 :=
          Nat.mul_le_mul_left _ hS2
        have hc : 10 ≤ 20 * S ^ 3 := by omega
        calc 2 * divMod2Bound (4 ^ (input.length + 2)) + 10
            ≤ 80 * K_in ^ 2 * S ^ 3 + 20 * S ^ 3 := Nat.add_le_add (h2in.trans hb) hc
          _ = (80 * K_in ^ 2 + 20) * S ^ 3 := by ring
      dsimp only [K_load]
      calc stLoad
          ≤ (e tm.q₀).val + 50 + ∑ j, ((y j).size + 1) ^ 3 * 500 +
              (2 * divMod2Bound (4 ^ (input.length + 2)) + 10) := hstLoad
        _ ≤ ((e tm.q₀).val + 50) * S ^ 3 + p * 500 * S ^ 3 +
              (80 * K_in ^ 2 + 20) * S ^ 3 :=
            Nat.add_le_add (Nat.add_le_add h1 hsum_sz) h2
        _ = ((e tm.q₀).val + 50 + p * 500 + 80 * K_in ^ 2 + 20) * S ^ 3 := by ring
    have hdivT : divMod2Bound (4 ^ T) ≤ 40 * (T + 1) ^ 2 := by
      rw [divMod2Bound_eq]
      have h4T : (4 ^ T).size = 2 * T + 1 := by
        have h4eq : 4 ^ T = 2 ^ (2 * T) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        rw [h4eq, Nat.size_pow]
      rw [h4T]
      nlinarith
    have hT2 : (T + 1) ^ 2 ≤ K_T ^ 2 * S ^ (2 * d_t) := by
      calc (T + 1) ^ 2 ≤ (K_T * S ^ d_t) ^ 2 := Nat.pow_le_pow_left hT_S 2
        _ = K_T ^ 2 * S ^ (2 * d_t) := by rw [mul_pow, ← pow_mul, Nat.mul_comm d_t 2]
    have hS2_le : S ^ 2 ≤ S ^ (2 * d_t + 2) := Nat.pow_le_pow_right hS_ge1 (by omega)
    have hS2d_le : S ^ (2 * d_t) ≤ S ^ (2 * d_t + 2) := Nat.pow_le_pow_right hS_ge1 (by omega)
    have hS_2d2 : 1 ≤ S ^ (2 * d_t + 2) := Nat.one_le_pow _ _ hS_ge1
    have hM_S : M_step + 2 ≤ K_M * S ^ (2 * d_t + 2) := by
      have hdivT_S : divMod2Bound (4 ^ T) ≤ 40 * K_T ^ 2 * S ^ (2 * d_t + 2) := by
        have h1 : 40 * (T + 1) ^ 2 ≤ 40 * (K_T ^ 2 * S ^ (2 * d_t)) :=
          Nat.mul_le_mul_left 40 hT2
        have h2 : 40 * K_T ^ 2 * S ^ (2 * d_t) ≤ 40 * K_T ^ 2 * S ^ (2 * d_t + 2) :=
          Nat.mul_le_mul_left (40 * K_T ^ 2) hS2d_le
        calc divMod2Bound (4 ^ T) ≤ 40 * (T + 1) ^ 2 := hdivT
          _ ≤ 40 * (K_T ^ 2 * S ^ (2 * d_t)) := h1
          _ = 40 * K_T ^ 2 * S ^ (2 * d_t) := by ring
          _ ≤ 40 * K_T ^ 2 * S ^ (2 * d_t + 2) := h2
      have hk_term : k * (2 * divMod2Bound (4 ^ T) + 16) ≤
          (100 * (k + 1) * K_T ^ 2 + 16 * k) * S ^ (2 * d_t + 2) := by
        have hinner : 2 * divMod2Bound (4 ^ T) + 16 ≤
            (80 * K_T ^ 2 + 16) * S ^ (2 * d_t + 2) := by
          have ha : 16 ≤ 16 * S ^ (2 * d_t + 2) := by omega
          have h2T : 2 * divMod2Bound (4 ^ T) ≤ 2 * (40 * K_T ^ 2 * S ^ (2 * d_t + 2)) :=
            Nat.mul_le_mul_left 2 hdivT_S
          calc 2 * divMod2Bound (4 ^ T) + 16
              ≤ 2 * (40 * K_T ^ 2 * S ^ (2 * d_t + 2)) + 16 * S ^ (2 * d_t + 2) :=
                Nat.add_le_add h2T ha
            _ = (80 * K_T ^ 2 + 16) * S ^ (2 * d_t + 2) := by ring
        have hmul := Nat.mul_le_mul_left k hinner
        have hk80 : k * (80 * K_T ^ 2 + 16) ≤ 100 * (k + 1) * K_T ^ 2 + 16 * k := by
          have hk1 : k * (80 * K_T ^ 2) ≤ 100 * (k + 1) * K_T ^ 2 := by
            rw [← mul_assoc]
            exact Nat.mul_le_mul_right (K_T ^ 2) (by omega)
          calc k * (80 * K_T ^ 2 + 16) = k * (80 * K_T ^ 2) + 16 * k := by ring
            _ ≤ 100 * (k + 1) * K_T ^ 2 + 16 * k := by omega
        calc k * (2 * divMod2Bound (4 ^ T) + 16)
            ≤ k * ((80 * K_T ^ 2 + 16) * S ^ (2 * d_t + 2)) := hmul
          _ = k * (80 * K_T ^ 2 + 16) * S ^ (2 * d_t + 2) := by rw [← mul_assoc]
          _ ≤ (100 * (k + 1) * K_T ^ 2 + 16 * k) * S ^ (2 * d_t + 2) :=
              Nat.mul_le_mul_right (S ^ (2 * d_t + 2)) hk80
      have hin_term : 2 * divMod2Bound (4 ^ (input.length + 2)) + 40 ≤
          (80 * K_in ^ 2 + 40) * S ^ (2 * d_t + 2) := by
        have h2in : 2 * divMod2Bound (4 ^ (input.length + 2)) ≤ 80 * K_in ^ 2 * S ^ 2 := by
          calc 2 * divMod2Bound (4 ^ (input.length + 2))
              ≤ 2 * (40 * K_in ^ 2 * S ^ 2) := Nat.mul_le_mul_left 2 hdivIn
            _ = 80 * K_in ^ 2 * S ^ 2 := by ring
        have h1 : 80 * K_in ^ 2 * S ^ 2 ≤ 80 * K_in ^ 2 * S ^ (2 * d_t + 2) :=
          Nat.mul_le_mul_left _ hS2_le
        have h2 : 40 ≤ 40 * S ^ (2 * d_t + 2) := by omega
        calc 2 * divMod2Bound (4 ^ (input.length + 2)) + 40
            ≤ 80 * K_in ^ 2 * S ^ (2 * d_t + 2) + 40 * S ^ (2 * d_t + 2) :=
              Nat.add_le_add (h2in.trans h1) h2
          _ = (80 * K_in ^ 2 + 40) * S ^ (2 * d_t + 2) := by ring
      have hc1 : 10 * (Fintype.card State + 1) ^ 2 + 35 + k * 35 ≤
          (10 * (Fintype.card State + 1) ^ 2 + 35 * k + 35) * S ^ (2 * d_t + 2) := by
        have heq : 10 * (Fintype.card State + 1) ^ 2 + 35 + k * 35 =
            10 * (Fintype.card State + 1) ^ 2 + 35 * k + 35 := by ring
        rw [heq]
        exact Nat.le_mul_of_pos_right _ (pow_pos hS_ge1 _)
      have hc2 : 4 + (Fintype.card State + 2) + 2 ≤
          (Fintype.card State + 10) * S ^ (2 * d_t + 2) :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (pow_pos hS_ge1 _))
      dsimp only [M_step, K_M]
      calc 10 * (Fintype.card State + 1) ^ 2 + 35 + k * 35 +
              (k * (2 * divMod2Bound (4 ^ T) + 16) +
                (2 * divMod2Bound (4 ^ (input.length + 2)) + 40) + 4 +
                (Fintype.card State + 2)) + 2
          = (10 * (Fintype.card State + 1) ^ 2 + 35 + k * 35) +
              (k * (2 * divMod2Bound (4 ^ T) + 16) +
                (2 * divMod2Bound (4 ^ (input.length + 2)) + 40) +
                (4 + (Fintype.card State + 2) + 2)) := by ring
        _ ≤ (10 * (Fintype.card State + 1) ^ 2 + 35 * k + 35) * S ^ (2 * d_t + 2) +
              ((100 * (k + 1) * K_T ^ 2 + 16 * k) * S ^ (2 * d_t + 2) +
                (80 * K_in ^ 2 + 40) * S ^ (2 * d_t + 2) +
                (Fintype.card State + 10) * S ^ (2 * d_t + 2)) :=
              Nat.add_le_add hc1 (Nat.add_le_add (Nat.add_le_add hk_term hin_term) hc2)
        _ = (10 * (Fintype.card State + 1) ^ 2 + 51 * k + 100 * (k + 1) * K_T ^ 2 +
                80 * K_in ^ 2 + Fintype.card State + 85) * S ^ (2 * d_t + 2) := by ring
        _ ≤ (10 * (Fintype.card State + 1) ^ 2 + 100 * k + 100 * (k + 1) * K_T ^ 2 +
                100 * K_in ^ 2 + Fintype.card State + 105) * S ^ (2 * d_t + 2) := by
              refine Nat.mul_le_mul_right _ ?_
              omega
    have hLoop_S : stLoop ≤ (K_T * K_M) * S ^ (3 * d_t + 2) := by
      have h1 : stLoop ≤ (T + 1) * (M_step + 2) := by
        calc stLoop ≤ meas rInitTM * (M_step + 2) + 1 := hstLoop
          _ ≤ T * (M_step + 2) + (M_step + 2) := by
              have htm : meas rInitTM * (M_step + 2) ≤ T * (M_step + 2) :=
                Nat.mul_le_mul_right _ hmeas0
              omega
          _ = (T + 1) * (M_step + 2) := by ring
      calc stLoop ≤ (T + 1) * (M_step + 2) := h1
        _ ≤ (K_T * S ^ d_t) * (K_M * S ^ (2 * d_t + 2)) := Nat.mul_le_mul hT_S hM_S
        _ = (K_T * K_M) * (S ^ d_t * S ^ (2 * d_t + 2)) := by ring
        _ = (K_T * K_M) * S ^ (3 * d_t + 2) := by
          rw [← pow_add, show d_t + (2 * d_t + 2) = 3 * d_t + 2 by omega]
    have hSum_S : stLoad + stLoop ≤ (K_load + K_T * K_M) * S ^ (3 * d_t + 3) := by
      have h1 : S ^ 3 ≤ S ^ (3 * d_t + 3) :=
        Nat.pow_le_pow_right hS_ge1 (Nat.le_add_left 3 (3 * d_t))
      have h2 : S ^ (3 * d_t + 2) ≤ S ^ (3 * d_t + 3) :=
        Nat.pow_le_pow_right hS_ge1 (Nat.le_succ (3 * d_t + 2))
      have ha : stLoad ≤ K_load * S ^ (3 * d_t + 3) :=
        hLoad_S.trans (Nat.mul_le_mul_left K_load h1)
      have hb : stLoop ≤ (K_T * K_M) * S ^ (3 * d_t + 3) :=
        hLoop_S.trans (Nat.mul_le_mul_left (K_T * K_M) h2)
      calc stLoad + stLoop ≤ K_load * S ^ (3 * d_t + 3) + (K_T * K_M) * S ^ (3 * d_t + 3) :=
          Nat.add_le_add ha hb
        _ = (K_load + K_T * K_M) * S ^ (3 * d_t + 3) := by ring
    have hK_pow : K_load + K_T * K_M ≤ S ^ (K_load + K_T * K_M) :=
      le_trans (Nat.lt_two_pow_self (n := K_load + K_T * K_M)).le
        (Nat.pow_le_pow_left hS_ge2 (K_load + K_T * K_M))
    calc stLoad + stLoop
        ≤ (K_load + K_T * K_M) * S ^ (3 * d_t + 3) := hSum_S
      _ ≤ S ^ (K_load + K_T * K_M) * S ^ (3 * d_t + 3) :=
          Nat.mul_le_mul_right (S ^ (3 * d_t + 3)) hK_pow
      _ = S ^ c := by
          have hcexp : (K_load + K_T * K_M) + (3 * d_t + 3) = c := by dsimp only [c]; ring
          rw [← pow_add, hcexp]
  have hInitEq : rmInit (k := regDim p k) y = ⟨0, (rmInit y).regs⟩ :=
    RMState.ext (rmInit_pc y) rfl
  have hRel' : rmRun prog (rmInit y) (stLoad + stLoop) = ⟨mainBlock.length, rEnd⟩ := by
    rw [hInitEq]; exact hRel
  rw [rmRun_eq_of_halt prog (rmInit y) hTotal_le (by rw [hRel']; exact hhlt_pc), hRel']
  exact ⟨hOutVal, hhlt_pc⟩

end CompilerInternal

/-- Any function `(Fin p → ℕ) → ℕ` computable in polynomial time on multi-tape Turing machines
(`encPi encNat` to `encNat`) is computable in polynomial time on a register machine. -/
theorem rmComputableInPolyTime_of_computableInPolyTime {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : ComputableInPolyTime f (encPi encNat) encNat) :
    RMComputableInPolyTime f := by
  obtain ⟨t, _, ht, _, k, State, hFin, tm, htm⟩ := hf
  obtain ⟨c_t, d_t, hle_t⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨c, prog, hcomp⟩ := rmComputesInTime_of_tm_bound (p := p) tm f c_t d_t fun y => by
    have hy := htm y
    have hhalt : (tm.runFrom (tm.initCfg (encPi encNat y))
        (c_t * ((encPi encNat y).length + 1) ^ d_t)).Halted :=
      hy.2.1 (MultiTapeNTM.ComputationPath.ofDeterministic tm (encPi encNat y)
        (c_t * ((encPi encNat y).length + 1) ^ d_t)) (hle_t _)
    obtain ⟨u, hu, hout⟩ := hy.1
    refine ⟨hhalt, ?_⟩
    rcases le_total u (c_t * ((encPi encNat y).length + 1) ^ d_t) with hle | hle
    · rw [runFrom_eq_of_halt tm (tm.initCfg (encPi encNat y)) hle hu, hout]
    · rw [← runFrom_eq_of_halt tm (tm.initCfg (encPi encNat y)) hle hhalt, hout]
  exact ⟨regDim p k, by simp [regDim_eq]; omega, prog, c, hcomp⟩

end Papers.lipics_mfcs_2019_23
