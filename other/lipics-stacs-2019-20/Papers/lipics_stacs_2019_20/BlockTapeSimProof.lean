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

public import Papers.lipics_stacs_2019_20.BlockTapeSim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness and Completeness of the `HalfTapeNTM` to `BinaryNTM` Compiler

This module completes the simulation proof for `halfToBinaryNTM` from `BlockTapeSim`:
* `detPath_localAct_halt` and `detPath_localAct_cont`: deterministic macro simulation of every
  `HalfAction.localAct`,
* `halfToBinaryNTM_forward`: any `k`-step halting run of `H : HalfTapeNTM Q Γ` yields a halting run
  of `halfToBinaryNTM H` in `≤ 60 * (blockWidth Γ + 1) * (k + 1) ^ 2` steps,
* `halfToBinaryNTM_backward`: any halting run of `halfToBinaryNTM H` reflects to a halting run of
  `H`,
* `halfToBinaryNTM_longevity`: preservation of longevity guards from `HalfTapeNTM` to `BinaryNTM`.
-/

public section

namespace Papers.lipics_stacs_2019_20

section BlockTapeProof

variable {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Γ]

omit [DecidableEq Γ] in
private theorem blockTapeRel_set {raw : ℤ → Bool} {cells : List Γ} {head rawPos : ℕ}
    {tape : ℤ → Bool} (hhead : head < cells.length)
    (hrel : BlockTapeRel raw cells rawPos tape) (w : Γ) :
    BlockTapeRel raw (cells.set head w) rawPos
      (writeBlockTape tape (blockHeadPos Γ rawPos head) (some (some w))) := by
  let b := blockWidth Γ
  have hbpos : 0 < b := blockWidth_pos Γ
  constructor
  · intro i hi
    have hout : i < blockHeadPos Γ rawPos head ∨ blockHeadPos Γ rawPos head + (b : ℤ) ≤ i := by
      right
      simp only [blockHeadPos_val, b]
      have hmul : (1 : ℤ) * (b : ℤ) ≤ ((head + 2 : ℕ) : ℤ) * (b : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
    rw [writeBlockTape_out tape _ _ hout]
    exact hrel.raw_ok i hi
  · intro j
    have hjlt := j.isLt
    have hout : (rawPos : ℤ) - (b : ℤ) + (j.val : ℤ) < blockHeadPos Γ rawPos head ∨
        blockHeadPos Γ rawPos head + (b : ℤ) ≤ (rawPos : ℤ) - (b : ℤ) + (j.val : ℤ) := by
      right
      simp only [blockHeadPos_val, b]
      have hmul : (2 : ℤ) * (b : ℤ) ≤ ((head + 2 : ℕ) : ℤ) * (b : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
    rw [writeBlockTape_out tape _ _ hout]
    exact hrel.rightWall_ok j
  · intro k hk j
    have hklen : k < cells.length := by simpa using hk
    have hjlt := j.isLt
    by_cases hkh : k = head
    · subst hkh
      simpa [blockHeadPos_val, b] using
        writeBlockTape_in tape (blockHeadPos Γ rawPos k) (some (some w)) j
    · have hout : (rawPos : ℤ) - ((k + 2 : ℕ) : ℤ) * (b : ℤ) + (j.val : ℤ) <
            blockHeadPos Γ rawPos head ∨
          blockHeadPos Γ rawPos head + (b : ℤ) ≤
            (rawPos : ℤ) - ((k + 2 : ℕ) : ℤ) * (b : ℤ) + (j.val : ℤ) := by
        simp only [blockHeadPos_val, b]
        rcases Nat.lt_or_gt_of_ne hkh with hlt | hgt
        · right
          have hle : ((k + 2 : ℕ) : ℤ) + 1 ≤ ((head + 2 : ℕ) : ℤ) := by omega
          have hmul : (((k + 2 : ℕ) : ℤ) + 1) * (b : ℤ) ≤ ((head + 2 : ℕ) : ℤ) * (b : ℤ) :=
            mul_le_mul_of_nonneg_right hle (by omega)
          linarith
        · left
          have hle : ((head + 2 : ℕ) : ℤ) + 1 ≤ ((k + 2 : ℕ) : ℤ) := by omega
          have hmul : (((head + 2 : ℕ) : ℤ) + 1) * (b : ℤ) ≤ ((k + 2 : ℕ) : ℤ) * (b : ℤ) :=
            mul_le_mul_of_nonneg_right hle (by omega)
          linarith
      rw [writeBlockTape_out tape _ _ hout]
      have hget : (cells.set head w)[k]'hk = cells[k]'hklen :=
        List.getElem_set_ne (Ne.symm hkh) hk
      rw [hget]
      exact hrel.cells_ok k hklen j
  · intro j
    have hjlt := j.isLt
    have hout : (rawPos : ℤ) - (((cells.set head w).length + 2 : ℕ) : ℤ) * (b : ℤ) + (j.val : ℤ) <
          blockHeadPos Γ rawPos head ∨
        blockHeadPos Γ rawPos head + (b : ℤ) ≤
          (rawPos : ℤ) - (((cells.set head w).length + 2 : ℕ) : ℤ) * (b : ℤ) + (j.val : ℤ) := by
      left
      simp only [blockHeadPos_val, List.length_set, b]
      have hle : ((head + 2 : ℕ) : ℤ) + 1 ≤ ((cells.length + 2 : ℕ) : ℤ) := by omega
      have hmul : (((head + 2 : ℕ) : ℤ) + 1) * (b : ℤ) ≤ ((cells.length + 2 : ℕ) : ℤ) * (b : ℤ) :=
        mul_le_mul_of_nonneg_right hle (by omega)
      linarith
    rw [writeBlockTape_out tape _ _ hout]
    simpa only [List.length_set] using hrel.leftWall_ok j

omit [DecidableEq Γ] in
private theorem blockTapeRel_extend {raw : ℤ → Bool} {cells : List Γ} {rawPos : ℕ}
    {tape : ℤ → Bool} (hrel : BlockTapeRel raw cells rawPos tape) (blank : Γ) :
    BlockTapeRel raw (cells ++ [blank]) rawPos
      (writeBlockTape
        (writeBlockTape tape (blockHeadPos Γ rawPos cells.length) (some (some blank)))
        (blockHeadPos Γ rawPos (cells.length + 1)) (none : BlockSym Γ)) := by
  let b := blockWidth Γ
  have hbpos : 0 < b := blockWidth_pos Γ
  let p1 := blockHeadPos Γ rawPos cells.length
  let p2 := blockHeadPos Γ rawPos (cells.length + 1)
  let t1 := writeBlockTape tape p1 (some (some blank))
  constructor
  · intro i hi
    have h2 : i < p2 ∨ p2 + (b : ℤ) ≤ i := by
      right; simp only [p2, blockHeadPos_val, b]
      have hmul : (1 : ℤ) * (b : ℤ) ≤ ((cells.length + 1 + 2 : ℕ) : ℤ) * (b : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
    have h1 : i < p1 ∨ p1 + (b : ℤ) ≤ i := by
      right; simp only [p1, blockHeadPos_val, b]
      have hmul : (1 : ℤ) * (b : ℤ) ≤ ((cells.length + 2 : ℕ) : ℤ) * (b : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
    rw [writeBlockTape_out t1 p2 none h2]
    dsimp only [t1]
    rw [writeBlockTape_out tape p1 _ h1]
    exact hrel.raw_ok i hi
  · intro j
    have hjlt := j.isLt
    have h2 : (rawPos : ℤ) - (b : ℤ) + (j.val : ℤ) < p2 ∨
        p2 + (b : ℤ) ≤ (rawPos : ℤ) - (b : ℤ) + (j.val : ℤ) := by
      right; simp only [p2, blockHeadPos_val, b]
      have hmul : (2 : ℤ) * (b : ℤ) ≤ ((cells.length + 1 + 2 : ℕ) : ℤ) * (b : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
    have h1 : (rawPos : ℤ) - (b : ℤ) + (j.val : ℤ) < p1 ∨
        p1 + (b : ℤ) ≤ (rawPos : ℤ) - (b : ℤ) + (j.val : ℤ) := by
      right; simp only [p1, blockHeadPos_val, b]
      have hmul : (2 : ℤ) * (b : ℤ) ≤ ((cells.length + 2 : ℕ) : ℤ) * (b : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
    rw [writeBlockTape_out t1 p2 none h2]
    dsimp only [t1]
    rw [writeBlockTape_out tape p1 _ h1]
    exact hrel.rightWall_ok j
  · intro k hk j
    have hklen : k ≤ cells.length := by simp at hk; omega
    have hjlt := j.isLt
    have h2 : (rawPos : ℤ) - ((k + 2 : ℕ) : ℤ) * (b : ℤ) + (j.val : ℤ) < p2 ∨
        p2 + (b : ℤ) ≤ (rawPos : ℤ) - ((k + 2 : ℕ) : ℤ) * (b : ℤ) + (j.val : ℤ) := by
      right; simp only [p2, blockHeadPos_val, b]
      have hle : ((k + 2 : ℕ) : ℤ) + 1 ≤ ((cells.length + 1 + 2 : ℕ) : ℤ) := by omega
      have hmul : (((k + 2 : ℕ) : ℤ) + 1) * (b : ℤ) ≤
          ((cells.length + 1 + 2 : ℕ) : ℤ) * (b : ℤ) :=
        mul_le_mul_of_nonneg_right hle (by omega)
      linarith
    rw [writeBlockTape_out t1 p2 none h2]
    by_cases hkeq : k = cells.length
    · subst hkeq
      simpa [t1, p1, blockHeadPos_val, b] using writeBlockTape_in tape p1 (some (some blank)) j
    · have hklt : k < cells.length := by omega
      have h1 : (rawPos : ℤ) - ((k + 2 : ℕ) : ℤ) * (b : ℤ) + (j.val : ℤ) < p1 ∨
          p1 + (b : ℤ) ≤ (rawPos : ℤ) - ((k + 2 : ℕ) : ℤ) * (b : ℤ) + (j.val : ℤ) := by
        right; simp only [p1, blockHeadPos_val, b]
        have hle : ((k + 2 : ℕ) : ℤ) + 1 ≤ ((cells.length + 2 : ℕ) : ℤ) := by omega
        have hmul : (((k + 2 : ℕ) : ℤ) + 1) * (b : ℤ) ≤ ((cells.length + 2 : ℕ) : ℤ) * (b : ℤ) :=
          mul_le_mul_of_nonneg_right hle (by omega)
        linarith
      dsimp only [t1]
      rw [writeBlockTape_out tape p1 _ h1, List.getElem_append_left hklt]
      exact hrel.cells_ok k hklt j
  · intro j
    have hp : (rawPos : ℤ) - (((cells ++ [blank]).length + 2 : ℕ) : ℤ) * (b : ℤ) + (j.val : ℤ) =
        p2 + (j.val : ℤ) := by
      simp only [p2, blockHeadPos_val, List.length_append, List.length_singleton, b]
    rw [hp]
    exact writeBlockTape_in t1 p2 none j

/-- Deterministic simulation of a halting `HalfAction.localAct` (`next = none`). -/
theorem detPath_localAct_halt (H : HalfTapeNTM Q Γ) (tape : ℤ → Bool) (pos : ℤ)
    (w : Γ) (dir : TMDir) :
    (halfToBinaryNTM H).DetPath (2 * blockWidth Γ + 1)
      (bCfg H (some (.writeFwd ⟨0, blockWidth_pos Γ⟩ (some (some w)) (.afterWrite dir none)))
        tape pos)
      (bCfg H none (writeBlockTape tape pos (some (some w))) pos) := by
  have hw := detPath_writeBlock H (.afterWrite dir none) tape pos (some (some w))
  have hh : (halfToBinaryNTM H).DetPath 1
      (bCfg H (some (.exec (.afterWrite dir none))) (writeBlockTape tape pos (some (some w))) pos)
      (bCfg H none (writeBlockTape tape pos (some (some w))) pos) :=
    ofFintype_detPath_stay (by simp)
  exact hw.trans hh

/-- Deterministic simulation of a non-halting `HalfAction.localAct` (`next = some q'`). -/
theorem detPath_localAct_cont (H : HalfTapeNTM Q Γ) (u : List Bool) (raw : ℤ → Bool)
    (q q' : Q) (cells : List Γ) (head rawPos : ℕ) (hhead : head < cells.length)
    (tape : ℤ → Bool) (hrel : BlockTapeRel raw cells rawPos tape)
    (w : Γ) (dir : TMDir) :
    let c' := (HalfAction.localAct w dir (some q')).apply H u ⟨some q, cells, head, rawPos⟩
    ∃ s ≤ 12 * blockWidth Γ + 16,
      ∃ tape',
        (halfToBinaryNTM H).DetPath s
          (bCfg H (some (.writeFwd ⟨0, blockWidth_pos Γ⟩ (some (some w))
            (.afterWrite dir (some q')))) tape (blockHeadPos Γ rawPos head))
          (bCfg H (some (.ready q')) tape' (blockHeadPos Γ c'.rawPos c'.head)) ∧
        BlockTapeRel raw c'.cells c'.rawPos tape' := by
  dsimp only
  let b := blockWidth Γ
  have hbpos : 0 < b := blockWidth_pos Γ
  let t1 := writeBlockTape tape (blockHeadPos Γ rawPos head) (some (some w))
  have hrel1 : BlockTapeRel raw (cells.set head w) rawPos t1 := blockTapeRel_set hhead hrel w
  have hw := detPath_writeBlock H (.afterWrite dir (some q')) tape (blockHeadPos Γ rawPos head)
    (some (some w))
  cases dir with
  | stay =>
    have h1 : (halfToBinaryNTM H).DetPath 1
        (bCfg H (some (.exec (.afterWrite .stay (some q')))) t1 (blockHeadPos Γ rawPos head))
        (bCfg H (some (.ready q')) t1 (blockHeadPos Γ rawPos head)) :=
      ofFintype_detPath_stay (by simp)
    exact ⟨_, by omega, t1, hw.trans h1, hrel1⟩
  | right =>
    have h1 : (halfToBinaryNTM H).DetPath 1
        (bCfg H (some (.exec (.afterWrite .right (some q')))) t1 (blockHeadPos Γ rawPos head))
        (bCfg H (some (.moveR ⟨b, by omega⟩ (.readNow (.checkRight q')))) t1
          (blockHeadPos Γ rawPos head)) :=
      ofFintype_detPath_stay (by simp [b])
    have h2 := detPath_moveR H ⟨b, by omega⟩ (.readNow (.checkRight q')) t1
      (blockHeadPos Γ rawPos head)
    cases head with
    | zero =>
      have hp : blockHeadPos Γ rawPos 0 + (b : ℤ) = (rawPos : ℤ) - b := by
        simp [blockHeadPos_val, b]; ring
      rw [hp] at h2
      have h3 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.readNow (.checkRight q')))) t1 ((rawPos : ℤ) - b))
          (bCfg H (some (.readFwd ⟨0, hbpos⟩ (fun _ => false) (.checkRight q'))) t1
            ((rawPos : ℤ) - b)) :=
        ofFintype_detPath_stay (by simp)
      have h4 := detPath_readBlock H (.checkRight q') t1 ((rawPos : ℤ) - b) (some none)
        hrel1.rightWall_ok
      have h5 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.execRead (some none) (.checkRight q'))) t1 ((rawPos : ℤ) - b))
          (bCfg H (some (.moveL ⟨b, by omega⟩ (.enterReady q'))) t1 ((rawPos : ℤ) - b)) :=
        ofFintype_detPath_stay (by simp [b])
      have h6 := detPath_moveL H ⟨b, by omega⟩ (.enterReady q') t1 ((rawPos : ℤ) - b)
      have hp2 : (rawPos : ℤ) - (b : ℤ) - (b : ℤ) = blockHeadPos Γ rawPos 0 := by
        simp [blockHeadPos_val, b]; ring
      rw [hp2] at h6
      have h7 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.enterReady q'))) t1 (blockHeadPos Γ rawPos 0))
          (bCfg H (some (.ready q')) t1 (blockHeadPos Γ rawPos 0)) :=
        ofFintype_detPath_stay (by simp)
      exact ⟨_, by omega, t1,
        ((((((hw.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7, hrel1⟩
    | succ h =>
      have hp : blockHeadPos Γ rawPos (h + 1) + (b : ℤ) = blockHeadPos Γ rawPos h := by
        simp [blockHeadPos_val, b]; ring
      rw [hp] at h2
      have h3 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.readNow (.checkRight q')))) t1 (blockHeadPos Γ rawPos h))
          (bCfg H (some (.readFwd ⟨0, hbpos⟩ (fun _ => false) (.checkRight q'))) t1
            (blockHeadPos Γ rawPos h)) :=
        ofFintype_detPath_stay (by simp)
      have hhlt : h < (cells.set (h + 1) w).length := by simp; omega
      have h4 := detPath_readBlock H (.checkRight q') t1 (blockHeadPos Γ rawPos h)
        (some (some ((cells.set (h + 1) w)[h]'hhlt))) (hrel1.cells_ok h hhlt)
      have h5 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.execRead (some (some ((cells.set (h + 1) w)[h]'hhlt))) (.checkRight q')))
            t1 (blockHeadPos Γ rawPos h))
          (bCfg H (some (.ready q')) t1 (blockHeadPos Γ rawPos h)) :=
        ofFintype_detPath_stay (by simp)
      exact ⟨_, by omega, t1, ((((hw.trans h1).trans h2).trans h3).trans h4).trans h5, hrel1⟩
  | left =>
    have h1 : (halfToBinaryNTM H).DetPath 1
        (bCfg H (some (.exec (.afterWrite .left (some q')))) t1 (blockHeadPos Γ rawPos head))
        (bCfg H (some (.moveL ⟨b, by omega⟩ (.readNow (.checkLeft q')))) t1
          (blockHeadPos Γ rawPos head)) :=
      ofFintype_detPath_stay (by simp [b])
    have h2 := detPath_moveL H ⟨b, by omega⟩ (.readNow (.checkLeft q')) t1
      (blockHeadPos Γ rawPos head)
    have hp : blockHeadPos Γ rawPos head - (b : ℤ) = blockHeadPos Γ rawPos (head + 1) := by
      simp [blockHeadPos_val, b]; ring
    rw [hp] at h2
    have h3 : (halfToBinaryNTM H).DetPath 1
        (bCfg H (some (.exec (.readNow (.checkLeft q')))) t1 (blockHeadPos Γ rawPos (head + 1)))
        (bCfg H (some (.readFwd ⟨0, hbpos⟩ (fun _ => false) (.checkLeft q'))) t1
          (blockHeadPos Γ rawPos (head + 1))) :=
      ofFintype_detPath_stay (by simp)
    by_cases hlt : head + 1 < (cells.set head w).length
    · have h4 := detPath_readBlock H (.checkLeft q') t1 (blockHeadPos Γ rawPos (head + 1))
        (some (some ((cells.set head w)[head + 1]'hlt))) (hrel1.cells_ok (head + 1) hlt)
      have h5 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.execRead (some (some ((cells.set head w)[head + 1]'hlt)))
            (.checkLeft q'))) t1 (blockHeadPos Γ rawPos (head + 1)))
          (bCfg H (some (.ready q')) t1 (blockHeadPos Γ rawPos (head + 1))) :=
        ofFintype_detPath_stay (by simp)
      refine ⟨_, by omega, t1, ((((hw.trans h1).trans h2).trans h3).trans h4).trans h5, ?_⟩
      have hlt' : head + 1 < cells.length := by simpa using hlt
      simpa [hlt'] using hrel1
    · have heq : head + 1 = (cells.set head w).length := by simp at hlt ⊢; omega
      have hlw : ∀ j : Fin b,
          t1 (blockHeadPos Γ rawPos (head + 1) + j.val) = encodeBlock (none : BlockSym Γ) j :=
        fun j => by simpa [heq, blockHeadPos_val, b] using hrel1.leftWall_ok j
      have h4 := detPath_readBlock H (.checkLeft q') t1 (blockHeadPos Γ rawPos (head + 1))
        (none : BlockSym Γ) hlw
      have h5 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.execRead (none : BlockSym Γ) (.checkLeft q'))) t1
            (blockHeadPos Γ rawPos (head + 1)))
          (bCfg H (some (.writeFwd ⟨0, hbpos⟩ (some (some H.blank)) (.extMoveLeft q'))) t1
            (blockHeadPos Γ rawPos (head + 1))) :=
        ofFintype_detPath_stay (by simp)
      let t2 := writeBlockTape t1 (blockHeadPos Γ rawPos (head + 1)) (some (some H.blank))
      have h6 := detPath_writeBlock H (.extMoveLeft q') t1 (blockHeadPos Γ rawPos (head + 1))
        (some (some H.blank))
      have h7 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.extMoveLeft q'))) t2 (blockHeadPos Γ rawPos (head + 1)))
          (bCfg H (some (.moveL ⟨b, by omega⟩ (.extWriteLeft q'))) t2
            (blockHeadPos Γ rawPos (head + 1))) :=
        ofFintype_detPath_stay (by simp [b])
      have h8 := detPath_moveL H ⟨b, by omega⟩ (.extWriteLeft q') t2
        (blockHeadPos Γ rawPos (head + 1))
      have hp2 : blockHeadPos Γ rawPos (head + 1) - (b : ℤ) =
          blockHeadPos Γ rawPos (head + 2) := by
        simp [blockHeadPos_val, b]; ring
      rw [hp2] at h8
      have h9 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.extWriteLeft q'))) t2 (blockHeadPos Γ rawPos (head + 2)))
          (bCfg H (some (.writeFwd ⟨0, hbpos⟩ (none : BlockSym Γ) (.extReturn q'))) t2
            (blockHeadPos Γ rawPos (head + 2))) :=
        ofFintype_detPath_stay (by simp)
      let t3 := writeBlockTape t2 (blockHeadPos Γ rawPos (head + 2)) (none : BlockSym Γ)
      have h10 := detPath_writeBlock H (.extReturn q') t2 (blockHeadPos Γ rawPos (head + 2))
        (none : BlockSym Γ)
      have h11 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.extReturn q'))) t3 (blockHeadPos Γ rawPos (head + 2)))
          (bCfg H (some (.moveR ⟨b, by omega⟩ (.enterReady q'))) t3
            (blockHeadPos Γ rawPos (head + 2))) :=
        ofFintype_detPath_stay (by simp [b])
      have h12 := detPath_moveR H ⟨b, by omega⟩ (.enterReady q') t3
        (blockHeadPos Γ rawPos (head + 2))
      have hp3 : blockHeadPos Γ rawPos (head + 2) + (b : ℤ) =
          blockHeadPos Γ rawPos (head + 1) := by
        simp [blockHeadPos_val, b]; ring
      rw [hp3] at h12
      have h13 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.enterReady q'))) t3 (blockHeadPos Γ rawPos (head + 1)))
          (bCfg H (some (.ready q')) t3 (blockHeadPos Γ rawPos (head + 1))) :=
        ofFintype_detPath_stay (by simp)
      have hpath := (((((((((((hw.trans h1).trans h2).trans h3).trans h4).trans h5).trans
        h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12
      refine ⟨_, by omega, t3, hpath.trans h13, ?_⟩
      have hext := blockTapeRel_extend hrel1 H.blank
      have heq2 : (cells.set head w).length + 1 = head + 2 := by omega
      simpa only [HalfAction.apply_localAct_left, heq, Nat.lt_irrefl, ↓reduceIte,
        t3, t2, heq2] using hext

/-- Deterministic transition from `.ready q` to `.dispatch q (cells.getD head H.blank)`. -/
theorem detPath_ready_to_dispatch (H : HalfTapeNTM Q Γ) (raw : ℤ → Bool)
    (q : Q) (cells : List Γ) (head rawPos : ℕ) (hhead : head < cells.length)
    (tape : ℤ → Bool) (hrel : BlockTapeRel raw cells rawPos tape) :
    (halfToBinaryNTM H).DetPath (2 * blockWidth Γ + 2)
      (bCfg H (some (.ready q)) tape (blockHeadPos Γ rawPos head))
      (bCfg H (some (.dispatch q (cells.getD head H.blank))) tape
        (blockHeadPos Γ rawPos head)) := by
  let b := blockWidth Γ
  have hbpos : 0 < b := blockWidth_pos Γ
  have hget : cells.getD head H.blank = cells[head]'hhead := by
    simp [List.getD_eq_getElem?_getD, hhead]
  have h1 : (halfToBinaryNTM H).DetPath 1
      (bCfg H (some (.ready q)) tape (blockHeadPos Γ rawPos head))
      (bCfg H (some (.readFwd ⟨0, hbpos⟩ (fun _ => false) (.afterRead q))) tape
        (blockHeadPos Γ rawPos head)) :=
    ofFintype_detPath_stay (by simp)
  have h2 := detPath_readBlock H (.afterRead q) tape (blockHeadPos Γ rawPos head)
    (some (some (cells[head]'hhead))) (hrel.cells_ok head hhead)
  have h3 : (halfToBinaryNTM H).DetPath 1
      (bCfg H (some (.execRead (some (some (cells[head]'hhead))) (.afterRead q))) tape
        (blockHeadPos Γ rawPos head))
      (bCfg H (some (.dispatch q (cells[head]'hhead))) tape (blockHeadPos Γ rawPos head)) :=
    ofFintype_detPath_stay (by simp)
  rw [hget]
  have htot : 1 + 2 * b + 1 = 2 * b + 2 := by omega
  rw [← htot]
  exact (h1.trans h2).trans h3

/-- Forward simulation from any valid `HalfCfg` with `BlockTapeRel` to a halted `BinaryNTM`
state. -/
private theorem halfToBinaryNTM_forward_aux (H : HalfTapeNTM Q Γ) (u : List Bool) :
    let raw : ℤ → Bool := fun i => if 0 ≤ i then u.getD i.toNat false else false
    ∀ (k : ℕ) (q : Q) (cells : List Γ) (head rawPos : ℕ) (tape : ℤ → Bool),
      head < cells.length →
      BlockTapeRel raw cells rawPos tape →
      H.HaltsFromIn u ⟨some q, cells, head, rawPos⟩ k →
      ∃ t ≤ k * ((12 * (cells.length + k) + 25) * blockWidth Γ +
          (18 * (cells.length + k) + 40)),
        ∃ c_end,
          (halfToBinaryNTM H).ReachesIn t
            (bCfg H (some (.ready q)) tape (blockHeadPos Γ rawPos head)) c_end ∧
          c_end.state = none := by
  intro raw k
  set b := blockWidth Γ with hb
  induction k with
  | zero =>
    intro q cells head rawPos tape _ _ ⟨c', hR, hst⟩
    cases hR
    simp at hst
  | succ k ih =>
    intro q cells head rawPos tape hhead hrel ⟨c_end, hR, hst⟩
    cases hR with
    | step hstep hrest =>
      cases hstep with
      | @mk _ _ _ _ act _ hmem =>
        have hrd := detPath_ready_to_dispatch H raw q cells head rawPos hhead tape hrel
        let g := cells.getD head H.blank
        obtain ⟨idx, hidx, hget_idx⟩ := List.getElem_of_mem hmem
        have hzip : (act, idx) ∈ (H.tr q g).zipIdx := by
          rw [List.mem_iff_getElem]
          exact ⟨idx, by simpa [g] using hidx, by simpa [g] using hget_idx⟩
        have hidx_max : idx < halfMaxAct H := lt_of_lt_of_le hidx (length_tr_le_halfMaxAct H q g)
        cases act with
        | localAct w dir next =>
          have hdisp : (halfToBinaryNTM H).Step
              (bCfg H (some (.dispatch q g)) tape (blockHeadPos Γ rawPos head))
              (bCfg H (some (.writeFwd ⟨0, blockWidth_pos Γ⟩ (some (some w))
                (.afterWrite dir next))) tape (blockHeadPos Γ rawPos head)) := by
            simp only [bCfg_val, halfToBinaryNTM_val]
            rw [ofFintype_step_iff]
            refine ⟨tape (blockHeadPos Γ rawPos head), .stay,
              some (.writeFwd ⟨0, blockWidth_pos Γ⟩ (some (some w)) (.afterWrite dir next)), ?_,
              by simp [Function.update_eq_self]⟩
            simp only [bSimTr_dispatch, List.mem_filterMap]
            exact ⟨(.localAct w dir next, idx), hzip, rfl⟩
          cases next with
          | none =>
            have hact := detPath_localAct_halt H tape (blockHeadPos Γ rawPos head) w dir
            have hreach : (halfToBinaryNTM H).ReachesIn ((2 * b + 2) + ((2 * b + 1) + 1))
                (bCfg H (some (.ready q)) tape (blockHeadPos Γ rawPos head))
                (bCfg H none (writeBlockTape tape (blockHeadPos Γ rawPos head) (some (some w)))
                  (blockHeadPos Γ rawPos head)) :=
              hrd.toReachesIn.trans (.step hdisp hact.toReachesIn)
            refine ⟨_, ?_, _, hreach, rfl⟩
            have h1 : (2 * b + 2) + ((2 * b + 1) + 1) ≤
                (12 * (cells.length + (k + 1)) + 25) * b +
                (18 * (cells.length + (k + 1)) + 40) := by
              have := Nat.mul_le_mul_right b (show 4 ≤ 12 * (cells.length + (k + 1)) + 25 by omega)
              omega
            have h2 : (12 * (cells.length + (k + 1)) + 25) * b +
                (18 * (cells.length + (k + 1)) + 40) ≤
                (k + 1) * ((12 * (cells.length + (k + 1)) + 25) * b +
                (18 * (cells.length + (k + 1)) + 40)) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
            omega
          | some q' =>
            let c' := (HalfAction.localAct w dir (some q')).apply H u ⟨some q, cells, head, rawPos⟩
            have hc'_st : c'.state = some q' := by cases dir <;> rfl
            have hc'_head : c'.head < c'.cells.length :=
              HalfAction.apply_head_lt hhead (.localAct w dir (some q'))
            have hc'_len : c'.cells.length ≤ cells.length + 1 :=
              HalfAction.apply_length_le (.localAct w dir (some q'))
            obtain ⟨s_act, hs_act, tape', hact, hrel'⟩ :=
              detPath_localAct_cont H u raw q q' cells head rawPos hhead tape hrel w dir
            rw [← hb] at hs_act
            have hrest' : H.HaltsFromIn u ⟨some q', c'.cells, c'.head, c'.rawPos⟩ k := by
              refine ⟨c_end, ?_, hst⟩
              have hceq : (⟨some q', c'.cells, c'.head, c'.rawPos⟩ : HalfCfg Q Γ) = c' := by
                rcases c' with ⟨st, cs, hd, rp⟩
                dsimp only at hc'_st
                subst hc'_st
                rfl
              rwa [hceq]
            obtain ⟨t2, ht2, c_end', hR2, hst2⟩ :=
              ih q' c'.cells c'.head c'.rawPos tape' hc'_head hrel' hrest'
            have hstep1 : (halfToBinaryNTM H).ReachesIn ((2 * b + 2) + (s_act + 1))
                (bCfg H (some (.ready q)) tape (blockHeadPos Γ rawPos head))
                (bCfg H (some (.ready q')) tape' (blockHeadPos Γ c'.rawPos c'.head)) :=
              hrd.toReachesIn.trans (.step hdisp hact.toReachesIn)
            refine ⟨_, ?_, c_end', hstep1.trans hR2, hst2⟩
            have hsum_le : c'.cells.length + k ≤ cells.length + (k + 1) := by omega
            have hmono : (12 * (c'.cells.length + k) + 25) * b +
                (18 * (c'.cells.length + k) + 40) ≤
                (12 * (cells.length + (k + 1)) + 25) * b +
                (18 * (cells.length + (k + 1)) + 40) := by
              have := Nat.mul_le_mul_right b
                (show 12 * (c'.cells.length + k) + 25 ≤ 12 * (cells.length + (k + 1)) + 25 by omega)
              omega
            have hkm := Nat.mul_le_mul_left k hmono
            have h1step : (2 * b + 2) + (s_act + 1) ≤
                (12 * (cells.length + (k + 1)) + 25) * b +
                (18 * (cells.length + (k + 1)) + 40) := by
              have := Nat.mul_le_mul_right b
                (show 14 ≤ 12 * (cells.length + (k + 1)) + 25 by omega)
              omega
            have hsucc : (k + 1) * ((12 * (cells.length + (k + 1)) + 25) * b +
                (18 * (cells.length + (k + 1)) + 40)) =
                k * ((12 * (cells.length + (k + 1)) + 25) * b +
                (18 * (cells.length + (k + 1)) + 40)) +
                ((12 * (cells.length + (k + 1)) + 25) * b +
                (18 * (cells.length + (k + 1)) + 40)) := by ring
            omega
        | pullRaw next =>
          let tag : PullTag H := (q, g, ⟨idx, hidx_max⟩)
          have hdisp : (halfToBinaryNTM H).Step
              (bCfg H (some (.dispatch q g)) tape (blockHeadPos Γ rawPos head))
              (bCfg H (some (.moveR ⟨b, by omega⟩ (.readNow (.pullSeek tag)))) tape
                (blockHeadPos Γ rawPos head)) := by
            simp only [bCfg_val, halfToBinaryNTM_val]
            rw [ofFintype_step_iff]
            refine ⟨tape (blockHeadPos Γ rawPos head), .stay,
              some (.moveR ⟨b, by omega⟩ (.readNow (.pullSeek tag))), ?_,
              by simp [Function.update_eq_self]⟩
            simp only [bSimTr_dispatch, List.mem_filterMap]
            exact ⟨(.pullRaw next, idx), hzip, by simp [hidx_max, tag, b]⟩
          obtain ⟨s_act, hs_act, tape', hact, hrel'⟩ :=
            detPath_pullRaw H raw cells head rawPos hhead tape hrel tag
          rw [← hb] at hs_act
          have hbit : raw (rawPos : ℤ) = u.getD rawPos false := by simp [raw]
          have hget' : (H.tr q g)[idx]? = some (.pullRaw next) := by
            rw [List.getElem?_eq_getElem hidx, hget_idx]
          have hnext : tag.nextState H (raw (rawPos : ℤ)) = next (u.getD rawPos false) := by
            simp only [PullTag.nextState_val, tag, hget', hbit]
          rw [hnext] at hact
          have hrest' :
              H.HaltsFromIn u ⟨some (next (u.getD rawPos false)), cells, 0, rawPos + 1⟩ k :=
            ⟨c_end, hrest, hst⟩
          obtain ⟨t2, ht2, c_end', hR2, hst2⟩ :=
            ih (next (u.getD rawPos false)) cells 0 (rawPos + 1) tape' (by omega) hrel' hrest'
          have hstep1 : (halfToBinaryNTM H).ReachesIn ((2 * b + 2) + (s_act + 1))
              (bCfg H (some (.ready q)) tape (blockHeadPos Γ rawPos head))
              (bCfg H (some (.ready (next (u.getD rawPos false)))) tape'
                (blockHeadPos Γ (rawPos + 1) 0)) :=
            hrd.toReachesIn.trans (.step hdisp hact.toReachesIn)
          refine ⟨_, ?_, c_end', hstep1.trans hR2, hst2⟩
          have hmono : (12 * (cells.length + k) + 25) * b + (18 * (cells.length + k) + 40) ≤
              (12 * (cells.length + (k + 1)) + 25) * b +
              (18 * (cells.length + (k + 1)) + 40) := by
            have := Nat.mul_le_mul_right b
              (show 12 * (cells.length + k) + 25 ≤ 12 * (cells.length + (k + 1)) + 25 by omega)
            omega
          have hkm := Nat.mul_le_mul_left k hmono
          have h1step : (2 * b + 2) + (s_act + 1) ≤
              (12 * (cells.length + (k + 1)) + 25) * b +
              (18 * (cells.length + (k + 1)) + 40) := by
            have hsum : 2 * b + (12 * cells.length + 20) * b = (12 * cells.length + 22) * b := by
              ring
            have := Nat.mul_le_mul_right b
              (show 12 * cells.length + 22 ≤ 12 * (cells.length + (k + 1)) + 25 by omega)
            omega
          have hsucc : (k + 1) * ((12 * (cells.length + (k + 1)) + 25) * b +
              (18 * (cells.length + (k + 1)) + 40)) =
              k * ((12 * (cells.length + (k + 1)) + 25) * b +
              (18 * (cells.length + (k + 1)) + 40)) +
              ((12 * (cells.length + (k + 1)) + 25) * b +
              (18 * (cells.length + (k + 1)) + 40)) := by ring
          omega

/-- Forward halting simulation with quadratic step overhead. -/
theorem halfToBinaryNTM_forward (H : HalfTapeNTM Q Γ) (u : List Bool) (k : ℕ)
    (h : H.HaltsIn u k) :
    (halfToBinaryNTM H).HaltsWithin u (80 * (blockWidth Γ + 1) * (k + 1) ^ 2) := by
  set b := blockWidth Γ with hb
  obtain ⟨s0, hs0, tape0, hstart, hrel0⟩ := detPath_startup H u
  obtain ⟨t1, ht1, c_end, hR1, hst1⟩ :=
    halfToBinaryNTM_forward_aux H u k H.q0 [H.blank] 0 0 tape0 (by simp) hrel0 h
  rw [← hb] at hs0 ht1
  refine ⟨s0 + t1, ?_, c_end, hstart.toReachesIn.trans hR1, hst1⟩
  have h1 : (12 * (1 + k) + 25) * b + (18 * (1 + k) + 40) ≤ 60 * (b + 1) * (k + 1) := by
    have : 60 * (b + 1) * (k + 1) = (60 * k + 60) * b + (60 * k + 60) := by ring
    have hb : (12 * (1 + k) + 25) * b ≤ (60 * k + 60) * b :=
      Nat.mul_le_mul_right b (by omega)
    omega
  have h2 : k * ((12 * (1 + k) + 25) * b + (18 * (1 + k) + 40)) ≤
      k * (60 * (b + 1) * (k + 1)) := Nat.mul_le_mul_left k h1
  have h3 : 10 * b + 12 ≤ 20 * (b + 1) * (k + 1) ^ 2 := by
    have : 1 ≤ (k + 1) ^ 2 := by nlinarith
    have := Nat.mul_le_mul_left (20 * (b + 1)) this
    omega
  have h4 : k * (60 * (b + 1) * (k + 1)) ≤ 60 * (b + 1) * (k + 1) ^ 2 := by
    nlinarith
  have h5 : 80 * (b + 1) * (k + 1) ^ 2 =
      20 * (b + 1) * (k + 1) ^ 2 + 60 * (b + 1) * (k + 1) ^ 2 := by ring
  simp only [List.length_singleton] at ht1
  omega

/-- Backward simulation from any `.ready q` configuration with `BlockTapeRel` by strong induction on
the remaining binary TM steps `t`. -/
private theorem halfToBinaryNTM_backward_aux (H : HalfTapeNTM Q Γ) (u : List Bool) :
    let raw : ℤ → Bool := fun i => if 0 ≤ i then u.getD i.toNat false else false
    ∀ (t : ℕ) (q : Q) (cells : List Γ) (head rawPos : ℕ) (tape : ℤ → Bool)
      (c_end : TMCfg (halfToBinaryNTM H).numStates),
      head < cells.length →
      BlockTapeRel raw cells rawPos tape →
      (halfToBinaryNTM H).ReachesIn t
        (bCfg H (some (.ready q)) tape (blockHeadPos Γ rawPos head)) c_end →
      c_end.state = none →
      ∃ k, H.HaltsFromIn u ⟨some q, cells, head, rawPos⟩ k := by
  intro raw t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro q cells head rawPos tape c_end hhead hrel hR hst
    have hrd := detPath_ready_to_dispatch H raw q cells head rawPos hhead tape hrel
    obtain ⟨hle1, hR1⟩ := hrd.split_halting hR hst
    let g := cells.getD head H.blank
    generalize hm : t - (2 * blockWidth Γ + 2) = m at hR1
    cases hR1 with
    | zero =>
      simp [bCfg_val, ofFintypeCfg_val] at hst
    | @step t_rem _ c_mid _ hdisp hR2 =>
      have ht_rem_lt : t_rem < t := by omega
      have hdisp' := (ofFintype_step_iff (s0 := BSimState.start (H := H)) (tr := bSimTr H)
        (c' := c_mid)).mp hdisp
      obtain ⟨w_bit, d_bit, s_mid, hmem_tr, rfl⟩ := hdisp'
      simp only [bSimTr_dispatch, List.mem_filterMap] at hmem_tr
      obtain ⟨⟨act, idx⟩, hzip, hopt⟩ := hmem_tr
      have hidx_len : idx < (H.tr q g).length ∧ (H.tr q g)[idx]? = some act := by
        rw [List.mem_iff_getElem] at hzip
        obtain ⟨j, hj, hget⟩ := hzip
        simp only [List.length_zipIdx] at hj
        simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hget
        obtain ⟨rfl, rfl⟩ := hget
        exact ⟨hj, List.getElem?_eq_getElem hj⟩
      have hact_mem : act ∈ H.tr q g := List.mem_of_getElem? hidx_len.2
      cases act with
      | localAct w dir next =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hopt
        obtain ⟨rfl, rfl, rfl⟩ := hopt
        simp only [Function.update_eq_self, TMDir.toInt_stay, add_zero] at hR2
        have hstepH : H.Step u ⟨some q, cells, head, rawPos⟩
            ((HalfAction.localAct w dir next).apply H u ⟨some q, cells, head, rawPos⟩) :=
          HalfTapeNTM.Step.mk hhead hact_mem
        cases next with
        | none =>
          refine ⟨1, _, .step hstepH (.zero _), ?_⟩
          cases dir <;> rfl
        | some q' =>
          obtain ⟨s_act, _, tape', hact, hrel'⟩ :=
            detPath_localAct_cont H u raw q q' cells head rawPos hhead tape hrel w dir
          obtain ⟨hle2, hR3⟩ := hact.split_halting hR2 hst
          let c' := (HalfAction.localAct w dir (some q')).apply H u ⟨some q, cells, head, rawPos⟩
          have hc'_st : c'.state = some q' := by cases dir <;> rfl
          have hc'_head : c'.head < c'.cells.length :=
            HalfAction.apply_head_lt hhead (.localAct w dir (some q'))
          obtain ⟨k', c_endH, hRH, hstH⟩ :=
            ih (t_rem - s_act) (by omega) q' c'.cells c'.head c'.rawPos tape' c_end hc'_head hrel'
              hR3 hst
          have hceq : (⟨some q', c'.cells, c'.head, c'.rawPos⟩ : HalfCfg Q Γ) = c' := by
            rcases c' with ⟨st, cs, hd, rp⟩
            dsimp only at hc'_st
            subst hc'_st
            rfl
          rw [hceq] at hRH
          exact ⟨k' + 1, c_endH, .step hstepH hRH, hstH⟩
      | pullRaw next =>
        split_ifs at hopt with hlt_max
        simp only [Option.some.injEq, Prod.mk.injEq] at hopt
        obtain ⟨rfl, rfl, rfl⟩ := hopt
        simp only [Function.update_eq_self, TMDir.toInt_stay, add_zero] at hR2
        let tag : PullTag H := (q, g, ⟨idx, hlt_max⟩)
        obtain ⟨s_act, _, tape', hact, hrel'⟩ :=
          detPath_pullRaw H raw cells head rawPos hhead tape hrel tag
        obtain ⟨hle2, hR3⟩ := hact.split_halting hR2 hst
        have hbit : raw (rawPos : ℤ) = u.getD rawPos false := by simp [raw]
        have hnext : tag.nextState H (raw (rawPos : ℤ)) = next (u.getD rawPos false) := by
          simp [PullTag.nextState_val, tag, hidx_len.2, hbit]
        rw [hnext] at hR3
        obtain ⟨k', c_endH, hRH, hstH⟩ :=
          ih (t_rem - s_act) (by omega) (next (u.getD rawPos false)) cells 0 (rawPos + 1) tape'
            c_end (by omega) hrel' hR3 hst
        have hstepH : H.Step u ⟨some q, cells, head, rawPos⟩
            ⟨some (next (u.getD rawPos false)), cells, 0, rawPos + 1⟩ :=
          HalfTapeNTM.Step.mk hhead hact_mem
        exact ⟨k' + 1, c_endH, .step hstepH hRH, hstH⟩

/-- Backward halting reflection: if `halfToBinaryNTM H` halts on `u`, then `H` halts on `u`. -/
theorem halfToBinaryNTM_backward (H : HalfTapeNTM Q Γ) (u : List Bool)
    (h : (halfToBinaryNTM H).Halts u) : H.Halts u := by
  obtain ⟨t, c_end, hR, hst⟩ := h
  obtain ⟨s0, _, tape0, hstart, hrel0⟩ := detPath_startup H u
  obtain ⟨_, hR1⟩ := hstart.split_halting hR hst
  exact halfToBinaryNTM_backward_aux H u (t - s0) H.q0 [H.blank] 0 0 tape0 c_end (by simp)
    hrel0 hR1 hst

/-- Exact halting equivalence between `halfToBinaryNTM H` and `H`. -/
theorem halfToBinaryNTM_halts_iff (H : HalfTapeNTM Q Γ) (u : List Bool) :
    (halfToBinaryNTM H).Halts u ↔ H.Halts u :=
  ⟨halfToBinaryNTM_backward H u, fun ⟨k, hk⟩ =>
    let ⟨t, _, ht⟩ := halfToBinaryNTM_forward H u k hk
    ⟨t, ht⟩⟩

/-- Longevity-guard preservation from `HalfTapeNTM` to `BinaryNTM`. -/
theorem halfToBinaryNTM_longevity (H : HalfTapeNTM Q Γ) {l : List Bool → ℕ}
    (hl : H.HasLongevityGuard l) :
    (halfToBinaryNTM H).HasLongevityGuard (fun u => 80 * (blockWidth Γ + 1) * (l u + 1) ^ 2) := by
  intro u hu
  have hH : H.Halts u := halfToBinaryNTM_backward H u hu
  obtain ⟨k, hk, hkh⟩ := hl u hH
  obtain ⟨t, ht, hth⟩ := halfToBinaryNTM_forward H u k hkh
  refine ⟨t, le_trans ht ?_, hth⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

end BlockTapeProof

end Papers.lipics_stacs_2019_20
