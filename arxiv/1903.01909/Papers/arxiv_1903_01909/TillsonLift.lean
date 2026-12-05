module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Daniel Valenzuela,
   Gonzalo Navarro, Simon J. Puglisi, "Lempel-Ziv-like Parsing in Small Space",
   arXiv:1903.01909, https://arxiv.org/abs/1903.01909. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1903_01909.TillsonDecomp

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rainbow-Path Lifting and Tillson's Decomposition of `K*_{2^b}` (`b ≥ 3`)

This module completes the axiom-free proof of Tillson's (1980) Hamiltonian cycle decomposition of
`K*_{2^b}` for all `b ≥ 3`, invoked in Example 1 of Kosolobov, Valenzuela, Navarro, and Puglisi,
"Lempel--Ziv-like Parsing in Small Space" (`arXiv:1903.01909`, Section 4):

- `lift_by_two_rainbow_paths`: lifts any arc-colored Hamiltonian cycle decomposition of `K*_m`
  equipped with two arc-disjoint rainbow Hamiltonian paths sharing their terminal vertex to
  `HamCycleDecomp (m + 2)`.
- `hamCycleDecomp_twelve_mul_add_four`: explicit rainbow paths `Q₁, Q₂` on `K*_{12r + 2}` yielding
  `HamCycleDecomp (12 * r + 4)` for all `r ≥ 1` (covering all even powers `2^b`, `b ≥ 4`).
- `hamCycleDecomp_two_pow`: unified theorem producing `HamCycleDecomp (2 ^ b)` for all `b ≥ 3`.
-/

public section

namespace Papers.arxiv_1903_01909

/-! ## General two-vertex rainbow-path lifting `K*_m → K*_{m + 2}` -/

section RainbowLift

private def castHamCycleDecomp {n m : ℕ} [NeZero n] [NeZero m] (h : n = m)
    (D : HamCycleDecomp n) : HamCycleDecomp m := by
  subst h; exact D

private def insertAfterFun {n : ℕ} (π : Fin n ≃ Fin n) (s : Fin n) (k : ℕ) : ℕ :=
  if hk : k ≤ s.val then (π ⟨k, Nat.lt_of_le_of_lt hk s.isLt⟩).val
  else if k = s.val + 1 then n
  else if hk2 : k - 1 < n then (π ⟨k - 1, hk2⟩).val
  else 0

private def insertAfterInv {n : ℕ} (π : Fin n ≃ Fin n) (s : Fin n) (v : ℕ) : ℕ :=
  if hv : v < n then
    if (π.symm ⟨v, hv⟩).val ≤ s.val then (π.symm ⟨v, hv⟩).val else (π.symm ⟨v, hv⟩).val + 1
  else s.val + 1

private def insertAfter {n : ℕ} (π : Fin n ≃ Fin n) (s : Fin n) : Fin (n + 1) ≃ Fin (n + 1) :=
  finEquivOfNat (n + 1) (insertAfterFun π s) (insertAfterInv π s)
    (fun k hk => by
      have hs := s.isLt; unfold insertAfterFun
      by_cases h1 : k ≤ s.val
      · rw [dite_eq_left h1]; exact Nat.lt_succ_of_lt (π _).isLt
      rw [dite_eq_right h1]
      by_cases h2 : k = s.val + 1
      · rw [ite_eq_left h2]; omega
      rw [ite_eq_right h2, dite_eq_left (show k - 1 < n by omega)]
      exact Nat.lt_succ_of_lt (π _).isLt)
    (fun v hv => by
      have hs := s.isLt; unfold insertAfterInv
      by_cases h1 : v < n
      · rw [dite_eq_left h1]; have hp := (π.symm ⟨v, h1⟩).isLt; grind
      · rw [dite_eq_right h1]; omega)
    (fun k hk => by
      have hs := s.isLt
      by_cases h1 : k ≤ s.val
      · have hf : insertAfterFun π s k = (π ⟨k, Nat.lt_of_le_of_lt h1 hs⟩).val := by
          unfold insertAfterFun; rw [dite_eq_left h1]
        rw [hf]; unfold insertAfterInv
        rw [dite_eq_left (π _).isLt]
        have hfin : (⟨(π ⟨k, Nat.lt_of_le_of_lt h1 hs⟩).val, (π _).isLt⟩ : Fin n) =
            π ⟨k, Nat.lt_of_le_of_lt h1 hs⟩ := Fin.ext rfl
        rw [hfin, Equiv.symm_apply_apply]; dsimp only; rw [ite_eq_left h1]
      by_cases h2 : k = s.val + 1
      · have hf : insertAfterFun π s k = n := by
          unfold insertAfterFun; rw [dite_eq_right h1, ite_eq_left h2]
        rw [hf]; unfold insertAfterInv; rw [dite_eq_right (Nat.lt_irrefl n), h2]
      · have hf : insertAfterFun π s k = (π ⟨k - 1, by omega⟩).val := by
          unfold insertAfterFun
          rw [dite_eq_right h1, ite_eq_right h2, dite_eq_left (show k - 1 < n by omega)]
        rw [hf]; unfold insertAfterInv; rw [dite_eq_left (π _).isLt]
        have hfin : (⟨(π ⟨k - 1, by omega⟩).val, (π _).isLt⟩ : Fin n) =
            π ⟨k - 1, by omega⟩ := Fin.ext rfl
        rw [hfin, Equiv.symm_apply_apply]; dsimp only
        rw [ite_eq_right (show ¬ (k - 1 ≤ s.val) by omega)]; omega)
    (fun v hv => by
      have hs := s.isLt
      by_cases h1 : v < n
      · set p := π.symm ⟨v, h1⟩
        by_cases hp : p.val ≤ s.val
        · have hi : insertAfterInv π s v = p.val := by
            unfold insertAfterInv; rw [dite_eq_left h1]; exact ite_eq_left hp
          rw [hi]; unfold insertAfterFun; rw [dite_eq_left hp]
          have hfin : (⟨p.val, Nat.lt_of_le_of_lt hp hs⟩ : Fin n) = p := Fin.ext rfl
          rw [hfin, Equiv.apply_symm_apply]
        · have hi : insertAfterInv π s v = p.val + 1 := by
            unfold insertAfterInv; rw [dite_eq_left h1]; exact ite_eq_right hp
          rw [hi]; unfold insertAfterFun
          rw [dite_eq_right (show ¬ (p.val + 1 ≤ s.val) by omega),
            ite_eq_right (show p.val + 1 ≠ s.val + 1 by omega),
            dite_eq_left (show p.val + 1 - 1 < n by have := p.isLt; omega)]
          have hfin : (⟨p.val + 1 - 1, by have := p.isLt; omega⟩ : Fin n) = p :=
            Fin.ext (Nat.add_sub_cancel p.val 1)
          rw [hfin, Equiv.apply_symm_apply]
      · have hvn : v = n := by omega
        have hi : insertAfterInv π s v = s.val + 1 := by
          unfold insertAfterInv; rw [dite_eq_right h1]
        rw [hi]; unfold insertAfterFun
        rw [dite_eq_right (show ¬ (s.val + 1 ≤ s.val) by omega), ite_eq_left rfl, hvn])

private theorem insertAfter_arcs {n : ℕ} [NeZero n] (π : Fin n ≃ Fin n) (s : Fin n)
    (k : Fin (n + 1)) :
    let u := insertAfter π s k
    let v := insertAfter π s (nextFin (n + 1) k)
    (u.val = (π s).val ∧ v.val = n) ∨
    (u.val = n ∧ v.val = (π (nextFin n s)).val) ∨
    (∃ j : Fin n, j ≠ s ∧ u.val = (π j).val ∧ v.val = (π (nextFin n j)).val) := by
  intro u v
  change (insertAfterFun π s k.val = (π s).val ∧
      insertAfterFun π s (nextFin (n + 1) k).val = n) ∨
    (insertAfterFun π s k.val = n ∧
      insertAfterFun π s (nextFin (n + 1) k).val = (π (nextFin n s)).val) ∨
    (∃ j : Fin n, j ≠ s ∧ insertAfterFun π s k.val = (π j).val ∧
      insertAfterFun π s (nextFin (n + 1) k).val = (π (nextFin n j)).val)
  have hk := k.isLt; have hs := s.isLt; have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnext : (nextFin (n + 1) k).val = if k.val + 1 = n + 1 then 0 else k.val + 1 := by
    simp only [nextFin_val]; split_ifs with hl
    · rw [hl, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hnext]
  by_cases hks : k.val = s.val
  · left
    refine ⟨?_, ?_⟩
    · unfold insertAfterFun; rw [dite_eq_left (show k.val ≤ s.val by omega)]
      congr 2; exact Fin.ext hks
    · rw [ite_eq_right (show k.val + 1 ≠ n + 1 by omega)]; unfold insertAfterFun
      rw [dite_eq_right (show ¬ (k.val + 1 ≤ s.val) by omega),
        ite_eq_left (show k.val + 1 = s.val + 1 by omega)]
  by_cases hks1 : k.val = s.val + 1
  · right; left
    refine ⟨?_, ?_⟩
    · unfold insertAfterFun
      rw [dite_eq_right (show ¬ (k.val ≤ s.val) by omega), ite_eq_left hks1]
    · by_cases hlast : s.val + 1 = n
      · rw [ite_eq_left (show k.val + 1 = n + 1 by omega)]
        unfold insertAfterFun; rw [dite_eq_left (Nat.zero_le _)]
        congr 2; apply Fin.ext; simp only [nextFin_val]; rw [hlast, Nat.mod_self]
      · rw [ite_eq_right (show k.val + 1 ≠ n + 1 by omega)]; unfold insertAfterFun
        rw [dite_eq_right (show ¬ (k.val + 1 ≤ s.val) by omega),
          ite_eq_right (show k.val + 1 ≠ s.val + 1 by omega),
          dite_eq_left (show k.val + 1 - 1 < n by omega)]
        congr 2; apply Fin.ext; simp only [nextFin_val]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  right; right
  by_cases hlt : k.val < s.val
  · refine ⟨⟨k.val, by omega⟩, fun h => hks (congrArg Fin.val h), ?_, ?_⟩
    · unfold insertAfterFun; rw [dite_eq_left hlt.le]
    · rw [ite_eq_right (show k.val + 1 ≠ n + 1 by omega)]; unfold insertAfterFun
      rw [dite_eq_left (show k.val + 1 ≤ s.val by omega)]
      congr 2; apply Fin.ext; simp only [nextFin_val]; rw [Nat.mod_eq_of_lt (by omega)]
  · refine ⟨⟨k.val - 1, by omega⟩,
      fun h => by have := congrArg Fin.val h; dsimp only at this; omega, ?_, ?_⟩
    · unfold insertAfterFun
      rw [dite_eq_right (show ¬ (k.val ≤ s.val) by omega), ite_eq_right hks1,
        dite_eq_left (show k.val - 1 < n by omega)]
    · by_cases hlast : k.val + 1 = n + 1
      · rw [ite_eq_left hlast]; unfold insertAfterFun; rw [dite_eq_left (Nat.zero_le _)]
        congr 2; apply Fin.ext; simp only [nextFin_val]
        rw [show k.val - 1 + 1 = n by omega, Nat.mod_self]
      · rw [ite_eq_right hlast]; unfold insertAfterFun
        rw [dite_eq_right (show ¬ (k.val + 1 ≤ s.val) by omega),
          ite_eq_right (show k.val + 1 ≠ s.val + 1 by omega),
          dite_eq_left (show k.val + 1 - 1 < n by omega)]
        congr 2; apply Fin.ext; simp only [nextFin_val]; rw [Nat.mod_eq_of_lt (by omega)]; omega

private def prependTwoFun {m : ℕ} (v0 v1 : ℕ) (Q : Fin m ≃ Fin m) (k : ℕ) : ℕ :=
  if k = 0 then v0
  else if k = 1 then v1
  else if hk : k - 2 < m then (Q ⟨k - 2, hk⟩).val
  else 0

private def prependTwoInv {m : ℕ} (v0 v1 : ℕ) (Q : Fin m ≃ Fin m) (x : ℕ) : ℕ :=
  if x = v0 then 0
  else if x = v1 then 1
  else if hx : x < m then (Q.symm ⟨x, hx⟩).val + 2
  else 0

private def prependTwoCycle {m : ℕ} (v0 v1 : ℕ)
    (hv0 : m ≤ v0 ∧ v0 < m + 2) (hv1 : m ≤ v1 ∧ v1 < m + 2) (hne : v0 ≠ v1)
    (Q : Fin m ≃ Fin m) : Fin (m + 2) ≃ Fin (m + 2) :=
  finEquivOfNat (m + 2) (prependTwoFun v0 v1 Q) (prependTwoInv v0 v1 Q)
    (fun k hk => by
      unfold prependTwoFun
      by_cases h0 : k = 0; · rw [ite_eq_left h0]; omega
      rw [ite_eq_right h0]
      by_cases h1 : k = 1; · rw [ite_eq_left h1]; omega
      rw [ite_eq_right h1, dite_eq_left (show k - 2 < m by omega)]
      exact Nat.lt_trans (Q ⟨k - 2, by omega⟩).isLt (by omega))
    (fun x hx => by
      unfold prependTwoInv
      by_cases h0 : x = v0; · rw [ite_eq_left h0]; omega
      rw [ite_eq_right h0]
      by_cases h1 : x = v1; · rw [ite_eq_left h1]; omega
      have hxm : x < m := by omega
      rw [ite_eq_right h1, dite_eq_left hxm]
      have := (Q.symm ⟨x, hxm⟩).isLt; omega)
    (fun k hk => by
      by_cases h0 : k = 0
      · subst h0; simp [prependTwoFun, prependTwoInv]
      by_cases h1 : k = 1
      · subst h1
        have hf : prependTwoFun v0 v1 Q 1 = v1 := by simp [prependTwoFun]
        rw [hf]; unfold prependTwoInv; rw [ite_eq_right hne.symm, ite_eq_left rfl]
      have hf : prependTwoFun v0 v1 Q k = (Q ⟨k - 2, by omega⟩).val := by
        unfold prependTwoFun
        rw [ite_eq_right h0, ite_eq_right h1, dite_eq_left (show k - 2 < m by omega)]
      rw [hf]; have hlt := (Q ⟨k - 2, by omega⟩).isLt
      unfold prependTwoInv
      rw [ite_eq_right (show (Q ⟨k - 2, by omega⟩).val ≠ v0 by omega),
        ite_eq_right (show (Q ⟨k - 2, by omega⟩).val ≠ v1 by omega), dite_eq_left hlt]
      have hfin : (⟨(Q ⟨k - 2, by omega⟩).val, hlt⟩ : Fin m) = Q ⟨k - 2, by omega⟩ := Fin.ext rfl
      rw [hfin, Equiv.symm_apply_apply]; dsimp only; omega)
    (fun x hx => by
      by_cases h0 : x = v0
      · subst h0; simp [prependTwoInv, prependTwoFun]
      by_cases h1 : x = v1
      · have hi : prependTwoInv v0 v1 Q x = 1 := by
          unfold prependTwoInv; rw [ite_eq_right h0, ite_eq_left h1]
        rw [hi]; unfold prependTwoFun
        rw [ite_eq_right (show (1 : ℕ) ≠ 0 by omega), ite_eq_left rfl, h1]
      have hxm : x < m := by omega
      have hi : prependTwoInv v0 v1 Q x = (Q.symm ⟨x, hxm⟩).val + 2 := by
        unfold prependTwoInv; rw [ite_eq_right h0, ite_eq_right h1, dite_eq_left hxm]
      rw [hi]; set p := Q.symm ⟨x, hxm⟩
      unfold prependTwoFun
      rw [ite_eq_right (show p.val + 2 ≠ 0 by omega),
        ite_eq_right (show p.val + 2 ≠ 1 by omega),
        dite_eq_left (show p.val + 2 - 2 < m by have := p.isLt; omega)]
      have hfin : (⟨p.val + 2 - 2, by have := p.isLt; omega⟩ : Fin m) = p :=
        Fin.ext (Nat.add_sub_cancel p.val 2)
      rw [hfin, Equiv.apply_symm_apply])

private noncomputable def liftColorOf {m : ℕ} (hm : 2 ≤ m)
    (colorOf : Fin m → Fin m → Fin (m - 1)) (Q₁ Q₂ : Fin m ≃ Fin m)
    (u v : Fin (m + 2)) : Fin (m + 1) := by
  classical
  exact
    if hu : u.val < m then
      if hv : v.val < m then
        let u' : Fin m := ⟨u.val, hu⟩; let v' : Fin m := ⟨v.val, hv⟩
        if ∃ k : Fin (m - 1), Q₁ ⟨k.val, by omega⟩ = u' ∧ Q₁ ⟨k.val + 1, by omega⟩ = v' then
          ⟨m, by omega⟩
        else if ∃ k : Fin (m - 1), Q₂ ⟨k.val, by omega⟩ = u' ∧ Q₂ ⟨k.val + 1, by omega⟩ = v' then
          ⟨m - 1, by omega⟩
        else ⟨(colorOf u' v').val, by omega⟩
      else if v.val = m then
        let p := Q₁.symm ⟨u.val, hu⟩
        if hp : p.val < m - 1 then
          ⟨(colorOf (Q₁ ⟨p.val, by omega⟩) (Q₁ ⟨p.val + 1, by omega⟩)).val, by omega⟩
        else ⟨m - 1, by omega⟩
      else
        let p := Q₂.symm ⟨u.val, hu⟩
        if hp : p.val < m - 1 then
          ⟨(colorOf (Q₂ ⟨p.val, by omega⟩) (Q₂ ⟨p.val + 1, by omega⟩)).val, by omega⟩
        else ⟨m, by omega⟩
    else if u.val = m then
      if hv : v.val < m then
        let p := Q₁.symm ⟨v.val, hv⟩
        if hp : 0 < p.val then
          ⟨(colorOf (Q₁ ⟨p.val - 1, by omega⟩) (Q₁ ⟨p.val, by omega⟩)).val, by omega⟩
        else ⟨m, by omega⟩
      else ⟨m - 1, by omega⟩
    else
      if hv : v.val < m then
        let p := Q₂.symm ⟨v.val, hv⟩
        if hp : 0 < p.val then
          ⟨(colorOf (Q₂ ⟨p.val - 1, by omega⟩) (Q₂ ⟨p.val, by omega⟩)).val, by omega⟩
        else ⟨m - 1, by omega⟩
      else ⟨m, by omega⟩

private theorem liftColorOf_Q1_m {m : ℕ} (hm : 2 ≤ m)
    (colorOf : Fin m → Fin m → Fin (m - 1)) (Q₁ Q₂ : Fin m ≃ Fin m)
    (u v : Fin (m + 2)) (p : Fin m) (hu : u.val = (Q₁ p).val) (hv : v.val = m) :
    (liftColorOf hm colorOf Q₁ Q₂ u v).val =
      if hp : p.val < m - 1 then
        (colorOf (Q₁ ⟨p.val, p.isLt⟩) (Q₁ ⟨p.val + 1, by omega⟩)).val
      else m - 1 := by
  have hum : u.val < m := by rw [hu]; exact (Q₁ p).isLt
  have hp_eq : Q₁.symm ⟨u.val, hum⟩ = p := by
    rw [show (⟨u.val, hum⟩ : Fin m) = Q₁ p from Fin.ext hu, Equiv.symm_apply_apply]
  unfold liftColorOf
  rw [dite_eq_left hum, dite_eq_right (show ¬ (v.val < m) by omega), ite_eq_left hv]
  dsimp only
  by_cases hp : p.val < m - 1
  · have hq : (Q₁.symm ⟨u.val, hum⟩).val < m - 1 := by rw [hp_eq]; exact hp
    rw [dite_eq_left hq, dite_eq_left hp]; dsimp only; simp only [hp_eq]
  · have hq : ¬ ((Q₁.symm ⟨u.val, hum⟩).val < m - 1) := by rw [hp_eq]; exact hp
    rw [dite_eq_right hq, dite_eq_right hp]

private theorem liftColorOf_Q2_m1 {m : ℕ} (hm : 2 ≤ m)
    (colorOf : Fin m → Fin m → Fin (m - 1)) (Q₁ Q₂ : Fin m ≃ Fin m)
    (u v : Fin (m + 2)) (p : Fin m) (hu : u.val = (Q₂ p).val) (hv : v.val = m + 1) :
    (liftColorOf hm colorOf Q₁ Q₂ u v).val =
      if hp : p.val < m - 1 then
        (colorOf (Q₂ ⟨p.val, p.isLt⟩) (Q₂ ⟨p.val + 1, by omega⟩)).val
      else m := by
  have hum : u.val < m := by rw [hu]; exact (Q₂ p).isLt
  have hp_eq : Q₂.symm ⟨u.val, hum⟩ = p := by
    rw [show (⟨u.val, hum⟩ : Fin m) = Q₂ p from Fin.ext hu, Equiv.symm_apply_apply]
  unfold liftColorOf
  rw [dite_eq_left hum, dite_eq_right (show ¬ (v.val < m) by omega),
    ite_eq_right (show v.val ≠ m by omega)]
  dsimp only
  by_cases hp : p.val < m - 1
  · have hq : (Q₂.symm ⟨u.val, hum⟩).val < m - 1 := by rw [hp_eq]; exact hp
    rw [dite_eq_left hq, dite_eq_left hp]; dsimp only; simp only [hp_eq]
  · have hq : ¬ ((Q₂.symm ⟨u.val, hum⟩).val < m - 1) := by rw [hp_eq]; exact hp
    rw [dite_eq_right hq, dite_eq_right hp]

private theorem liftColorOf_m_Q1 {m : ℕ} (hm : 2 ≤ m)
    (colorOf : Fin m → Fin m → Fin (m - 1)) (Q₁ Q₂ : Fin m ≃ Fin m)
    (u v : Fin (m + 2)) (p : Fin m) (hu : u.val = m) (hv : v.val = (Q₁ p).val) :
    (liftColorOf hm colorOf Q₁ Q₂ u v).val =
      if hp : 0 < p.val then
        (colorOf (Q₁ ⟨p.val - 1, by have := p.isLt; omega⟩) (Q₁ ⟨p.val, p.isLt⟩)).val
      else m := by
  have hvm : v.val < m := by rw [hv]; exact (Q₁ p).isLt
  have hp_eq : Q₁.symm ⟨v.val, hvm⟩ = p := by
    rw [show (⟨v.val, hvm⟩ : Fin m) = Q₁ p from Fin.ext hv, Equiv.symm_apply_apply]
  unfold liftColorOf
  rw [dite_eq_right (show ¬ (u.val < m) by omega), ite_eq_left hu, dite_eq_left hvm]
  dsimp only
  by_cases hp : 0 < p.val
  · have hq : 0 < (Q₁.symm ⟨v.val, hvm⟩).val := by rw [hp_eq]; exact hp
    rw [dite_eq_left hq, dite_eq_left hp]; dsimp only; simp only [hp_eq]
  · have hq : ¬ (0 < (Q₁.symm ⟨v.val, hvm⟩).val) := by rw [hp_eq]; exact hp
    rw [dite_eq_right hq, dite_eq_right hp]

private theorem liftColorOf_m1_Q2 {m : ℕ} (hm : 2 ≤ m)
    (colorOf : Fin m → Fin m → Fin (m - 1)) (Q₁ Q₂ : Fin m ≃ Fin m)
    (u v : Fin (m + 2)) (p : Fin m) (hu : u.val = m + 1) (hv : v.val = (Q₂ p).val) :
    (liftColorOf hm colorOf Q₁ Q₂ u v).val =
      if hp : 0 < p.val then
        (colorOf (Q₂ ⟨p.val - 1, by have := p.isLt; omega⟩) (Q₂ ⟨p.val, p.isLt⟩)).val
      else m - 1 := by
  have hvm : v.val < m := by rw [hv]; exact (Q₂ p).isLt
  have hp_eq : Q₂.symm ⟨v.val, hvm⟩ = p := by
    rw [show (⟨v.val, hvm⟩ : Fin m) = Q₂ p from Fin.ext hv, Equiv.symm_apply_apply]
  unfold liftColorOf
  rw [dite_eq_right (show ¬ (u.val < m) by omega), ite_eq_right (show u.val ≠ m by omega),
    dite_eq_left hvm]
  dsimp only
  by_cases hp : 0 < p.val
  · have hq : 0 < (Q₂.symm ⟨v.val, hvm⟩).val := by rw [hp_eq]; exact hp
    rw [dite_eq_left hq, dite_eq_left hp]; dsimp only; simp only [hp_eq]
  · have hq : ¬ (0 < (Q₂.symm ⟨v.val, hvm⟩).val) := by rw [hp_eq]; exact hp
    rw [dite_eq_right hq, dite_eq_right hp]

private theorem liftColorOf_m_m1 {m : ℕ} (hm : 2 ≤ m)
    (colorOf : Fin m → Fin m → Fin (m - 1)) (Q₁ Q₂ : Fin m ≃ Fin m)
    (u v : Fin (m + 2)) (hu : u.val = m) (hv : v.val = m + 1) :
    (liftColorOf hm colorOf Q₁ Q₂ u v).val = m - 1 := by
  unfold liftColorOf
  rw [dite_eq_right (show ¬ (u.val < m) by omega), ite_eq_left hu,
    dite_eq_right (show ¬ (v.val < m) by omega)]

private theorem liftColorOf_m1_m {m : ℕ} (hm : 2 ≤ m)
    (colorOf : Fin m → Fin m → Fin (m - 1)) (Q₁ Q₂ : Fin m ≃ Fin m)
    (u v : Fin (m + 2)) (hu : u.val = m + 1) (hv : v.val = m) :
    (liftColorOf hm colorOf Q₁ Q₂ u v).val = m := by
  unfold liftColorOf
  rw [dite_eq_right (show ¬ (u.val < m) by omega), ite_eq_right (show u.val ≠ m by omega),
    dite_eq_right (show ¬ (v.val < m) by omega)]

private theorem liftColorOf_in_Q1 {m : ℕ} (hm : 2 ≤ m)
    (colorOf : Fin m → Fin m → Fin (m - 1)) (Q₁ Q₂ : Fin m ≃ Fin m)
    (u v : Fin (m + 2)) (r : Fin (m - 1))
    (hu : u.val = (Q₁ ⟨r.val, by omega⟩).val) (hv : v.val = (Q₁ ⟨r.val + 1, by omega⟩).val) :
    (liftColorOf hm colorOf Q₁ Q₂ u v).val = m := by
  have hum : u.val < m := by rw [hu]; exact (Q₁ _).isLt
  have hvm : v.val < m := by rw [hv]; exact (Q₁ _).isLt
  have hex : ∃ k : Fin (m - 1),
      Q₁ ⟨k.val, by omega⟩ = ⟨u.val, hum⟩ ∧ Q₁ ⟨k.val + 1, by omega⟩ = ⟨v.val, hvm⟩ :=
    ⟨r, Fin.ext hu.symm, Fin.ext hv.symm⟩
  unfold liftColorOf
  rw [dite_eq_left hum, dite_eq_left hvm]
  dsimp only; rw [ite_eq_left hex]

private theorem liftColorOf_in_Q2 {m : ℕ} (hm : 2 ≤ m)
    (colorOf : Fin m → Fin m → Fin (m - 1)) (Q₁ Q₂ : Fin m ≃ Fin m)
    (hdisj : ∀ (k₁ k₂ : Fin (m - 1)),
      (Q₁ ⟨k₁.val, by omega⟩, Q₁ ⟨k₁.val + 1, by omega⟩) ≠
        (Q₂ ⟨k₂.val, by omega⟩, Q₂ ⟨k₂.val + 1, by omega⟩))
    (u v : Fin (m + 2)) (r : Fin (m - 1))
    (hu : u.val = (Q₂ ⟨r.val, by omega⟩).val) (hv : v.val = (Q₂ ⟨r.val + 1, by omega⟩).val) :
    (liftColorOf hm colorOf Q₁ Q₂ u v).val = m - 1 := by
  have hum : u.val < m := by rw [hu]; exact (Q₂ _).isLt
  have hvm : v.val < m := by rw [hv]; exact (Q₂ _).isLt
  have hex2 : ∃ k : Fin (m - 1),
      Q₂ ⟨k.val, by omega⟩ = ⟨u.val, hum⟩ ∧ Q₂ ⟨k.val + 1, by omega⟩ = ⟨v.val, hvm⟩ :=
    ⟨r, Fin.ext hu.symm, Fin.ext hv.symm⟩
  have hnot1 : ¬ ∃ k : Fin (m - 1),
      Q₁ ⟨k.val, by omega⟩ = ⟨u.val, hum⟩ ∧ Q₁ ⟨k.val + 1, by omega⟩ = ⟨v.val, hvm⟩ := by
    rintro ⟨k, hk1, hk2⟩
    exact hdisj k r (Prod.ext (hk1.trans (Fin.ext hu)) (hk2.trans (Fin.ext hv)))
  unfold liftColorOf
  rw [dite_eq_left hum, dite_eq_left hvm]
  dsimp only; rw [ite_eq_right hnot1, ite_eq_left hex2]

private theorem liftColorOf_neither {m : ℕ} (hm : 2 ≤ m)
    (colorOf : Fin m → Fin m → Fin (m - 1)) (Q₁ Q₂ : Fin m ≃ Fin m)
    (u v : Fin (m + 2)) (u' v' : Fin m) (hu : u.val = u'.val) (hv : v.val = v'.val)
    (hnot1 : ¬ ∃ k : Fin (m - 1), Q₁ ⟨k.val, by omega⟩ = u' ∧ Q₁ ⟨k.val + 1, by omega⟩ = v')
    (hnot2 : ¬ ∃ k : Fin (m - 1), Q₂ ⟨k.val, by omega⟩ = u' ∧ Q₂ ⟨k.val + 1, by omega⟩ = v') :
    (liftColorOf hm colorOf Q₁ Q₂ u v).val = (colorOf u' v').val := by
  have hum : u.val < m := by rw [hu]; exact u'.isLt
  have hvm : v.val < m := by rw [hv]; exact v'.isLt
  have hu' : (⟨u.val, hum⟩ : Fin m) = u' := Fin.ext hu
  have hv' : (⟨v.val, hvm⟩ : Fin m) = v' := Fin.ext hv
  have hnot1' : ¬ ∃ k : Fin (m - 1),
      Q₁ ⟨k.val, by omega⟩ = ⟨u.val, hum⟩ ∧ Q₁ ⟨k.val + 1, by omega⟩ = ⟨v.val, hvm⟩ := by
    rwa [hu', hv']
  have hnot2' : ¬ ∃ k : Fin (m - 1),
      Q₂ ⟨k.val, by omega⟩ = ⟨u.val, hum⟩ ∧ Q₂ ⟨k.val + 1, by omega⟩ = ⟨v.val, hvm⟩ := by
    rwa [hu', hv']
  unfold liftColorOf
  rw [dite_eq_left hum, dite_eq_left hvm]
  dsimp only
  rw [ite_eq_right hnot1', ite_eq_right hnot2']
  dsimp only
  rw [hu', hv']

private noncomputable def lift_by_two_rainbow_paths {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (cycles : Fin (m - 1) → (Fin m ≃ Fin m))
    (colorOf : Fin m → Fin m → Fin (m - 1))
    (hcolor : ∀ h k, colorOf (cycles h k) (cycles h (nextFin m k)) = h)
    (Q₁ Q₂ : Fin m ≃ Fin m)
    (hend : Q₁ ⟨m - 1, by omega⟩ = Q₂ ⟨m - 1, by omega⟩)
    (hrain₁ : Function.Injective fun k : Fin (m - 1) =>
      colorOf (Q₁ ⟨k.val, by omega⟩) (Q₁ ⟨k.val + 1, by omega⟩))
    (hrain₂ : Function.Injective fun k : Fin (m - 1) =>
      colorOf (Q₂ ⟨k.val, by omega⟩) (Q₂ ⟨k.val + 1, by omega⟩))
    (hdisj : ∀ (k₁ k₂ : Fin (m - 1)),
      (Q₁ ⟨k₁.val, by omega⟩, Q₁ ⟨k₁.val + 1, by omega⟩) ≠
        (Q₂ ⟨k₂.val, by omega⟩, Q₂ ⟨k₂.val + 1, by omega⟩)) :
    HamCycleDecomp (m + 2) := by
  classical
  have : NeZero (m + 1) := ⟨by omega⟩
  have hbij₁ := (Finite.injective_iff_bijective).1 hrain₁
  have hbij₂ := (Finite.injective_iff_bijective).1 hrain₂
  have harc_surj : ∀ (u v : Fin m), u ≠ v →
      ∃ (h : Fin (m - 1)) (k : Fin m), cycles h k = u ∧ cycles h (nextFin m k) = v := by
    let arcMap : Fin (m - 1) × Fin m → { p : Fin m × Fin m // p.1 ≠ p.2 } := fun p =>
      ⟨(cycles p.1 p.2, cycles p.1 (nextFin m p.2)), fun heq => by
        have hval := congrArg Fin.val ((cycles p.1).injective heq)
        simp only [nextFin_val] at hval; have := p.2.isLt
        by_cases hl : p.2.val + 1 = m
        · rw [hl, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega⟩
    have hinj : Function.Injective arcMap := by
      rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ h
      have h' := congrArg Subtype.val h
      have h12 : h₁ = h₂ := by
        have hc := congrArg (fun p => colorOf p.1 p.2) h'
        rw [hcolor h₁ k₁, hcolor h₂ k₂] at hc; exact hc
      subst h12
      exact Prod.ext rfl ((cycles h₁).injective (Prod.mk.inj h').1)
    have hcard_cod : Fintype.card { p : Fin m × Fin m // p.1 ≠ p.2 } = (m - 1) * m := by
      have h1 : Fintype.card { p : Fin m × Fin m // p.1 ≠ p.2 } +
          Fintype.card { p : Fin m × Fin m // p.1 = p.2 } = Fintype.card (Fin m × Fin m) := by
        have hc := Fintype.card_subtype_compl (p := fun p : Fin m × Fin m => p.1 = p.2)
        have hle := Fintype.card_subtype_le (p := fun p : Fin m × Fin m => p.1 = p.2)
        have heq_sub : Fintype.card { p : Fin m × Fin m // p.1 ≠ p.2 } =
            Fintype.card { p : Fin m × Fin m // ¬ (p.1 = p.2) } := rfl
        rw [heq_sub, hc, Nat.sub_add_cancel hle]
      have hdiag : Fintype.card { p : Fin m × Fin m // p.1 = p.2 } = m := by
        let e : Fin m ≃ { p : Fin m × Fin m // p.1 = p.2 } :=
          { toFun := fun x => ⟨(x, x), rfl⟩, invFun := fun p => p.1.1,
            left_inv := fun _ => rfl, right_inv := fun p => Subtype.ext (Prod.ext rfl p.2) }
        simpa using (Fintype.card_congr e).symm
      rw [hdiag, Fintype.card_prod, Fintype.card_fin] at h1
      have : (m - 1) * m + m = m * m := by
        cases m with | zero => omega | succ m' => simp [Nat.succ_mul]
      omega
    have hsurj := ((Fintype.bijective_iff_injective_and_card arcMap).2
      ⟨hinj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcard_cod]⟩).2
    intro u v huv
    obtain ⟨⟨h, k⟩, hk⟩ := hsurj ⟨(u, v), huv⟩
    exact ⟨h, k, (Prod.mk.inj (congrArg Subtype.val hk)).1,
      (Prod.mk.inj (congrArg Subtype.val hk)).2⟩
  let k₁ : Fin (m - 1) → Fin (m - 1) := fun h => (hbij₁.2 h).choose
  have hk₁_spec : ∀ h, colorOf (Q₁ ⟨(k₁ h).val, by omega⟩) (Q₁ ⟨(k₁ h).val + 1, by omega⟩) = h :=
    fun h => (hbij₁.2 h).choose_spec
  let k₂ : Fin (m - 1) → Fin (m - 1) := fun h => (hbij₂.2 h).choose
  have hk₂_spec : ∀ h, colorOf (Q₂ ⟨(k₂ h).val, by omega⟩) (Q₂ ⟨(k₂ h).val + 1, by omega⟩) = h :=
    fun h => (hbij₂.2 h).choose_spec
  have hQ₁_in : ∀ h, ∃ s : Fin m,
      cycles h s = Q₁ ⟨(k₁ h).val, by omega⟩ ∧
      cycles h (nextFin m s) = Q₁ ⟨(k₁ h).val + 1, by omega⟩ := by
    intro h
    have hne : Q₁ ⟨(k₁ h).val, by omega⟩ ≠ Q₁ ⟨(k₁ h).val + 1, by omega⟩ := fun e => by
      have := congrArg Fin.val (Q₁.injective e); dsimp only at this; omega
    obtain ⟨h', s, hs1, hs2⟩ := harc_surj _ _ hne
    have hh' : h' = h := by
      have := hcolor h' s; rw [hs1, hs2, hk₁_spec h] at this; exact this.symm
    subst hh'; exact ⟨s, hs1, hs2⟩
  have hQ₂_in : ∀ h, ∃ s : Fin m,
      cycles h s = Q₂ ⟨(k₂ h).val, by omega⟩ ∧
      cycles h (nextFin m s) = Q₂ ⟨(k₂ h).val + 1, by omega⟩ := by
    intro h
    have hne : Q₂ ⟨(k₂ h).val, by omega⟩ ≠ Q₂ ⟨(k₂ h).val + 1, by omega⟩ := fun e => by
      have := congrArg Fin.val (Q₂.injective e); dsimp only at this; omega
    obtain ⟨h', s, hs1, hs2⟩ := harc_surj _ _ hne
    have hh' : h' = h := by
      have := hcolor h' s; rw [hs1, hs2, hk₂_spec h] at this; exact this.symm
    subst hh'; exact ⟨s, hs1, hs2⟩
  let s₁ : Fin (m - 1) → Fin m := fun h => (hQ₁_in h).choose
  have hs₁_spec : ∀ h, cycles h (s₁ h) = Q₁ ⟨(k₁ h).val, by omega⟩ ∧
      cycles h (nextFin m (s₁ h)) = Q₁ ⟨(k₁ h).val + 1, by omega⟩ :=
    fun h => (hQ₁_in h).choose_spec
  let s₂ : Fin (m - 1) → Fin m := fun h => (hQ₂_in h).choose
  have hs₂_spec : ∀ h, cycles h (s₂ h) = Q₂ ⟨(k₂ h).val, by omega⟩ ∧
      cycles h (nextFin m (s₂ h)) = Q₂ ⟨(k₂ h).val + 1, by omega⟩ :=
    fun h => (hQ₂_in h).choose_spec
  have hs₁_ne_s₂ : ∀ h, s₁ h ≠ s₂ h := fun h heq => by
    have h1 := hs₁_spec h; have h2 := hs₂_spec h; rw [heq] at h1
    exact hdisj (k₁ h) (k₂ h) (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  let π₁ : Fin (m - 1) → (Fin (m + 1) ≃ Fin (m + 1)) := fun h => insertAfter (cycles h) (s₁ h)
  let s₂' : Fin (m - 1) → Fin (m + 1) := fun h =>
    if (s₂ h).val < (s₁ h).val then ⟨(s₂ h).val, by omega⟩ else ⟨(s₂ h).val + 1, by omega⟩
  have hs₂'_spec : ∀ h,
      (π₁ h (s₂' h)).val = (Q₂ ⟨(k₂ h).val, by omega⟩).val ∧
      (π₁ h (nextFin (m + 1) (s₂' h))).val = (Q₂ ⟨(k₂ h).val + 1, by omega⟩).val := by
    intro h
    have hne := hs₁_ne_s₂ h; have h2 := hs₂_spec h
    have hs1lt := (s₁ h).isLt; have hs2lt := (s₂ h).isLt
    by_cases hlt : (s₂ h).val < (s₁ h).val
    · have hs2' : (s₂' h).val = (s₂ h).val := by simp only [s₂', ite_eq_left hlt]
      have hnext : (nextFin (m + 1) (s₂' h)).val = (s₂ h).val + 1 := by
        simp only [nextFin_val, hs2']; exact Nat.mod_eq_of_lt (by omega)
      have hu : (π₁ h (s₂' h)).val = (cycles h (s₂ h)).val := by
        change insertAfterFun (cycles h) (s₁ h) (s₂' h).val = _
        rw [hs2']; unfold insertAfterFun; rw [dite_eq_left hlt.le]
      have hv : (π₁ h (nextFin (m + 1) (s₂' h))).val = (cycles h (nextFin m (s₂ h))).val := by
        change insertAfterFun (cycles h) (s₁ h) (nextFin (m + 1) (s₂' h)).val = _
        rw [hnext]; unfold insertAfterFun
        rw [dite_eq_left (show (s₂ h).val + 1 ≤ (s₁ h).val by omega)]
        congr 2; apply Fin.ext; simp only [nextFin_val]; rw [Nat.mod_eq_of_lt (by omega)]
      rw [hu, hv, h2.1, h2.2]; exact ⟨rfl, rfl⟩
    · have hgt : (s₁ h).val < (s₂ h).val := by
        have : (s₁ h).val ≠ (s₂ h).val := fun e => hne (Fin.ext e); omega
      have hs2' : (s₂' h).val = (s₂ h).val + 1 := by simp only [s₂', ite_eq_right hlt]
      have hu : (π₁ h (s₂' h)).val = (cycles h (s₂ h)).val := by
        change insertAfterFun (cycles h) (s₁ h) (s₂' h).val = _
        rw [hs2']; unfold insertAfterFun
        rw [dite_eq_right (show ¬ ((s₂ h).val + 1 ≤ (s₁ h).val) by omega),
          ite_eq_right (show (s₂ h).val + 1 ≠ (s₁ h).val + 1 by omega),
          dite_eq_left (show (s₂ h).val + 1 - 1 < m by omega)]
        rfl
      have hv : (π₁ h (nextFin (m + 1) (s₂' h))).val = (cycles h (nextFin m (s₂ h))).val := by
        change insertAfterFun (cycles h) (s₁ h) (nextFin (m + 1) (s₂' h)).val = _
        by_cases hlast : (s₂ h).val + 1 = m
        · have hnext : (nextFin (m + 1) (s₂' h)).val = 0 := by
            simp only [nextFin_val, hs2']
            rw [show (s₂ h).val + 1 + 1 = m + 1 by omega, Nat.mod_self]
          rw [hnext]; unfold insertAfterFun; rw [dite_eq_left (Nat.zero_le _)]
          congr 2; apply Fin.ext; simp only [nextFin_val]; rw [hlast, Nat.mod_self]
        · have hnext : (nextFin (m + 1) (s₂' h)).val = (s₂ h).val + 2 := by
            simp only [nextFin_val, hs2']; exact Nat.mod_eq_of_lt (by omega)
          rw [hnext]; unfold insertAfterFun
          rw [dite_eq_right (show ¬ ((s₂ h).val + 2 ≤ (s₁ h).val) by omega),
            ite_eq_right (show (s₂ h).val + 2 ≠ (s₁ h).val + 1 by omega),
            dite_eq_left (show (s₂ h).val + 2 - 1 < m by omega)]
          congr 2; apply Fin.ext; simp only [nextFin_val]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hu, hv, h2.1, h2.2]; exact ⟨rfl, rfl⟩
  let newCycles : Fin (m + 1) → (Fin (m + 2) ≃ Fin (m + 2)) := fun h =>
    if hh : h.val < m - 1 then insertAfter (π₁ ⟨h.val, hh⟩) (s₂' ⟨h.val, hh⟩)
    else if h.val = m - 1 then
      prependTwoCycle m (m + 1) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (by omega) Q₂
    else prependTwoCycle (m + 1) m ⟨by omega, by omega⟩ ⟨le_rfl, by omega⟩ (by omega) Q₁
  refine HamCycleDecomp.ofColoring newCycles (liftColorOf hm colorOf Q₁ Q₂) fun h k => ?_
  apply Fin.ext
  by_cases hh : h.val < m - 1
  · set h' : Fin (m - 1) := ⟨h.val, hh⟩
    simp only [newCycles, dite_eq_left hh]
    have harcs2 := insertAfter_arcs (π₁ h') (s₂' h') k; dsimp only at harcs2
    set u := insertAfter (π₁ h') (s₂' h') k
    set v := insertAfter (π₁ h') (s₂' h') (nextFin (m + 2) k)
    rcases harcs2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨j₂, hj₂_ne, hu, hv⟩
    · rw [(hs₂'_spec h').1] at hu
      rw [liftColorOf_Q2_m1 hm colorOf Q₁ Q₂ u v ⟨(k₂ h').val, by omega⟩ hu hv,
        dite_eq_left (k₂ h').isLt, hk₂_spec h']
    · rw [(hs₂'_spec h').2] at hv
      rw [liftColorOf_m1_Q2 hm colorOf Q₁ Q₂ u v ⟨(k₂ h').val + 1, by omega⟩ hu hv,
        dite_eq_left (show 0 < (k₂ h').val + 1 by omega)]
      simp only [Nat.add_sub_cancel, hk₂_spec h']; rfl
    · have harcs1 := insertAfter_arcs (cycles h') (s₁ h') j₂; dsimp only at harcs1
      rcases harcs1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨j₁, hj₁_ne, hu1, hv1⟩
      · rw [hu1, (hs₁_spec h').1] at hu; rw [hv1] at hv
        rw [liftColorOf_Q1_m hm colorOf Q₁ Q₂ u v ⟨(k₁ h').val, by omega⟩ hu hv,
          dite_eq_left (k₁ h').isLt, hk₁_spec h']
      · rw [hu1] at hu; rw [hv1, (hs₁_spec h').2] at hv
        rw [liftColorOf_m_Q1 hm colorOf Q₁ Q₂ u v ⟨(k₁ h').val + 1, by omega⟩ hu hv,
          dite_eq_left (show 0 < (k₁ h').val + 1 by omega)]
        simp only [Nat.add_sub_cancel, hk₁_spec h']; rfl
      · rw [hu1] at hu; rw [hv1] at hv
        have hnotQ₁ : ¬ ∃ r : Fin (m - 1),
            Q₁ ⟨r.val, by omega⟩ = cycles h' j₁ ∧
            Q₁ ⟨r.val + 1, by omega⟩ = cycles h' (nextFin m j₁) := by
          rintro ⟨r, hr1, hr2⟩
          have hr_eq : r = k₁ h' :=
            hrain₁ (by dsimp only; rw [hr1, hr2, hcolor]; exact (hk₁_spec h').symm)
          subst hr_eq
          exact hj₁_ne ((cycles h').injective (hr1.symm.trans (hs₁_spec h').1.symm))
        have hnotQ₂ : ¬ ∃ r : Fin (m - 1),
            Q₂ ⟨r.val, by omega⟩ = cycles h' j₁ ∧
            Q₂ ⟨r.val + 1, by omega⟩ = cycles h' (nextFin m j₁) := by
          rintro ⟨r, hr1, hr2⟩
          have hr_eq : r = k₂ h' :=
            hrain₂ (by dsimp only; rw [hr1, hr2, hcolor]; exact (hk₂_spec h').symm)
          subst hr_eq
          exact hj₂_ne ((π₁ h').injective
            (Fin.ext (by rw [hu1, ← hr1, (hs₂'_spec h').1])))
        rw [liftColorOf_neither hm colorOf Q₁ Q₂ u v (cycles h' j₁) (cycles h' (nextFin m j₁))
          hu hv hnotQ₁ hnotQ₂, hcolor]
  · have hnext : (nextFin (m + 2) k).val = if k.val + 1 = m + 2 then 0 else k.val + 1 := by
      simp only [nextFin_val]; split_ifs with hl
      · rw [hl, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hk := k.isLt
    by_cases hm1 : h.val = m - 1
    · simp only [newCycles, dite_eq_right hh, ite_eq_left hm1]; rw [hm1]
      set u := prependTwoCycle m (m + 1) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (by omega) Q₂ k
      set v := prependTwoCycle m (m + 1) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (by omega) Q₂
        (nextFin (m + 2) k)
      by_cases hk0 : k.val = 0
      · have hu : u.val = m := by
          change prependTwoFun m (m + 1) Q₂ k.val = m; simp [prependTwoFun, hk0]
        have hv : v.val = m + 1 := by
          change prependTwoFun m (m + 1) Q₂ (nextFin (m + 2) k).val = m + 1
          rw [hnext, hk0, ite_eq_right (show 0 + 1 ≠ m + 2 by omega)]; simp [prependTwoFun]
        exact liftColorOf_m_m1 hm colorOf Q₁ Q₂ u v hu hv
      by_cases hk1 : k.val = 1
      · have hu : u.val = m + 1 := by
          change prependTwoFun m (m + 1) Q₂ k.val = m + 1; simp [prependTwoFun, hk1]
        have hv : v.val = (Q₂ ⟨0, by omega⟩).val := by
          change prependTwoFun m (m + 1) Q₂ (nextFin (m + 2) k).val = _
          rw [hnext, hk1, ite_eq_right (show 1 + 1 ≠ m + 2 by omega)]
          unfold prependTwoFun
          rw [ite_eq_right (show (2 : ℕ) ≠ 0 by omega), ite_eq_right (show (2 : ℕ) ≠ 1 by omega),
            dite_eq_left (show 2 - 2 < m by omega)]
        rw [liftColorOf_m1_Q2 hm colorOf Q₁ Q₂ u v ⟨0, by omega⟩ hu hv,
          dite_eq_right (show ¬ (0 < (0 : ℕ)) by omega)]
      by_cases hklast : k.val = m + 1
      · have hu : u.val = (Q₁ ⟨m - 1, by omega⟩).val := by
          rw [hend]
          change prependTwoFun m (m + 1) Q₂ k.val = _
          rw [hklast]; unfold prependTwoFun
          rw [ite_eq_right (show m + 1 ≠ 0 by omega), ite_eq_right (show m + 1 ≠ 1 by omega),
            dite_eq_left (show m + 1 - 2 < m by omega)]
          rfl
        have hv : v.val = m := by
          change prependTwoFun m (m + 1) Q₂ (nextFin (m + 2) k).val = m
          rw [hnext, hklast, ite_eq_left rfl]; simp [prependTwoFun]
        rw [liftColorOf_Q1_m hm colorOf Q₁ Q₂ u v ⟨m - 1, by omega⟩ hu hv,
          dite_eq_right (show ¬ (m - 1 < m - 1) by omega)]
      have hu : u.val = (Q₂ ⟨k.val - 2, by omega⟩).val := by
        change prependTwoFun m (m + 1) Q₂ k.val = _
        unfold prependTwoFun
        rw [ite_eq_right hk0, ite_eq_right hk1, dite_eq_left (show k.val - 2 < m by omega)]
      have hv : v.val = (Q₂ ⟨(k.val - 2) + 1, by omega⟩).val := by
        change prependTwoFun m (m + 1) Q₂ (nextFin (m + 2) k).val = _
        rw [hnext, ite_eq_right (show k.val + 1 ≠ m + 2 by omega)]; unfold prependTwoFun
        rw [ite_eq_right (show k.val + 1 ≠ 0 by omega), ite_eq_right (show k.val + 1 ≠ 1 by omega),
          dite_eq_left (show k.val + 1 - 2 < m by omega)]
        congr 2; apply Fin.ext; dsimp only; omega
      exact liftColorOf_in_Q2 hm colorOf Q₁ Q₂ hdisj u v ⟨k.val - 2, by omega⟩ hu hv
    · have hm0 : h.val = m := by omega
      simp only [newCycles, dite_eq_right hh, ite_eq_right hm1]; rw [hm0]
      set u := prependTwoCycle (m + 1) m ⟨by omega, by omega⟩ ⟨le_rfl, by omega⟩ (by omega) Q₁ k
      set v := prependTwoCycle (m + 1) m ⟨by omega, by omega⟩ ⟨le_rfl, by omega⟩ (by omega) Q₁
        (nextFin (m + 2) k)
      by_cases hk0 : k.val = 0
      · have hu : u.val = m + 1 := by
          change prependTwoFun (m + 1) m Q₁ k.val = m + 1; simp [prependTwoFun, hk0]
        have hv : v.val = m := by
          change prependTwoFun (m + 1) m Q₁ (nextFin (m + 2) k).val = m
          rw [hnext, hk0, ite_eq_right (show 0 + 1 ≠ m + 2 by omega)]; simp [prependTwoFun]
        exact liftColorOf_m1_m hm colorOf Q₁ Q₂ u v hu hv
      by_cases hk1 : k.val = 1
      · have hu : u.val = m := by
          change prependTwoFun (m + 1) m Q₁ k.val = m; simp [prependTwoFun, hk1]
        have hv : v.val = (Q₁ ⟨0, by omega⟩).val := by
          change prependTwoFun (m + 1) m Q₁ (nextFin (m + 2) k).val = _
          rw [hnext, hk1, ite_eq_right (show 1 + 1 ≠ m + 2 by omega)]
          unfold prependTwoFun
          rw [ite_eq_right (show (2 : ℕ) ≠ 0 by omega), ite_eq_right (show (2 : ℕ) ≠ 1 by omega),
            dite_eq_left (show 2 - 2 < m by omega)]
        rw [liftColorOf_m_Q1 hm colorOf Q₁ Q₂ u v ⟨0, by omega⟩ hu hv,
          dite_eq_right (show ¬ (0 < (0 : ℕ)) by omega)]
      by_cases hklast : k.val = m + 1
      · have hu : u.val = (Q₂ ⟨m - 1, by omega⟩).val := by
          rw [← hend]
          change prependTwoFun (m + 1) m Q₁ k.val = _
          rw [hklast]; unfold prependTwoFun
          rw [ite_eq_right (show m + 1 ≠ 0 by omega), ite_eq_right (show m + 1 ≠ 1 by omega),
            dite_eq_left (show m + 1 - 2 < m by omega)]
          rfl
        have hv : v.val = m + 1 := by
          change prependTwoFun (m + 1) m Q₁ (nextFin (m + 2) k).val = m + 1
          rw [hnext, hklast, ite_eq_left rfl]; simp [prependTwoFun]
        rw [liftColorOf_Q2_m1 hm colorOf Q₁ Q₂ u v ⟨m - 1, by omega⟩ hu hv,
          dite_eq_right (show ¬ (m - 1 < m - 1) by omega)]
      have hu : u.val = (Q₁ ⟨k.val - 2, by omega⟩).val := by
        change prependTwoFun (m + 1) m Q₁ k.val = _
        unfold prependTwoFun
        rw [ite_eq_right hk0, ite_eq_right hk1, dite_eq_left (show k.val - 2 < m by omega)]
      have hv : v.val = (Q₁ ⟨(k.val - 2) + 1, by omega⟩).val := by
        change prependTwoFun (m + 1) m Q₁ (nextFin (m + 2) k).val = _
        rw [hnext, ite_eq_right (show k.val + 1 ≠ m + 2 by omega)]; unfold prependTwoFun
        rw [ite_eq_right (show k.val + 1 ≠ 0 by omega), ite_eq_right (show k.val + 1 ≠ 1 by omega),
          dite_eq_left (show k.val + 1 - 2 < m by omega)]
        congr 2; apply Fin.ext; dsimp only; omega
      exact liftColorOf_in_Q1 hm colorOf Q₁ Q₂ u v ⟨k.val - 2, by omega⟩ hu hv

end RainbowLift

/-! ## Decomposition of `K*_{12r + 4}` via lifted rainbow paths `Q₁, Q₂` -/

section ModTwelveFour

/-- **Tillson decomposition for `K*_{12r + 4}` (`r ≥ 1`)** (covers all even powers `2^b`,
`b ≥ 4`). -/
noncomputable def hamCycleDecomp_twelve_mul_add_four (r : ℕ) (hr : 1 ≤ r) :
    HamCycleDecomp (12 * r + 4) :=
  castHamCycleDecomp (by omega) <|
    lift_by_two_rainbow_paths (m := 6 * (2 * r) + 2) (by omega)
      (cycles6q2 (2 * r) (by omega)) (colorOf6q2 (2 * r) (by omega))
      (colorOf6q2_cycles6q2 (2 * r) (by omega)) (rainbowQ1 r hr) (rainbowQ2 r hr)
      (rainbowQ1_end_eq_rainbowQ2 r hr) (rainbowQ1_colorOf6q2_inj r hr)
      (rainbowQ2_colorOf6q2_inj r hr) (rainbowQ1_rainbowQ2_arc_disj r hr)

end ModTwelveFour

/-! ## Unified Tillson decomposition for `K*_{2^b}` (`b ≥ 3`) -/

section PowersOfTwo

private theorem two_pow_odd_mod6 (t : ℕ) : ∃ q : ℕ, 1 ≤ q ∧ 2 ^ (2 * t + 3) = 6 * q + 2 := by
  induction t with
  | zero => exact ⟨1, le_rfl, by norm_num⟩
  | succ t ih =>
    obtain ⟨q, hq, hqt⟩ := ih
    refine ⟨4 * q + 1, by omega, ?_⟩
    have : 2 ^ (2 * (t + 1) + 3) = 4 * 2 ^ (2 * t + 3) := by
      rw [show 2 * (t + 1) + 3 = (2 * t + 3) + 2 by omega, pow_add]; norm_num; ring
    omega

private theorem two_pow_even_mod12 (t : ℕ) : ∃ r : ℕ, 1 ≤ r ∧ 2 ^ (2 * t + 4) = 12 * r + 4 := by
  induction t with
  | zero => exact ⟨1, le_rfl, by norm_num⟩
  | succ t ih =>
    obtain ⟨r, hr, hrt⟩ := ih
    refine ⟨4 * r + 1, by omega, ?_⟩
    have : 2 ^ (2 * (t + 1) + 4) = 4 * 2 ^ (2 * t + 4) := by
      rw [show 2 * (t + 1) + 4 = (2 * t + 4) + 2 by omega, pow_add]; norm_num; ring
    omega

/-- **Tillson's Hamiltonian cycle decomposition of `K*_{2^b}` (`b ≥ 3`)**:
for every integer `b ≥ 3`, the complete symmetric directed graph `K*_{2^b}` admits a decomposition
into `2^b - 1` arc-disjoint directed Hamiltonian cycles (`arXiv:1903.01909`, Example 1, citing
Tillson 1980). -/
noncomputable def hamCycleDecomp_two_pow {b : ℕ} (hb : 3 ≤ b) : HamCycleDecomp (2 ^ b) := by
  by_cases hodd : b % 2 = 1
  · have hb_eq : b = 2 * ((b - 3) / 2) + 3 := by omega
    have hex := two_pow_odd_mod6 ((b - 3) / 2)
    have hcast : 6 * hex.choose + 2 = 2 ^ b :=
      hex.choose_spec.2.symm.trans (congrArg (2 ^ ·) hb_eq.symm)
    exact castHamCycleDecomp hcast (hamCycleDecomp_six_mul_add_two hex.choose hex.choose_spec.1)
  · have hb_eq : b = 2 * ((b - 4) / 2) + 4 := by omega
    have hex := two_pow_even_mod12 ((b - 4) / 2)
    have hcast : 12 * hex.choose + 4 = 2 ^ b :=
      hex.choose_spec.2.symm.trans (congrArg (2 ^ ·) hb_eq.symm)
    exact castHamCycleDecomp hcast
      (hamCycleDecomp_twelve_mul_add_four hex.choose hex.choose_spec.1)

end PowersOfTwo

end Papers.arxiv_1903_01909
