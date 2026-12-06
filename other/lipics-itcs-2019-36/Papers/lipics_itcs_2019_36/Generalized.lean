module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumegha Garg and Jon Schneider, "The Space
   Complexity of Mirror Games", lipics-itcs-2019-36, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2019.36. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_36.SetFamilies

import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Generalized `(a, b)`-Mirror Game

Formalizes Section 5 and Appendix A of the paper:
- Theorem 19 (`bobLogSpaceStrategy`, `bobLogSpaceStrategy_isWinning`,
  `theorem19_bob_log_space_strategy`): `O(log N)`-space winning strategy for Bob in
  the `(1, b)`-mirror game when `(b + 1) ∣ N`,
- Lemma 23 (`lemma23_ab_sdiff_mod`): modular difference restriction for Bob's state labels
  (valid for arbitrary `p = a + b`, prime or composite),
- Claim 24 (`claim24_ab_stateLabels_card_le`, `claim24_ab_stateLabels_card_le_mul_choose`),
- Theorem 21 (`theorem21_ab_bob_space_lower_bound`, `theorem21_ab_bob_space_omega`),
- Theorem 20 (`theorem20_one_p_sub_one_bob_space_omega`),
- Theorem 22 (`theorem22_composite_mvf_explicit`, `theorem22_composite_mvf`),
- Non-vacuity witness (`exists_winning_abBobStrategy_linear_space`).
-/

public section

namespace Papers.lipics_itcs_2019_36

open Finset

/-! ### Helper: Selecting the `k` Smallest Elements of a `Finset (Fin N)` -/

/-- Select the `k` smallest elements of `S : Finset (Fin N)` (or all of `S` if `S.card ≤ k`). -/
private def takeSmallest {N : ℕ} (S : Finset (Fin N)) (k : ℕ) : Finset (Fin N) :=
  ((S.sort (· ≤ ·)).take k).toFinset

private theorem takeSmallest_subset {N : ℕ} (S : Finset (Fin N)) (k : ℕ) :
    takeSmallest S k ⊆ S := by
  intro x hx
  simp only [takeSmallest, List.mem_toFinset] at hx
  exact (mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx)

private theorem takeSmallest_card {N : ℕ} (S : Finset (Fin N)) (k : ℕ) :
    (takeSmallest S k).card = min k S.card := by
  have hnd : ((S.sort (· ≤ ·)).take k).Nodup := (S.sort_nodup (· ≤ ·)).take
  rw [takeSmallest, List.toFinset_card_of_nodup hnd, List.length_take, length_sort]

/-! ### Basic Play Invariants for the `(a, b)`-Mirror Game -/

/-- Union of all sets in a move history. -/
private def histUnion {N : ℕ} (hist : List (Finset (Fin N))) : Finset (Fin N) :=
  hist.foldl (· ∪ ·) ∅

private theorem histUnion_append_singleton {N : ℕ} (hist : List (Finset (Fin N)))
    (s : Finset (Fin N)) :
    histUnion (hist ++ [s]) = histUnion hist ∪ s := by
  simp [histUnion, List.foldl_append]

/-- Once Bob loses, subsequent rounds keep the status `.bobLost`. -/
theorem playABRounds_bobLost_mono {N a b m : ℕ} (B : ABBobStrategy N a b m)
    (A : ABAliceStrategy N) {r k : ℕ} (hrk : r ≤ k) (h : playABRounds B A r = .bobLost) :
    playABRounds B A k = .bobLost := by
  induction k with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; exact h
  | succ k ih =>
    rcases eq_or_lt_of_le hrk with rfl | hlt
    · exact h
    · rw [playABRounds_succ B A k, ih (Nat.lt_succ_iff.mp hlt), playABRound_bobLost_eq]

/-- Basic invariant of `playABRounds`: if after `r` rounds (with `r * (a + b) ≤ N`) the game is
ongoing with `(hist, said, st)`, then `said.card = r * (a + b)`, `hist.length = 2 * r`, and
`histUnion hist = said`. -/
private theorem playABRounds_ongoing_inv {N a b m : ℕ} (B : ABBobStrategy N a b m)
    (A : ABAliceStrategy N) (ha : 0 < a) (hb : 0 < b) :
    ∀ {r : ℕ}, r * (a + b) ≤ N → ∀ {hist said st},
      playABRounds B A r = .ongoing hist said st →
      said.card = r * (a + b) ∧ hist.length = 2 * r ∧ histUnion hist = said
  | 0, _, hist, said, st, h => by
    simp only [playABRounds_zero, ABGameStatus.ongoing.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp [histUnion]
  | r + 1, hr, hist, said, st, h => by
    rw [playABRounds_succ] at h
    cases hprev : playABRounds B A r with
    | aliceLost => rw [hprev, playABRound_aliceLost_eq] at h; cases h
    | bobLost => rw [hprev, playABRound_bobLost_eq] at h; cases h
    | ongoing h₀ s₀ st₀ =>
      have hr' : r * (a + b) ≤ N := by nlinarith
      obtain ⟨hs₀, hl₀, hu₀⟩ := playABRounds_ongoing_inv B A ha hb hr' hprev
      rw [hprev, playABRound_ongoing_eq] at h
      have hne0 : s₀.card ≠ N := by nlinarith
      simp only [hne0, ↓reduceIte] at h
      by_cases hbadA : (A h₀).card ≠ min a (N - s₀.card) ∨ ¬ Disjoint (A h₀) s₀
      · simp only [hbadA, ↓reduceIte] at h; cases h
      · simp only [hbadA, ↓reduceIte] at h
        push Not at hbadA
        have hs₀_add_a : s₀.card + a ≤ N := by nlinarith
        have hminA : min a (N - s₀.card) = a := min_eq_left (by omega)
        have hcardA : (A h₀).card = a := hbadA.1.trans hminA
        have hs₁_card : (s₀ ∪ A h₀).card = r * (a + b) + a := by
          rw [card_union_of_disjoint hbadA.2.symm, hs₀, hcardA]
        have hne1 : (s₀ ∪ A h₀).card ≠ N := by nlinarith
        simp only [hne1, ↓reduceIte] at h
        by_cases hbadB :
            (B.move (B.transition (A h₀) st₀ (2 * r + 1))).card ≠ min b (N - (s₀ ∪ A h₀).card) ∨
            ¬ Disjoint (B.move (B.transition (A h₀) st₀ (2 * r + 1))) (s₀ ∪ A h₀)
        · simp only [hbadB, ↓reduceIte] at h; cases h
        · simp only [hbadB, ↓reduceIte, ABGameStatus.ongoing.injEq] at h
          push Not at hbadB
          have hs₁_add_b : (s₀ ∪ A h₀).card + b ≤ N := by nlinarith
          have hminB : min b (N - (s₀ ∪ A h₀).card) = b := min_eq_left (by omega)
          have hcardB : (B.move (B.transition (A h₀) st₀ (2 * r + 1))).card = b :=
            hbadB.1.trans hminB
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [card_union_of_disjoint hbadB.2.symm, hs₁_card, hcardB]
            ring
          · simp [hl₀]; omega
          · rw [histUnion_append_singleton, histUnion_append_singleton, hu₀]

/-- Clean one-round transition to `.bobLost` when Alice plays validly and Bob plays invalidly. -/
private theorem playABRound_bobLost {N a b m : ℕ} (B : ABBobStrategy N a b m)
    (A : ABAliceStrategy N) (r : ℕ) (h₀ : List (Finset (Fin N))) (s₀ : Finset (Fin N))
    (st₀ : Fin (2 ^ m)) (hne0 : s₀.card ≠ N)
    (hgoodA : ¬ ((A h₀).card ≠ min a (N - s₀.card) ∨ ¬ Disjoint (A h₀) s₀))
    (hne1 : (s₀ ∪ A h₀).card ≠ N)
    (hbadB : (B.move (B.transition (A h₀) st₀ (2 * r + 1))).card ≠ min b (N - (s₀ ∪ A h₀).card) ∨
      ¬ Disjoint (B.move (B.transition (A h₀) st₀ (2 * r + 1))) (s₀ ∪ A h₀)) :
    playABRound B A r (.ongoing h₀ s₀ st₀) = .bobLost := by
  simp only [playABRound_ongoing_eq, hne0, hgoodA, hne1, hbadB, ↓reduceIte]

/-- Clean one-round transition to `.ongoing` when both Alice and Bob play validly. -/
private theorem playABRound_ongoing {N a b m : ℕ} (B : ABBobStrategy N a b m)
    (A : ABAliceStrategy N) (r : ℕ) (h₀ : List (Finset (Fin N))) (s₀ : Finset (Fin N))
    (st₀ : Fin (2 ^ m)) (hne0 : s₀.card ≠ N)
    (hgoodA : ¬ ((A h₀).card ≠ min a (N - s₀.card) ∨ ¬ Disjoint (A h₀) s₀))
    (hne1 : (s₀ ∪ A h₀).card ≠ N)
    (hgoodB : ¬ ((B.move (B.transition (A h₀) st₀ (2 * r + 1))).card ≠
      min b (N - (s₀ ∪ A h₀).card) ∨
      ¬ Disjoint (B.move (B.transition (A h₀) st₀ (2 * r + 1))) (s₀ ∪ A h₀))) :
    playABRound B A r (.ongoing h₀ s₀ st₀) =
      .ongoing (h₀ ++ [A h₀] ++ [B.move (B.transition (A h₀) st₀ (2 * r + 1))])
        ((s₀ ∪ A h₀) ∪ B.move (B.transition (A h₀) st₀ (2 * r + 1)))
        (B.transition (A h₀) st₀ (2 * r + 1)) := by
  simp only [playABRound_ongoing_eq, hne0, hgoodA, hne1, hgoodB, ↓reduceIte]

/-- If two Alice strategies agree on all histories of length `< 2 * r`, they produce the exact
same game status after `r` rounds (provided `r * (a + b) ≤ N`). -/
private theorem playABRounds_congr_alice {N a b m : ℕ} (B : ABBobStrategy N a b m)
    (A₁ A₂ : ABAliceStrategy N) (ha : 0 < a) (hb : 0 < b) :
    ∀ {r : ℕ}, r * (a + b) ≤ N →
      (∀ h : List (Finset (Fin N)), h.length < 2 * r → A₁ h = A₂ h) →
      playABRounds B A₁ r = playABRounds B A₂ r
  | 0, _, _ => rfl
  | r + 1, hr, hagree => by
    have hprev : playABRounds B A₁ r = playABRounds B A₂ r :=
      playABRounds_congr_alice B A₁ A₂ ha hb (by nlinarith) fun h hl => hagree h (by omega)
    rw [playABRounds_succ, playABRounds_succ, hprev]
    cases hst : playABRounds B A₂ r with
    | aliceLost => rfl
    | bobLost => rfl
    | ongoing h₀ s₀ st₀ =>
      obtain ⟨_, hl₀, _⟩ := playABRounds_ongoing_inv B A₂ ha hb (by nlinarith) hst
      simp only [playABRound_ongoing_eq]
      rw [hagree h₀ (by omega)]

/-! ### Theorem 19: `O(log N)`-Space Winning Strategy for Bob in `(1, b)`-Mirror Game -/

/-- Explicit `Nat.clog 2 N`-bit block-mirror strategy for Bob in the `(1, b)`-mirror game:
stores the minimum element `x` of Alice's move (encoding the `(b + 1)`-block `x / (b + 1)`) and
replies with the remaining elements of that block. -/
def bobLogSpaceStrategy (N b : ℕ) (hN : 0 < N) : ABBobStrategy N 1 b (Nat.clog 2 N) where
  init := ⟨0, lt_of_lt_of_le hN (Nat.le_pow_clog (by norm_num) N)⟩
  transition := fun mvA st _ =>
    if h : mvA.Nonempty then
      ⟨(mvA.min' h).val, lt_of_lt_of_le (mvA.min' h).2 (Nat.le_pow_clog (by norm_num) N)⟩
    else st
  move := fun st =>
    let x : Fin N := if h : st.val < N then ⟨st.val, h⟩ else ⟨0, hN⟩
    (univ.filter fun y : Fin N => y.val / (b + 1) = x.val / (b + 1)).erase x

/-- Correctness of `bobLogSpaceStrategy`: when `(b + 1) ∣ N` (`0 < N`), `bobLogSpaceStrategy`
is a winning strategy for Bob in the `(1, b)`-mirror game using `Nat.clog 2 N` state bits. -/
theorem bobLogSpaceStrategy_isWinning {N b : ℕ} (hN : 0 < N) (hdvd : (b + 1) ∣ N) :
    (bobLogSpaceStrategy N b hN).IsWinning := by
  intro A
  set m := Nat.clog 2 N
  have hNle : N ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) N
  let block : Fin N → Finset (Fin N) :=
    fun x => univ.filter fun y : Fin N => y.val / (b + 1) = x.val / (b + 1)
  have hblock_card : ∀ x : Fin N, (block x).card = b + 1 := by
    intro x
    set q := x.val / (b + 1)
    have hq : (q + 1) * (b + 1) ≤ N := by
      rcases hdvd with ⟨t, ht⟩
      have hqt : q < t := by
        have hxlt : x.val < t * (b + 1) := by rw [mul_comm, ← ht]; exact x.2
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      rw [ht]
      calc (q + 1) * (b + 1) ≤ t * (b + 1) := Nat.mul_le_mul_right _ hqt
        _ = (b + 1) * t := mul_comm _ _
    let f : Fin (b + 1) ↪ Fin N :=
      { toFun := fun i => ⟨q * (b + 1) + i.val, by nlinarith [i.2]⟩
        inj' := fun i j hij =>
          Fin.ext (by
            have hval : q * (b + 1) + i.val = q * (b + 1) + j.val := congrArg Fin.val hij
            omega) }
    have hbe : block x = (univ : Finset (Fin (b + 1))).map f := by
      ext y
      simp only [block, mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro hy
        refine ⟨⟨y.val % (b + 1), Nat.mod_lt _ (Nat.succ_pos b)⟩, ?_⟩
        apply Fin.ext
        have hdiv := Nat.div_add_mod y.val (b + 1)
        change q * (b + 1) + y.val % (b + 1) = y.val
        dsimp only [q]
        rw [← hy]
        linarith
      · rintro ⟨i, hi⟩
        have hval : y.val = q * (b + 1) + i.val := (congrArg Fin.val hi).symm
        rw [hval, mul_comm q (b + 1), Nat.mul_add_div (Nat.succ_pos b),
          Nat.div_eq_of_lt i.2, add_zero]
    rw [hbe, card_map, card_univ, Fintype.card_fin]
  let enc : Fin N → Fin (2 ^ m) := fun x => ⟨x.val, lt_of_lt_of_le x.2 hNle⟩
  let dec : Fin (2 ^ m) → Fin N := fun st =>
    if h : st.val < N then ⟨st.val, h⟩ else ⟨0, hN⟩
  have hdec_enc : ∀ x : Fin N, dec (enc x) = x := by
    intro x; simp [dec, enc, x.2]
  let B := bobLogSpaceStrategy N b hN
  change playABRounds B A N ≠ .bobLost
  let IsBlockUnion (S : Finset (Fin N)) : Prop :=
    ∀ x y : Fin N, x.val / (b + 1) = y.val / (b + 1) → (x ∈ S ↔ y ∈ S)
  have hinv : ∀ r : ℕ, match playABRounds B A r with
      | .bobLost => False
      | .aliceLost => True
      | .ongoing _ said _ => IsBlockUnion said := by
    intro r
    induction r with
    | zero =>
      intro x y _; simp
    | succ r ih =>
      rw [playABRounds_succ]
      cases hprev : playABRounds B A r with
      | bobLost => rw [hprev] at ih; exact ih
      | aliceLost => simp [playABRound_aliceLost_eq]
      | ongoing hist said st =>
        rw [hprev] at ih
        simp only [playABRound_ongoing_eq]
        split_ifs with hfull hbadA hfull1 hbadB
        · exact ih
        · trivial
        · -- Alice played a single element `x` making `said ∪ {x}` full (impossible unless `b = 0`)
          push Not at hbadA
          have hsaid_lt : said.card < N := by
            have := card_le_univ said
            simp only [Fintype.card_fin] at this
            omega
          have hcardA : (A hist).card = 1 := by
            rw [hbadA.1]; exact min_eq_left (by omega)
          rcases card_eq_one.mp hcardA with ⟨x, hx⟩
          have hx_not : x ∉ said := by
            intro hxm
            exact disjoint_left.mp hbadA.2 (hx ▸ mem_singleton_self x) hxm
          have hbx_disj : Disjoint (block x) said := by
            rw [disjoint_left]
            intro y hy hys
            have hdiv : y.val / (b + 1) = x.val / (b + 1) := (mem_filter.mp hy).2
            exact hx_not ((ih y x hdiv).mp hys)
          have hcard_union : (said ∪ block x).card ≤ N := by
            simpa using card_le_univ (said ∪ block x)
          rw [card_union_of_disjoint hbx_disj.symm, hblock_card x] at hcard_union
          have hcard1 : (said ∪ A hist).card = said.card + 1 := by
            rw [card_union_of_disjoint hbadA.2.symm, hcardA]
          have hb0 : b = 0 := by omega
          intro u v huv
          have hbu : block x = {x} := by
            have h1 : (block x).card = 1 := by rw [hblock_card, hb0]
            have hxmem : x ∈ block x := by simp [block]
            exact eq_singleton_iff_unique_mem.mpr ⟨hxmem, fun z hz => by
              by_contra hzx
              have : 2 ≤ (block x).card :=
                one_lt_card.mpr ⟨z, hz, x, hxmem, hzx⟩
              omega⟩
          simp only [hx, mem_union, mem_singleton]
          constructor
          · rintro (hu | rfl)
            · exact Or.inl ((ih u v huv).mp hu)
            · have hvmem : v ∈ block u := by simp [block, huv.symm]
              rw [hbu, mem_singleton] at hvmem
              exact Or.inr hvmem
          · rintro (hv | rfl)
            · exact Or.inl ((ih u v huv).mpr hv)
            · have humem : u ∈ block v := by simp [block, huv]
              rw [hbu, mem_singleton] at humem
              exact Or.inr humem
        · exfalso
          push Not at hbadA
          have hsaid_lt : said.card < N := by
            have := card_le_univ said
            simp only [Fintype.card_fin] at this
            omega
          have hcardA : (A hist).card = 1 := by
            rw [hbadA.1]; exact min_eq_left (by omega)
          rcases card_eq_one.mp hcardA with ⟨x, hx⟩
          have hx_not : x ∉ said := by
            intro hxm
            exact disjoint_left.mp hbadA.2 (hx ▸ mem_singleton_self x) hxm
          have hbx_disj : Disjoint (block x) said := by
            rw [disjoint_left]
            intro y hy hys
            have hdiv : y.val / (b + 1) = x.val / (b + 1) := (mem_filter.mp hy).2
            exact hx_not ((ih y x hdiv).mp hys)
          have hst' : B.transition (A hist) st (2 * r + 1) = enc x := by
            simp [B, bobLogSpaceStrategy, hx, enc]
          have hmvB : B.move (B.transition (A hist) st (2 * r + 1)) = (block x).erase x := by
            rw [hst']; simp [B, bobLogSpaceStrategy, enc, block, x.2]
          have hx_mem_block : x ∈ block x := by simp [block]
          have hmvB_card : ((block x).erase x).card = b := by
            rw [card_erase_of_mem hx_mem_block, hblock_card x]
            omega
          have hcard_union : (said ∪ block x).card ≤ N := by
            simpa using card_le_univ (said ∪ block x)
          rw [card_union_of_disjoint hbx_disj.symm, hblock_card x] at hcard_union
          have hcard1 : (said ∪ A hist).card = said.card + 1 := by
            rw [card_union_of_disjoint hbadA.2.symm, hcardA]
          have hminB : min b (N - (said ∪ A hist).card) = b := min_eq_left (by omega)
          have hmvB_disj : Disjoint ((block x).erase x) (said ∪ A hist) := by
            rw [disjoint_union_right]
            refine ⟨hbx_disj.mono_left (erase_subset _ _), ?_⟩
            rw [hx, disjoint_singleton_right]
            exact notMem_erase x (block x)
          rw [hmvB, hmvB_card, hminB] at hbadB
          exact hbadB.elim (fun h => h rfl) (fun h => h hmvB_disj)
        · push Not at hbadA hbadB
          have hsaid_lt : said.card < N := by
            have := card_le_univ said
            simp only [Fintype.card_fin] at this
            omega
          have hcardA : (A hist).card = 1 := by
            rw [hbadA.1]; exact min_eq_left (by omega)
          rcases card_eq_one.mp hcardA with ⟨x, hx⟩
          have hst' : B.transition (A hist) st (2 * r + 1) = enc x := by
            simp [B, bobLogSpaceStrategy, hx, enc]
          have hmvB : B.move (B.transition (A hist) st (2 * r + 1)) = (block x).erase x := by
            rw [hst']; simp [B, bobLogSpaceStrategy, enc, block, x.2]
          rw [hmvB, hx]
          have hcomb : said ∪ {x} ∪ (block x).erase x = said ∪ block x := by
            ext z
            simp only [mem_union, mem_singleton, mem_erase]
            by_cases hzx : z = x
            · subst hzx; simp [block]
            · simp [hzx]
          rw [hcomb]
          intro u v huv
          simp only [mem_union, block, mem_filter, mem_univ, true_and]
          rw [ih u v huv, huv]
  have hfin := hinv N
  cases h : playABRounds B A N with
  | bobLost => rw [h] at hfin; exact False.elim hfin
  | aliceLost => simp
  | ongoing _ _ _ => simp

/-- Theorem 19: If `(b + 1) ∣ N` (with `0 < N`), Bob has a winning strategy in the `(1, b)`-mirror
game using `Nat.clog 2 N` bits of memory (`O(log N)` state space). -/
theorem theorem19_bob_log_space_strategy {N b : ℕ} (hN : 0 < N) (hdvd : (b + 1) ∣ N) :
    ∃ B : ABBobStrategy N 1 b (Nat.clog 2 N), B.IsWinning :=
  ⟨bobLogSpaceStrategy N b hN, bobLogSpaceStrategy_isWinning hN hdvd⟩

/-! ### Occurring Sets and State Labels for the `(a, b)`-Mirror Game -/

/-- The collection `𝒮_r` of `r`-occurring subsets in the `(a, b)`-mirror game against Bob's
strategy `B`. -/
noncomputable def abOccurringSets {N a b m : ℕ} (B : ABBobStrategy N a b m) (r : ℕ) :
    Finset (Finset (Fin N)) := by
  classical
  exact univ.filter fun S => ∃ (A : ABAliceStrategy N) (hist : List (Finset (Fin N)))
    (st : Fin (2 ^ m)), playABRounds B A r = .ongoing hist S st

/-- The collection `𝒰_x` of `r`-occurring subsets labeling Bob's memory state `x` after `r`
rounds. -/
noncomputable def abStateLabels {N a b m : ℕ} (B : ABBobStrategy N a b m) (r : ℕ)
    (x : Fin (2 ^ m)) : Finset (Finset (Fin N)) := by
  classical
  exact univ.filter fun S => ∃ (A : ABAliceStrategy N) (hist : List (Finset (Fin N))),
    playABRounds B A r = .ongoing hist S x

theorem mem_abOccurringSets_iff {N a b m : ℕ} {B : ABBobStrategy N a b m} {r : ℕ}
    {S : Finset (Fin N)} :
    S ∈ abOccurringSets B r ↔
      ∃ (A : ABAliceStrategy N) (hist : List (Finset (Fin N))) (st : Fin (2 ^ m)),
        playABRounds B A r = .ongoing hist S st := by
  classical
  simp [abOccurringSets]

theorem mem_abStateLabels_iff {N a b m : ℕ} {B : ABBobStrategy N a b m} {r : ℕ}
    {x : Fin (2 ^ m)} {S : Finset (Fin N)} :
    S ∈ abStateLabels B r x ↔
      ∃ (A : ABAliceStrategy N) (hist : List (Finset (Fin N))),
        playABRounds B A r = .ongoing hist S x := by
  classical
  simp [abStateLabels]

theorem abOccurringSets_subset_biUnion_abStateLabels {N a b m : ℕ} (B : ABBobStrategy N a b m)
    (r : ℕ) :
    abOccurringSets B r ⊆ univ.biUnion (abStateLabels B r) := by
  intro S hS
  rw [mem_abOccurringSets_iff] at hS
  rcases hS with ⟨A, hist, st, hplay⟩
  exact mem_biUnion.mpr ⟨st, mem_univ st, mem_abStateLabels_iff.mpr ⟨A, hist, hplay⟩⟩

/-- Alice's greedy targeting strategy for a subset `T` in the `(a, b)`-mirror game: pick as many
unsaid elements from `T` as possible (up to `a`), padded with unsaid elements outside `T`. -/
private def greedyTargetAlice {N : ℕ} (a : ℕ) (T : Finset (Fin N)) : ABAliceStrategy N :=
  fun hist =>
    let S := histUnion hist
    let inT := takeSmallest (T \ S) a
    let pad := takeSmallest ((univ \ S) \ T) (min a (N - S.card) - inT.card)
    inT ∪ pad

/-- Generalized Lemma 12: For `0 < a`, `0 < b`, any winning strategy `B` for Bob, and `r` with
`r * (a + b) ≤ N`, the collection `abOccurringSets B r` is `(a + b, r)`-covering. -/
theorem abOccurring_isCovering {N a b m : ℕ} {B : ABBobStrategy N a b m}
    (ha : 0 < a) (hb : 0 < b) (hwin : B.IsWinning) {r : ℕ} (hr : r * (a + b) ≤ N) :
    IsCovering (a + b) r (abOccurringSets B r) := by
  refine ⟨?_, ?_⟩
  · intro S hS
    rw [mem_abOccurringSets_iff] at hS
    rcases hS with ⟨A, hist, st, hplay⟩
    have hc := (playABRounds_ongoing_inv B A ha hb hr hplay).1
    rw [hc, mul_comm]
  · intro T hT
    let A := greedyTargetAlice a T
    have hstep : ∀ j : ℕ, j ≤ r →
        ∃ (hist : List (Finset (Fin N))) (S : Finset (Fin N)) (st : Fin (2 ^ m)),
          playABRounds B A j = .ongoing hist S st ∧ (T \ S).card ≤ r - j := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨[], ∅, B.init, rfl, ?_⟩
        simp [hT]
      | succ j ih =>
        intro hjr
        obtain ⟨h₀, s₀, st₀, hplay₀, hcard₀⟩ := ih (by omega)
        have hjab : j * (a + b) ≤ N := by nlinarith
        obtain ⟨hs₀, _, hu₀⟩ := playABRounds_ongoing_inv B A ha hb hjab hplay₀
        have hne0 : s₀.card ≠ N := by nlinarith
        set inT := takeSmallest (T \ s₀) a
        set pad := takeSmallest ((univ \ s₀) \ T) (min a (N - s₀.card) - inT.card)
        have hAh₀ : A h₀ = inT ∪ pad := by simp [A, greedyTargetAlice, hu₀, inT, pad]
        have hinT_sub : inT ⊆ T \ s₀ := takeSmallest_subset _ _
        have hpad_sub : pad ⊆ (univ \ s₀) \ T := takeSmallest_subset _ _
        have hdisj_ip : Disjoint inT pad := by
          rw [disjoint_left]
          intro x hx hxp
          exact (mem_sdiff.mp (hpad_sub hxp)).2 (mem_sdiff.mp (hinT_sub hx)).1
        have hdisj_A : Disjoint (A h₀) s₀ := by
          rw [hAh₀, disjoint_union_left]
          exact ⟨disjoint_left.mpr fun x hx => (mem_sdiff.mp (hinT_sub hx)).2,
            disjoint_left.mpr fun x hx => (mem_sdiff.mp (mem_sdiff.mp (hpad_sub hx)).1).2⟩
        have hinT_card : inT.card = min a (T \ s₀).card := takeSmallest_card _ _
        have hrem_split : (T \ s₀).card + ((univ \ s₀) \ T).card = N - s₀.card := by
          have hdisj_u : Disjoint (T \ s₀) ((univ \ s₀) \ T) := by
            rw [disjoint_left]; intro x hx1 hx2
            exact (mem_sdiff.mp hx2).2 (mem_sdiff.mp hx1).1
          have hunion : (T \ s₀) ∪ ((univ \ s₀) \ T) = univ \ s₀ := by
            ext x; simp only [mem_union, mem_sdiff, mem_univ, true_and]; tauto
          rw [← card_union_of_disjoint hdisj_u, hunion,
            card_sdiff_of_subset (subset_univ s₀), card_univ, Fintype.card_fin]
        have hpad_card : pad.card = min a (N - s₀.card) - inT.card := by
          rw [takeSmallest_card]
          apply min_eq_left
          omega
        have hA_card : (A h₀).card = min a (N - s₀.card) := by
          rw [hAh₀, card_union_of_disjoint hdisj_ip, hpad_card]
          have hle : inT.card ≤ min a (N - s₀.card) := by
            rw [hinT_card]
            exact min_le_min le_rfl (by omega)
          omega
        have hnotBadA : ¬ ((A h₀).card ≠ min a (N - s₀.card) ∨ ¬ Disjoint (A h₀) s₀) := by
          push Not; exact ⟨hA_card, hdisj_A⟩
        have hs₀_add_a : s₀.card + a ≤ N := by nlinarith
        have hminA : min a (N - s₀.card) = a := min_eq_left (by omega)
        set s₁ := s₀ ∪ A h₀
        set h₁ := h₀ ++ [A h₀]
        have hs₁_card : s₁.card = j * (a + b) + a := by
          rw [card_union_of_disjoint hdisj_A.symm, hs₀, hA_card, hminA]
        have hne1 : s₁.card ≠ N := by nlinarith
        have hnotLostB : playABRounds B A (j + 1) ≠ .bobLost := fun hl =>
          hwin A (playABRounds_bobLost_mono B A (by nlinarith) hl)
        set st' := B.transition (A h₀) st₀ (2 * j + 1)
        set mvB := B.move st'
        have hnotBadB : ¬ (mvB.card ≠ min b (N - s₁.card) ∨ ¬ Disjoint mvB s₁) := by
          intro hbadB
          apply hnotLostB
          rw [playABRounds_succ, hplay₀]
          exact playABRound_bobLost B A j h₀ s₀ st₀ hne0 hnotBadA hne1 hbadB
        have hplay₁ : playABRounds B A (j + 1) = .ongoing (h₁ ++ [mvB]) (s₁ ∪ mvB) st' := by
          rw [playABRounds_succ, hplay₀]
          exact playABRound_ongoing B A j h₀ s₀ st₀ hne0 hnotBadA hne1 hnotBadB
        refine ⟨h₁ ++ [mvB], s₁ ∪ mvB, st', hplay₁, ?_⟩
        by_cases hTne : (T \ s₀).Nonempty
        · have hinT_pos : 1 ≤ inT.card := by
            rw [hinT_card]
            have : 1 ≤ (T \ s₀).card := card_pos.mpr hTne
            omega
          have hsub_sdiff : T \ (s₁ ∪ mvB) ⊆ (T \ s₀) \ inT := by
            intro x hx
            simp only [mem_sdiff, mem_union, s₁, hAh₀, not_or] at hx ⊢
            exact ⟨⟨hx.1, hx.2.1.1⟩, hx.2.1.2.1⟩
          have hcard_le : (T \ (s₁ ∪ mvB)).card ≤ (T \ s₀).card - inT.card := by
            calc (T \ (s₁ ∪ mvB)).card
                ≤ ((T \ s₀) \ inT).card := card_le_card hsub_sdiff
              _ = (T \ s₀).card - inT.card := card_sdiff_of_subset hinT_sub
          omega
        · rw [not_nonempty_iff_eq_empty] at hTne
          have hempty : T \ (s₁ ∪ mvB) = ∅ := Finset.subset_empty.mp (by
            rw [← hTne]
            exact sdiff_subset_sdiff Subset.rfl (subset_union_left.trans subset_union_left))
          rw [hempty, card_empty]
          exact Nat.zero_le _
    obtain ⟨hist, S, st, hplay, hdiff⟩ := hstep r le_rfl
    have hdiff0 : (T \ S).card = 0 := by omega
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hdiff0
    exact ⟨S, mem_abOccurringSets_iff.mpr ⟨A, hist, st, hplay⟩, hdiff0⟩

/-! ### Lemma 23: Modular Difference Restriction for `(a, b)`-Mirror Games -/

/-- Alice's avoidance strategy after round `r`: pick the `min a (N - |S|)` smallest elements not
in `S ∪ D`. -/
private def avoidDAlice {N : ℕ} (a : ℕ) (D : Finset (Fin N)) : ABAliceStrategy N :=
  fun hist =>
    let S := histUnion hist
    takeSmallest (univ \ (S ∪ D)) (min a (N - S.card))

/-- Lemma 23 (valid for ANY `p = a + b`, prime or composite):
If `0 < a`, `0 < b`, `a + b = p`, `a ≤ N % p`, `B` is a winning strategy for Bob in the
`(a, b)`-mirror game, `r * p ≤ N`, and `S₁, S₂` are distinct `r`-occurring labels of Bob's memory
state `x`, then `N % p - a < (S₁ \ S₂).card % p`. -/
theorem lemma23_ab_sdiff_mod {N a b p m : ℕ} {B : ABBobStrategy N a b m}
    (ha : 0 < a) (hb : 0 < b) (hp : a + b = p) (hk : a ≤ N % p)
    (hwin : B.IsWinning) {r : ℕ} (hr : r * p ≤ N) {x : Fin (2 ^ m)}
    {S₁ S₂ : Finset (Fin N)} (hS₁ : S₁ ∈ abStateLabels B r x) (hS₂ : S₂ ∈ abStateLabels B r x)
    (hne : S₁ ≠ S₂) :
    N % p - a < (S₁ \ S₂).card % p := by
  by_contra hle
  push Not at hle
  set k := N % p
  have hp_pos : 0 < p := by omega
  have hk_lt : k < p := Nat.mod_lt N hp_pos
  rcases mem_abStateLabels_iff.mp hS₁ with ⟨A₁, hist₁, hplay₁⟩
  rcases mem_abStateLabels_iff.mp hS₂ with ⟨A₂, hist₂, hplay₂⟩
  have hrab : r * (a + b) ≤ N := by rwa [hp]
  obtain ⟨hcard₁, hlen₁, hu₁⟩ := playABRounds_ongoing_inv B A₁ ha hb hrab hplay₁
  obtain ⟨hcard₂, hlen₂, hu₂⟩ := playABRounds_ongoing_inv B A₂ ha hb hrab hplay₂
  set D₁ := S₁ \ S₂
  set D₂ := S₂ \ S₁
  set D := D₁ ∪ D₂
  have hdisjD : Disjoint D₁ D₂ := disjoint_sdiff_sdiff
  have hD₁_eq_D₂ : D₁.card = D₂.card := by
    have h1 : (S₁ ∩ S₂).card + D₁.card = S₁.card := card_inter_add_card_sdiff S₁ S₂
    have h2 : (S₂ ∩ S₁).card + D₂.card = S₂.card := card_inter_add_card_sdiff S₂ S₁
    rw [inter_comm] at h2
    omega
  set d := D₁.card
  have hd_pos : 0 < d := by
    by_contra h0
    have hD₁e : D₁ = ∅ := card_eq_zero.mp (by omega)
    have hD₂e : D₂ = ∅ := card_eq_zero.mp (by omega)
    exact hne (Subset.antisymm (sdiff_eq_empty_iff_subset.mp hD₁e)
      (sdiff_eq_empty_iff_subset.mp hD₂e))
  have hDcard : D.card = 2 * d := by
    rw [card_union_of_disjoint hdisjD]; omega
  have hbound : r * p + d ≤ N := by
    have hdisj : Disjoint S₁ D₂ := disjoint_sdiff
    have hleN : (S₁ ∪ D₂).card ≤ N := by simpa using card_le_univ (S₁ ∪ D₂)
    rw [card_union_of_disjoint hdisj, hcard₁, hp, ← hD₁_eq_D₂] at hleN
    exact hleN
  set k₁ := d % p
  set q := (N - d) / p
  have hq_ge_r : r ≤ q := by
    have : r * p ≤ N - d := by omega
    exact (Nat.le_div_iff_mul_le hp_pos).mpr this
  have hqp_rem : N - q * p = d + (k - k₁) := by
    have hNdiv : p * (N / p) + k = N := Nat.div_add_mod N p
    have hddiv : p * (d / p) + k₁ = d := Nat.div_add_mod d p
    have hdiv_le : d / p ≤ N / p := Nat.div_le_div_right (by omega)
    have hle_prod : p * (d / p) ≤ p * (N / p) := Nat.mul_le_mul_left p hdiv_le
    have hsub : N - d = p * (N / p - d / p) + (k - k₁) := by
      have : p * (N / p - d / p) = p * (N / p) - p * (d / p) := Nat.mul_sub_left_distrib _ _ _
      omega
    have hq_eq : q = N / p - d / p := by
      dsimp only [q]
      rw [hsub, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega : k - k₁ < p), add_zero]
    rw [hq_eq]
    have : (N / p - d / p) * p = p * (N / p) - p * (d / p) := by
      rw [mul_comm, Nat.mul_sub_left_distrib]
    omega
  have hq_lt_N : q + 1 ≤ N := by
    have hqp_le : q * p ≤ N - d := Nat.div_mul_le_self (N - d) p
    have hqp_le_N : q * p + d ≤ N := by omega
    have hp2 : 2 ≤ p := by omega
    nlinarith
  let A₁' : ABAliceStrategy N := fun h => if h.length < 2 * r then A₁ h else avoidDAlice a D h
  let A₂' : ABAliceStrategy N := fun h => if h.length < 2 * r then A₂ h else avoidDAlice a D h
  have hplay₁' : playABRounds B A₁' r = .ongoing hist₁ S₁ x := by
    rw [playABRounds_congr_alice B A₁' A₁ ha hb hrab (fun h hl => by simp [A₁', hl])]
    exact hplay₁
  have hplay₂' : playABRounds B A₂' r = .ongoing hist₂ S₂ x := by
    rw [playABRounds_congr_alice B A₂' A₂ ha hb hrab (fun h hl => by simp [A₂', hl])]
    exact hplay₂
  have hS₁_inter_D : S₁ ∩ D = D₁ := by
    ext z; simp only [mem_inter, D, mem_union, D₁, D₂, mem_sdiff]; tauto
  have hS₂_inter_D : S₂ ∩ D = D₂ := by
    ext z; simp only [mem_inter, D, mem_union, D₁, D₂, mem_sdiff]; tauto
  have hS₁_sdiff_D : S₁ \ D = S₂ \ D := by
    ext z; simp only [mem_sdiff, D, mem_union, D₁, D₂]; tauto
  have hlockstep : ∀ t : ℕ, t ≤ q - r →
      ∃ (h₁ h₂ : List (Finset (Fin N))) (U₁ U₂ : Finset (Fin N)) (y : Fin (2 ^ m)),
        playABRounds B A₁' (r + t) = .ongoing h₁ U₁ y ∧
        playABRounds B A₂' (r + t) = .ongoing h₂ U₂ y ∧
        U₁ ∩ D = D₁ ∧ U₂ ∩ D = D₂ ∧ U₁ \ D = U₂ \ D := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨hist₁, hist₂, S₁, S₂, x, by simpa using hplay₁', by simpa using hplay₂',
        hS₁_inter_D, hS₂_inter_D, hS₁_sdiff_D⟩
    | succ t ih =>
      intro ht
      obtain ⟨h₁, h₂, U₁, U₂, y, hp₁, hp₂, hU₁D, hU₂D, hUeq⟩ := ih (by omega)
      have hrtab : (r + t) * (a + b) ≤ N := by
        rw [hp]
        have : (r + t) * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
        omega
      obtain ⟨hc₁, hl₁, hu₁'⟩ := playABRounds_ongoing_inv B A₁' ha hb hrtab hp₁
      obtain ⟨hc₂, hl₂, hu₂'⟩ := playABRounds_ongoing_inv B A₂' ha hb hrtab hp₂
      have hrt1_le : (r + t) * p + p ≤ q * p := by
        have : (r + t + 1) * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
        linarith
      have hne1 : U₁.card ≠ N := by rw [hc₁, hp]; omega
      have hne2 : U₂.card ≠ N := by rw [hc₂, ← hc₁]; exact hne1
      have hforbid_eq : U₁ ∪ D = U₂ ∪ D := by
        ext z
        simp only [mem_union]
        by_cases hzD : z ∈ D
        · simp [hzD]
        · have hiff := Finset.ext_iff.mp hUeq z
          simpa [mem_sdiff, hzD] using hiff
      have hU₁D_card : (U₁ ∪ D).card = U₁.card + d := by
        have h1 := card_union_add_card_inter U₁ D
        rw [hU₁D, hDcard] at h1
        omega
      have havail_card : (univ \ (U₁ ∪ D)).card = N - (U₁.card + d) := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU₁D_card]
      have hminA : min a (N - U₁.card) = a := by
        apply min_eq_left
        rw [hc₁, hp]
        omega
      have hA_eq : A₁' h₁ = A₂' h₂ := by
        dsimp only [A₁', A₂', avoidDAlice]
        have h1lt : ¬ h₁.length < 2 * r := by omega
        have h2lt : ¬ h₂.length < 2 * r := by omega
        simp only [h1lt, h2lt, ↓reduceIte, hu₁', hu₂', hforbid_eq, hc₁, hc₂]
      set mvA := A₁' h₁
      have hmvA_sub : mvA ⊆ univ \ (U₁ ∪ D) := by
        dsimp only [mvA, A₁', avoidDAlice]
        have h1lt : ¬ h₁.length < 2 * r := by omega
        simp only [h1lt, ↓reduceIte, hu₁']
        exact takeSmallest_subset _ _
      have hmvA_card : mvA.card = min a (N - U₁.card) := by
        dsimp only [mvA, A₁', avoidDAlice]
        have h1lt : ¬ h₁.length < 2 * r := by omega
        simp only [h1lt, ↓reduceIte, hu₁', takeSmallest_card, havail_card, hminA]
        apply min_eq_left
        rw [hc₁, hp]
        omega
      have hmvA_disj1 : Disjoint mvA U₁ := disjoint_left.mpr fun z hz =>
        fun hzu => (mem_sdiff.mp (hmvA_sub hz)).2 (mem_union_left D hzu)
      have hmvA_disj2 : Disjoint mvA U₂ := disjoint_left.mpr fun z hz =>
        fun hzu => (mem_sdiff.mp (hmvA_sub hz)).2 (hforbid_eq ▸ mem_union_left D hzu)
      have hmvA_disjD : Disjoint mvA D := disjoint_left.mpr fun z hz =>
        fun hzd => (mem_sdiff.mp (hmvA_sub hz)).2 (mem_union_right U₁ hzd)
      have hnotBadA1 : ¬ (mvA.card ≠ min a (N - U₁.card) ∨ ¬ Disjoint mvA U₁) := by
        push Not; exact ⟨hmvA_card, hmvA_disj1⟩
      have hU_card_eq : U₁.card = U₂.card := hc₁.trans hc₂.symm
      have hnotBadA2 : ¬ ((A₂' h₂).card ≠ min a (N - U₂.card) ∨ ¬ Disjoint (A₂' h₂) U₂) := by
        push Not; rw [← hA_eq, ← hU_card_eq]; exact ⟨hmvA_card, hmvA_disj2⟩
      set U₁' := U₁ ∪ mvA
      set U₂' := U₂ ∪ mvA
      have hc₁' : U₁'.card = (r + t) * p + a := by
        rw [card_union_of_disjoint hmvA_disj1.symm, hc₁, hp, hmvA_card, hminA]
      have hc₂' : U₂'.card = (r + t) * p + a := by
        rw [card_union_of_disjoint hmvA_disj2.symm, hc₂, hp, hmvA_card, hminA]
      have hne1' : U₁'.card ≠ N := by rw [hc₁']; omega
      have hne2' : (U₂ ∪ A₂' h₂).card ≠ N := by rw [← hA_eq]; change U₂'.card ≠ N; rw [hc₂']; omega
      set y' := B.transition mvA y (2 * (r + t) + 1)
      set mvB := B.move y'
      have hnotLost1 : playABRounds B A₁' (r + t + 1) ≠ .bobLost := fun hl =>
        hwin A₁' (playABRounds_bobLost_mono B A₁' (by omega) hl)
      have hnotLost2 : playABRounds B A₂' (r + t + 1) ≠ .bobLost := fun hl =>
        hwin A₂' (playABRounds_bobLost_mono B A₂' (by omega) hl)
      have hnotBadB1 : ¬ (mvB.card ≠ min b (N - U₁'.card) ∨ ¬ Disjoint mvB U₁') := by
        intro hbadB
        apply hnotLost1
        rw [playABRounds_succ, hp₁]
        exact playABRound_bobLost B A₁' (r + t) h₁ U₁ y hne1 hnotBadA1 hne1' hbadB
      have hnotBadB2 : ¬ (mvB.card ≠ min b (N - U₂'.card) ∨ ¬ Disjoint mvB U₂') := by
        intro hbadB
        apply hnotLost2
        rw [playABRounds_succ, hp₂]
        exact playABRound_bobLost B A₂' (r + t) h₂ U₂ y hne2 hnotBadA2 hne2' (by
          rw [← hA_eq]; exact hbadB)
      push Not at hnotBadB1 hnotBadB2
      have hmvB_disjD : Disjoint mvB D := by
        rw [disjoint_left]
        intro z hz hzD
        rcases mem_union.mp hzD with hz1 | hz2
        · exact disjoint_left.mp hnotBadB1.2 hz
            (mem_union_left mvA (mem_inter.mp (hU₁D.symm ▸ hz1)).1)
        · exact disjoint_left.mp hnotBadB2.2 hz
            (mem_union_left mvA (mem_inter.mp (hU₂D.symm ▸ hz2)).1)
      refine ⟨h₁ ++ [mvA] ++ [mvB], h₂ ++ [mvA] ++ [mvB], U₁' ∪ mvB, U₂' ∪ mvB, y', ?_, ?_,
        ?_, ?_, ?_⟩
      · rw [show r + (t + 1) = r + t + 1 by omega, playABRounds_succ, hp₁]
        exact playABRound_ongoing B A₁' (r + t) h₁ U₁ y hne1 hnotBadA1 hne1' (by
          push Not; exact hnotBadB1)
      · rw [show r + (t + 1) = r + t + 1 by omega, playABRounds_succ, hp₂]
        have hgo := playABRound_ongoing B A₂' (r + t) h₂ U₂ y hne2 hnotBadA2 hne2' (by
          rw [← hA_eq]; push Not; exact hnotBadB2)
        simpa only [← hA_eq] using hgo
      · ext z
        simp only [mem_inter, mem_union, U₁']
        constructor
        · rintro ⟨(hz | hz) | hz, hzD⟩
          · exact hU₁D ▸ mem_inter.mpr ⟨hz, hzD⟩
          · exact absurd hzD (disjoint_left.mp hmvA_disjD hz)
          · exact absurd hzD (disjoint_left.mp hmvB_disjD hz)
        · intro hz
          have h := mem_inter.mp (hU₁D.symm ▸ hz)
          exact ⟨Or.inl (Or.inl h.1), h.2⟩
      · ext z
        simp only [mem_inter, mem_union, U₂']
        constructor
        · rintro ⟨(hz | hz) | hz, hzD⟩
          · exact hU₂D ▸ mem_inter.mpr ⟨hz, hzD⟩
          · exact absurd hzD (disjoint_left.mp hmvA_disjD hz)
          · exact absurd hzD (disjoint_left.mp hmvB_disjD hz)
        · intro hz
          have h := mem_inter.mp (hU₂D.symm ▸ hz)
          exact ⟨Or.inl (Or.inl h.1), h.2⟩
      · ext z
        simp only [mem_sdiff, mem_union, U₁', U₂']
        by_cases hzD : z ∈ D
        · simp [hzD]
        · have hiff := Finset.ext_iff.mp hUeq z
          simp only [mem_sdiff, hzD, not_false_eq_true, and_true] at hiff ⊢
          rw [hiff]
  obtain ⟨h₁, h₂, U₁, U₂, y, hp₁, hp₂, hU₁D, hU₂D, hUeq⟩ := hlockstep (q - r) le_rfl
  have hrqr : r + (q - r) = q := by omega
  rw [hrqr] at hp₁ hp₂
  have hqab : q * (a + b) ≤ N := by rw [hp]; omega
  obtain ⟨hc₁, hl₁, hu₁'⟩ := playABRounds_ongoing_inv B A₁' ha hb hqab hp₁
  obtain ⟨hc₂, hl₂, hu₂'⟩ := playABRounds_ongoing_inv B A₂' ha hb hqab hp₂
  have hne1 : U₁.card ≠ N := by rw [hc₁, hp]; omega
  have hne2 : U₂.card ≠ N := by rw [hc₂, ← hc₁]; exact hne1
  have hforbid_eq : U₁ ∪ D = U₂ ∪ D := by
    ext z; simp only [mem_union]
    by_cases hzD : z ∈ D
    · simp [hzD]
    · have hiff := Finset.ext_iff.mp hUeq z
      simpa [mem_sdiff, hzD] using hiff
  have hU₁D_card : (U₁ ∪ D).card = U₁.card + d := by
    have h1 := card_union_add_card_inter U₁ D
    rw [hU₁D, hDcard] at h1
    omega
  have havail_card : (univ \ (U₁ ∪ D)).card = k - k₁ := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU₁D_card, hc₁, hp]
    omega
  have hminA : min a (N - U₁.card) = a := by
    apply min_eq_left
    rw [hc₁, hp]
    omega
  have hA_eq : A₁' h₁ = A₂' h₂ := by
    dsimp only [A₁', A₂', avoidDAlice]
    have h1lt : ¬ h₁.length < 2 * r := by omega
    have h2lt : ¬ h₂.length < 2 * r := by omega
    simp only [h1lt, h2lt, ↓reduceIte, hu₁', hu₂', hforbid_eq, hc₁, hc₂]
  set mvA := A₁' h₁
  have hmvA_sub : mvA ⊆ univ \ (U₁ ∪ D) := by
    dsimp only [mvA, A₁', avoidDAlice]
    have h1lt : ¬ h₁.length < 2 * r := by omega
    simp only [h1lt, ↓reduceIte, hu₁']
    exact takeSmallest_subset _ _
  have hmvA_card : mvA.card = min a (N - U₁.card) := by
    dsimp only [mvA, A₁', avoidDAlice]
    have h1lt : ¬ h₁.length < 2 * r := by omega
    simp only [h1lt, ↓reduceIte, hu₁', takeSmallest_card, havail_card, hminA]
    apply min_eq_left
    omega
  have hmvA_disj1 : Disjoint mvA U₁ := disjoint_left.mpr fun z hz =>
    fun hzu => (mem_sdiff.mp (hmvA_sub hz)).2 (mem_union_left D hzu)
  have hmvA_disj2 : Disjoint mvA U₂ := disjoint_left.mpr fun z hz =>
    fun hzu => (mem_sdiff.mp (hmvA_sub hz)).2 (hforbid_eq ▸ mem_union_left D hzu)
  have hmvA_disjD : Disjoint mvA D := disjoint_left.mpr fun z hz =>
    fun hzd => (mem_sdiff.mp (hmvA_sub hz)).2 (mem_union_right U₁ hzd)
  have hnotBadA1 : ¬ (mvA.card ≠ min a (N - U₁.card) ∨ ¬ Disjoint mvA U₁) := by
    push Not; exact ⟨hmvA_card, hmvA_disj1⟩
  have hU_card_eq : U₁.card = U₂.card := hc₁.trans hc₂.symm
  have hnotBadA2 : ¬ ((A₂' h₂).card ≠ min a (N - U₂.card) ∨ ¬ Disjoint (A₂' h₂) U₂) := by
    push Not; rw [← hA_eq, ← hU_card_eq]; exact ⟨hmvA_card, hmvA_disj2⟩
  set U₁' := U₁ ∪ mvA
  set U₂' := U₂ ∪ mvA
  have hc₁' : U₁'.card = q * p + a := by
    rw [card_union_of_disjoint hmvA_disj1.symm, hc₁, hp, hmvA_card, hminA]
  have hc₂' : U₂'.card = q * p + a := by
    rw [card_union_of_disjoint hmvA_disj2.symm, hc₂, hp, hmvA_card, hminA]
  have hne1' : U₁'.card ≠ N := by rw [hc₁']; omega
  have hne2' : (U₂ ∪ A₂' h₂).card ≠ N := by rw [← hA_eq]; change U₂'.card ≠ N; rw [hc₂']; omega
  set y' := B.transition mvA y (2 * q + 1)
  set mvB := B.move y'
  have hnotLost1 : playABRounds B A₁' (q + 1) ≠ .bobLost := fun hl =>
    hwin A₁' (playABRounds_bobLost_mono B A₁' hq_lt_N hl)
  have hnotLost2 : playABRounds B A₂' (q + 1) ≠ .bobLost := fun hl =>
    hwin A₂' (playABRounds_bobLost_mono B A₂' hq_lt_N hl)
  have hnotBadB1 : ¬ (mvB.card ≠ min b (N - U₁'.card) ∨ ¬ Disjoint mvB U₁') := by
    intro hbadB
    apply hnotLost1
    rw [playABRounds_succ, hp₁]
    exact playABRound_bobLost B A₁' q h₁ U₁ y hne1 hnotBadA1 hne1' hbadB
  have hnotBadB2 : ¬ (mvB.card ≠ min b (N - U₂'.card) ∨ ¬ Disjoint mvB U₂') := by
    intro hbadB
    apply hnotLost2
    rw [playABRounds_succ, hp₂]
    exact playABRound_bobLost B A₂' q h₂ U₂ y hne2 hnotBadA2 hne2' (by
      rw [← hA_eq]; exact hbadB)
  push Not at hnotBadB1 hnotBadB2
  have hmvB_disjD : Disjoint mvB D := by
    rw [disjoint_left]
    intro z hz hzD
    rcases mem_union.mp hzD with hz1 | hz2
    · exact disjoint_left.mp hnotBadB1.2 hz
        (mem_union_left mvA (mem_inter.mp (hU₁D.symm ▸ hz1)).1)
    · exact disjoint_left.mp hnotBadB2.2 hz
        (mem_union_left mvA (mem_inter.mp (hU₂D.symm ▸ hz2)).1)
  have hmvB_sub : mvB ⊆ univ \ (U₁' ∪ D) := by
    intro z hz
    rw [mem_sdiff]
    refine ⟨mem_univ z, ?_⟩
    rw [mem_union]
    rintro (hz1 | hzD)
    · exact disjoint_left.mp hnotBadB1.2 hz hz1
    · exact disjoint_left.mp hmvB_disjD hz hzD
  have hU₁'D_card : (U₁' ∪ D).card = U₁'.card + d := by
    have hdisj_u : Disjoint (U₁ ∪ D) mvA := by
      rw [disjoint_union_left]
      exact ⟨hmvA_disj1.symm, hmvA_disjD.symm⟩
    have hunion : U₁' ∪ D = (U₁ ∪ D) ∪ mvA := union_right_comm U₁ mvA D
    rw [hunion, card_union_of_disjoint hdisj_u, hU₁D_card, hmvA_card, hminA, hc₁', hc₁, hp]
    omega
  have hle_rem : mvB.card ≤ k - k₁ - a := by
    calc mvB.card
        ≤ (univ \ (U₁' ∪ D)).card := card_le_card hmvB_sub
      _ = N - (U₁'.card + d) := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU₁'D_card]
      _ = k - k₁ - a := by
          rw [hc₁', add_assoc, ← Nat.sub_sub, hqp_rem, add_comm a d, ← Nat.sub_sub,
            Nat.add_sub_cancel_left]
  rw [hnotBadB1.1, hc₁'] at hle_rem
  have ha_le_sub : a ≤ k - k₁ := by
    have h1 : k₁ + a ≤ k - a + a := Nat.add_le_add_right hle a
    rw [Nat.sub_add_cancel hk] at h1
    exact Nat.le_sub_of_add_le (by rw [add_comm]; exact h1)
  have hremB : N - (q * p + a) = d + (k - k₁ - a) := by
    rw [← Nat.sub_sub, hqp_rem, Nat.add_sub_assoc ha_le_sub]
  rw [hremB] at hle_rem
  have hlt1 : k - k₁ - a < b := by
    have h1 : k - k₁ - a ≤ k - a := Nat.sub_le_sub_right (Nat.sub_le k k₁) a
    have h2 : k - a < b := Nat.sub_lt_left_of_lt_add hk (hp.symm ▸ hk_lt)
    exact lt_of_le_of_lt h1 h2
  have hlt2 : k - k₁ - a < d + (k - k₁ - a) := Nat.lt_add_of_pos_left hd_pos
  have hlt_min : k - k₁ - a < min b (d + (k - k₁ - a)) := lt_min hlt1 hlt2
  exact absurd hle_rem (not_le.mpr hlt_min)

/-! ### Claim 24, Theorem 21, and Theorem 20 -/

/-- `abStateLabels B r x` forms a `(p, univ.erase 0)`-Modtown whenever `a + b = p` and
`a ≤ N % p`. -/
theorem abStateLabels_isModtown {N a b p m : ℕ} [NeZero p] {B : ABBobStrategy N a b m}
    (ha : 0 < a) (hb : 0 < b) (hp : a + b = p) (hk : a ≤ N % p)
    (hwin : B.IsWinning) {r : ℕ} (hr : r * p ≤ N) (x : Fin (2 ^ m)) :
    IsModtown p (univ.erase (0 : ZMod p)) (abStateLabels B r x) := by
  refine ⟨?_, ?_⟩
  · intro S hS
    rcases mem_abStateLabels_iff.mp hS with ⟨A, hist, hplay⟩
    have hc : S.card = r * p := by
      have := (playABRounds_ongoing_inv B A ha hb (by rwa [hp]) hplay).1
      rwa [hp] at this
    rw [hc, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    exact notMem_erase 0 univ
  · intro S₁ h₁ S₂ h₂ hne
    have hmod := lemma23_ab_sdiff_mod ha hb hp hk hwin hr h₁ h₂ hne
    rcases mem_abStateLabels_iff.mp h₁ with ⟨A₁, hist₁, hplay₁⟩
    have hc₁ : S₁.card = r * p := by
      have := (playABRounds_ongoing_inv B A₁ ha hb (by rwa [hp]) hplay₁).1
      rwa [hp] at this
    have hadd : (S₁ ∩ S₂).card + (S₁ \ S₂).card = r * p := by
      rw [card_inter_add_card_sdiff, hc₁]
    have hne0 : ((S₁ ∩ S₂).card : ZMod p) ≠ 0 := by
      intro h0
      have hdvd_inter : p ∣ (S₁ ∩ S₂).card := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hdvd_sdiff : p ∣ (S₁ \ S₂).card := by
        rcases hdvd_inter with ⟨t, ht⟩
        refine ⟨r - t, ?_⟩
        have htr : t ≤ r := by nlinarith
        have hsub : p * (r - t) = p * r - p * t := Nat.mul_sub_left_distrib p r t
        have hcomm : r * p = p * r := mul_comm r p
        omega
      have hmod0 : (S₁ \ S₂).card % p = 0 := Nat.mod_eq_zero_of_dvd hdvd_sdiff
      omega
    exact mem_erase.mpr ⟨hne0, mem_univ _⟩

/-- Claim 24 (unconditional polynomial bound): For prime `p = a + b` and `a ≤ N % p`,
`|𝒰_x| ≤ ∑ i ∈ range p, C(N, i) ≤ (N + 1)^(p - 1)`. -/
theorem claim24_ab_stateLabels_card_le {N a b p m : ℕ} [Fact p.Prime]
    {B : ABBobStrategy N a b m} (ha : 0 < a) (hb : 0 < b) (hp : a + b = p) (hk : a ≤ N % p)
    (hwin : B.IsWinning) {r : ℕ} (hr : r * p ≤ N) (x : Fin (2 ^ m)) :
    (abStateLabels B r x).card ≤ (N + 1) ^ (p - 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hmod := abStateLabels_isModtown ha hb hp hk hwin hr x
  have hLcard : (univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have h1 := lemma5_modtown_card_le hmod
  rw [hLcard] at h1
  exact h1.trans (by simpa [Nat.sub_add_cancel hp_pos] using
    Cslib.sum_range_choose_le_add_one_pow N (p - 1))

/-- Claim 24 (verbatim bound for `1 ≤ r`, matching `r ∈ [n]`): `|𝒰_x| ≤ p * C(N, p - 1)`. -/
theorem claim24_ab_stateLabels_card_le_mul_choose {N a b p m : ℕ} [Fact p.Prime]
    {B : ABBobStrategy N a b m} (ha : 0 < a) (hb : 0 < b) (hp : a + b = p) (hk : a ≤ N % p)
    (hwin : B.IsWinning) {r : ℕ} (hr_pos : 1 ≤ r) (hr : r * p ≤ N) (x : Fin (2 ^ m)) :
    (abStateLabels B r x).card ≤ p * N.choose (p - 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  by_cases hN : 2 * (p - 1) ≤ N
  · have hmod := abStateLabels_isModtown ha hb hp hk hwin hr x
    have hLcard : (univ.erase (0 : ZMod p)).card = p - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have h1 := lemma5_modtown_card_le_mul_choose hmod (by rw [hLcard]; exact hN)
    simpa [hLcard, Nat.sub_add_cancel hp_pos] using h1
  · push Not at hN
    have hr1 : r = 1 := by
      by_contra hne
      have hr2 : 2 ≤ r := by omega
      have h2p : 2 * p ≤ N := (Nat.mul_le_mul_right p hr2).trans hr
      omega
    subst hr1
    have hsub : abStateLabels B 1 x ⊆ (univ : Finset (Fin N)).powersetCard p := by
      intro S hS
      rw [mem_powersetCard]
      refine ⟨subset_univ S, ?_⟩
      rcases mem_abStateLabels_iff.mp hS with ⟨A, hist, hplay⟩
      have hc := (playABRounds_ongoing_inv B A ha hb (by rwa [hp]) hplay).1
      rw [hp, one_mul] at hc
      exact hc
    have hcard_p : (abStateLabels B 1 x).card ≤ N.choose p := by
      calc (abStateLabels B 1 x).card
          ≤ ((univ : Finset (Fin N)).powersetCard p).card := card_le_card hsub
        _ = N.choose p := by simp [card_powersetCard]
    have hchoose_mul : N.choose p * p = N.choose (p - 1) * (N - (p - 1)) := by
      have h := Nat.choose_succ_right_eq N (p - 1)
      rwa [Nat.sub_add_cancel hp_pos] at h
    have hchoose_le : N.choose p ≤ N.choose (p - 1) := by
      have hmul_le : N.choose p * p ≤ N.choose (p - 1) * p := by
        rw [hchoose_mul]
        exact Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right hmul_le hp_pos
    calc (abStateLabels B 1 x).card
        ≤ N.choose p := hcard_p
      _ ≤ N.choose (p - 1) := hchoose_le
      _ ≤ p * N.choose (p - 1) := Nat.le_mul_of_pos_left _ hp_pos

/-- Theorem 21 (explicit non-asymptotic form): For prime `p = a + b` (`0 < a`, `0 < b`),
`a ≤ N % p`, and any winning strategy `B : ABBobStrategy N a b m` for Bob,
`(log₂(2^p + 1) - p) * N - p * log₂(N + 1) ≤ m`. -/
theorem theorem21_ab_bob_space_lower_bound {N a b p m : ℕ} [Fact p.Prime]
    {B : ABBobStrategy N a b m} (ha : 0 < a) (hb : 0 < b) (hp : a + b = p) (hk : a ≤ N % p)
    (hwin : B.IsWinning) :
    (Real.logb 2 ((2 ^ p + 1 : ℕ) : ℝ) - (p : ℝ)) * (N : ℝ) -
        (p : ℝ) * Real.logb 2 ((N : ℝ) + 1) ≤ (m : ℝ) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  set r := N / (2 ^ p + 1)
  have hr : r * p ≤ N := by
    have hple : p ≤ 2 ^ p + 1 := by
      have : p < 2 ^ p := Nat.lt_two_pow_self
      omega
    calc r * p ≤ r * (2 ^ p + 1) := Nat.mul_le_mul_left r hple
      _ ≤ N := Nat.div_mul_le_self N (2 ^ p + 1)
  have hcov : IsCovering p r (abOccurringSets B r) := by
    rw [← hp]
    exact abOccurring_isCovering ha hb hwin (by rwa [hp])
  have hlower : (2 : ℝ) ^ ((Real.logb 2 ((2 ^ p + 1 : ℕ) : ℝ) - (p : ℝ)) * (N : ℝ)) /
      ((N : ℝ) + 1) ≤ ((abOccurringSets B r).card : ℝ) :=
    covering_card_ge_two_rpow hcov
  have hupper_nat : (abOccurringSets B r).card ≤ 2 ^ m * (N + 1) ^ (p - 1) := by
    calc (abOccurringSets B r).card
        ≤ (univ.biUnion (abStateLabels B r)).card :=
          card_le_card (abOccurringSets_subset_biUnion_abStateLabels B r)
      _ ≤ ∑ x : Fin (2 ^ m), (abStateLabels B r x).card := card_biUnion_le
      _ ≤ ∑ _x : Fin (2 ^ m), (N + 1) ^ (p - 1) :=
          sum_le_sum fun x _ => claim24_ab_stateLabels_card_le ha hb hp hk hwin hr x
      _ = 2 ^ m * (N + 1) ^ (p - 1) := by simp
  have hupper : ((abOccurringSets B r).card : ℝ) ≤
      (2 : ℝ) ^ m * ((N : ℝ) + 1) ^ (p - 1) := by
    exact_mod_cast hupper_nat
  have hcomb : (2 : ℝ) ^ ((Real.logb 2 ((2 ^ p + 1 : ℕ) : ℝ) - (p : ℝ)) * (N : ℝ)) /
      ((N : ℝ) + 1) ^ p ≤ (2 : ℝ) ^ m := by
    have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hpow : ((N : ℝ) + 1) ^ p = ((N : ℝ) + 1) ^ (p - 1) * ((N : ℝ) + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((N : ℝ) + 1) ^ p), hpow]
    have h1 := (div_le_iff₀ hpos1).mp (hlower.trans hupper)
    linarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcomb
  rw [Real.logb_div (by positivity) (by positivity),
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
    Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  exact hlog

/-- Theorem 21 (`Ω(N)` form): Let `p` be a prime with `a + b = p` (`0 < a`, `0 < b`). There exist
`c > 0` and `N₀` such that for all `N ≥ N₀` with `N % p ∈ {a, ..., p - 1}`, any winning strategy
for Bob in the `(a, b)`-mirror game requires at least `c * N` bits of space. -/
theorem theorem21_ab_bob_space_omega {a b p : ℕ} [Fact p.Prime]
    (ha : 0 < a) (hb : 0 < b) (hp : a + b = p) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ (N m : ℕ) (B : ABBobStrategy N a b m), N₀ ≤ N → a ≤ N % p → B.IsWinning →
        c * (N : ℝ) ≤ (m : ℝ) := by
  set α := Real.logb 2 ((2 ^ p + 1 : ℕ) : ℝ) - (p : ℝ)
  have hα : 0 < α := covering_exponent_pos p
  have hlo : (fun N : ℕ => (p : ℝ) * Real.logb 2 ((N : ℝ) + 1)) =o[Filter.atTop]
      (fun N : ℕ => (N : ℝ)) :=
    logb_add_one_isLittleO.const_mul_left (p : ℝ)
  have hev := (Asymptotics.isLittleO_iff.mp hlo) (half_pos hα)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  refine ⟨α / 2, N₀, half_pos hα, fun N m B hN hk hwin => ?_⟩
  have hlb := theorem21_ab_bob_space_lower_bound ha hb hp hk hwin
  have hbound := hN₀ N hN
  have hnonneg : 0 ≤ (p : ℝ) * Real.logb 2 ((N : ℝ) + 1) :=
    mul_nonneg (Nat.cast_nonneg p)
      (Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Nat.cast_nonneg N)] at hbound
  linarith

/-- Theorem 20 (`Ω(N)` form): Let `p` be a prime. If `N` is not divisible by `p`, then any
winning strategy for Bob in the `(1, p - 1)`-mirror game requires `Ω(N)` space. -/
theorem theorem20_one_p_sub_one_bob_space_omega {p : ℕ} [Fact p.Prime] :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ (N m : ℕ) (B : ABBobStrategy N 1 (p - 1) m), N₀ ≤ N → ¬ p ∣ N → B.IsWinning →
        c * (N : ℝ) ≤ (m : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨c, N₀, hc, h⟩ := theorem21_ab_bob_space_omega (a := 1) (b := p - 1) (p := p)
    Nat.one_pos (by omega) (by omega)
  refine ⟨c, N₀, hc, fun N m B hN hndvd hwin => ?_⟩
  have hk : 1 ≤ N % p := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  exact h N m B hN hk hwin

/-! ### Theorem 22: Composite `a + b` and Matching Vector Families -/

/-- Theorem 22 (explicit single-`N` form): For any integer `m ≥ 2` (in particular composite `m`),
any `N` with `¬ m ∣ N`, and any winning strategy `B` for Bob in the `(1, m - 1)`-mirror game
using `s` bits of memory, there exists a matching vector family `(u, u)` over `(ZMod m)^N` of
size `K` satisfying `2 ^ ((log₂(2^m + 1) - m) * N - s) / (N + 1) ≤ K`. -/
theorem theorem22_composite_mvf_explicit {N m s : ℕ} (hm : 2 ≤ m) (hndvd : ¬ m ∣ N)
    {B : ABBobStrategy N 1 (m - 1) s} (hwin : B.IsWinning) :
    ∃ (K : ℕ) (u : Fin K → Fin N → ZMod m),
      IsMatchingVectorFamily u u ∧
      (2 : ℝ) ^ ((Real.logb 2 ((2 ^ m + 1 : ℕ) : ℝ) - (m : ℝ)) * (N : ℝ)) /
        (((N : ℝ) + 1) * (2 : ℝ) ^ s) ≤ (K : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hk : 1 ≤ N % m := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  set r := N / (2 ^ m + 1)
  have hr : r * m ≤ N := by
    have hmle : m ≤ 2 ^ m + 1 := by
      have : m < 2 ^ m := Nat.lt_two_pow_self
      omega
    calc r * m ≤ r * (2 ^ m + 1) := Nat.mul_le_mul_left r hmle
      _ ≤ N := Nat.div_mul_le_self N (2 ^ m + 1)
  have hcov : IsCovering m r (abOccurringSets B r) := by
    have hcov0 := abOccurring_isCovering Nat.one_pos (by omega) hwin (by rwa [h1m])
    rwa [h1m] at hcov0
  have hlower : (2 : ℝ) ^ ((Real.logb 2 ((2 ^ m + 1 : ℕ) : ℝ) - (m : ℝ)) * (N : ℝ)) /
      ((N : ℝ) + 1) ≤ ((abOccurringSets B r).card : ℝ) :=
    covering_card_ge_two_rpow hcov
  have hsum : (abOccurringSets B r).card ≤ ∑ x : Fin (2 ^ s), (abStateLabels B r x).card :=
    (card_le_card (abOccurringSets_subset_biUnion_abStateLabels B r)).trans card_biUnion_le
  have hne_states : (univ : Finset (Fin (2 ^ s))).Nonempty :=
    ⟨⟨0, by positivity⟩, mem_univ _⟩
  obtain ⟨x', _, hx'max⟩ :=
    exists_max_image univ (fun x : Fin (2 ^ s) => (abStateLabels B r x).card) hne_states
  have hpigeon_nat : (abOccurringSets B r).card ≤ 2 ^ s * (abStateLabels B r x').card := by
    calc (abOccurringSets B r).card
        ≤ ∑ x : Fin (2 ^ s), (abStateLabels B r x).card := hsum
      _ ≤ ∑ _x : Fin (2 ^ s), (abStateLabels B r x').card :=
          sum_le_sum fun x hx => hx'max x hx
      _ = 2 ^ s * (abStateLabels B r x').card := by simp
  have hpigeon : ((abOccurringSets B r).card : ℝ) ≤
      (2 : ℝ) ^ s * ((abStateLabels B r x').card : ℝ) := by
    exact_mod_cast hpigeon_nat
  have : NeZero m := ⟨by omega⟩
  have hmod := abStateLabels_isModtown (p := m) Nat.one_pos (by omega) h1m hk hwin hr x'
  set 𝒰 := abStateLabels B r x'
  let e : Fin 𝒰.card ≃ 𝒰 := (Fintype.equivFinOfCardEq (Fintype.card_coe 𝒰)).symm
  let u : Fin 𝒰.card → Fin N → ZMod m :=
    fun i coord => if coord ∈ (e i).1 then 1 else 0
  have hdot : ∀ i j : Fin 𝒰.card, u i ⬝ᵥ u j = (((e i).1 ∩ (e j).1).card : ZMod m) := by
    intro i j
    simp only [dotProduct, u, mul_ite, mul_one, mul_zero, ← ite_and, sum_boole]
    congr 2
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_inter]
    exact and_comm
  have hmvf : IsMatchingVectorFamily u u := by
    refine (InformationTheory.isMatchingVectorFamily_iff u u).mpr ⟨?_, ?_⟩
    · intro i
      rw [hdot i i, inter_self]
      have hnot := hmod.1 (e i).1 (e i).2
      by_contra hne0
      exact hnot (mem_erase.mpr ⟨hne0, mem_univ _⟩)
    · intro i j hij
      rw [hdot i j]
      have hneS : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
      exact (mem_erase.mp (hmod.2 (e i).1 (e i).2 (e j).1 (e j).2 hneS)).1
  refine ⟨𝒰.card, u, hmvf, ?_⟩
  have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  rw [div_le_iff₀ (mul_pos hpos1 hpos2)]
  have h1 := (div_le_iff₀ hpos1).mp (hlower.trans hpigeon)
  linarith

/-- Theorem 22: If Bob has an `o(N)`-space winning strategy in the `(1, m - 1)`-mirror game when
`N ≡ k (mod m)` with `0 < k < m`, then there exist `2 ^ (Ω(N))`-sized matching vector families
over `(ZMod m)^N` for all sufficiently large `N ≡ k (mod m)`. -/
theorem theorem22_composite_mvf {m k : ℕ} (hm : 2 ≤ m) (hk0 : 0 < k) (_hkm : k < m)
    {s : ℕ → ℕ} (hs : (fun N : ℕ => (s N : ℝ)) =o[Filter.atTop] (fun N : ℕ => (N : ℝ)))
    (hwin : ∀ N : ℕ, N % m = k → ∃ B : ABBobStrategy N 1 (m - 1) (s N), B.IsWinning) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N → N % m = k →
        ∃ (K : ℕ) (u : Fin K → Fin N → ZMod m),
          IsMatchingVectorFamily u u ∧ (2 : ℝ) ^ (c * (N : ℝ)) ≤ (K : ℝ) := by
  set α := Real.logb 2 ((2 ^ m + 1 : ℕ) : ℝ) - (m : ℝ)
  have hα : 0 < α := covering_exponent_pos m
  have hsum_lo : (fun N : ℕ => Real.logb 2 ((N : ℝ) + 1) + (s N : ℝ)) =o[Filter.atTop]
      (fun N : ℕ => (N : ℝ)) :=
    logb_add_one_isLittleO.add hs
  have hev := (Asymptotics.isLittleO_iff.mp hsum_lo) (half_pos hα)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  refine ⟨α / 2, N₀, half_pos hα, fun N hN hNmod => ?_⟩
  have hndvd : ¬ m ∣ N := fun h => by
    have := Nat.mod_eq_zero_of_dvd h
    omega
  obtain ⟨B, hBwin⟩ := hwin N hNmod
  obtain ⟨K, u, hmvf, hK⟩ := theorem22_composite_mvf_explicit hm hndvd hBwin
  refine ⟨K, u, hmvf, ?_⟩
  have hbound := hN₀ N hN
  have hnonneg : 0 ≤ Real.logb 2 ((N : ℝ) + 1) + (s N : ℝ) :=
    add_nonneg (Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N]))
      (Nat.cast_nonneg _)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Nat.cast_nonneg N)] at hbound
  have hpow_le : (2 : ℝ) ^ (α / 2 * (N : ℝ)) ≤
      (2 : ℝ) ^ (α * (N : ℝ)) / (((N : ℝ) + 1) * (2 : ℝ) ^ (s N)) := by
    have hpos : (0 : ℝ) < ((N : ℝ) + 1) * (2 : ℝ) ^ (s N) := by positivity
    rw [le_div_iff₀ hpos]
    have hrew : ((N : ℝ) + 1) * (2 : ℝ) ^ (s N) =
        (2 : ℝ) ^ (Real.logb 2 ((N : ℝ) + 1) + (s N : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (by positivity),
        Real.rpow_natCast]
    rw [hrew, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact hpow_le.trans hK

/-! ### Non-Vacuity Witness: Bob Has an `N`-Bit Winning Strategy in Every `(a, b)`-Mirror Game -/

/-- Non-vacuity witness: for all `N, a, b`, Bob has a deterministic winning strategy in the
`(a, b)`-mirror game using `N` bits of memory. -/
theorem exists_winning_abBobStrategy_linear_space (N a b : ℕ) :
    ∃ B : ABBobStrategy N a b N, B.IsWinning := by
  let enc : Finset (Fin N) ≃ Fin (2 ^ N) :=
    (Fintype.equivFin (Finset (Fin N))).trans
      (finCongr (by rw [Fintype.card_finset, Fintype.card_fin]))
  let pickBob : Finset (Fin N) → Finset (Fin N) :=
    fun S => takeSmallest (univ \ S) (min b (N - S.card))
  let B : ABBobStrategy N a b N :=
    { init := enc ∅
      transition := fun mvA st r =>
        let prev := enc.symm st
        let said := if r = 1 then mvA else (prev ∪ pickBob prev) ∪ mvA
        enc said
      move := fun st => pickBob (enc.symm st) }
  refine ⟨B, fun A => ?_⟩
  have hinv : ∀ r : ℕ, match playABRounds B A r with
      | .bobLost => False
      | .aliceLost => True
      | .ongoing _ said st =>
        (r = 0 ∧ said = ∅ ∧ st = enc ∅) ∨
        (0 < r ∧ said = enc.symm st ∪ pickBob (enc.symm st)) ∨
        (said.card = N) := by
    intro r
    induction r with
    | zero => exact Or.inl ⟨rfl, rfl, rfl⟩
    | succ r ih =>
      rw [playABRounds_succ]
      cases hprev : playABRounds B A r with
      | bobLost => rw [hprev] at ih; exact ih
      | aliceLost => simp [playABRound_aliceLost_eq]
      | ongoing hist said st =>
        rw [hprev] at ih
        simp only [playABRound_ongoing_eq]
        split_ifs with hfull hbadA hfull1 hbadB
        · exact Or.inr (Or.inr hfull)
        · trivial
        · exact Or.inr (Or.inr hfull1)
        · exfalso
          have hst_eq : B.transition (A hist) st (2 * r + 1) = enc (said ∪ A hist) := by
            dsimp only [B]
            rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨hrpos, hsaid⟩ | hcardN
            · simp
            · have hne1 : 2 * r + 1 ≠ 1 := by omega
              simp only [hne1, ↓reduceIte, ← hsaid]
            · exact absurd hcardN hfull
          have hmvB : B.move (B.transition (A hist) st (2 * r + 1)) =
              pickBob (said ∪ A hist) := by
            rw [hst_eq]; simp [B]
          have hsub : pickBob (said ∪ A hist) ⊆ univ \ (said ∪ A hist) :=
            takeSmallest_subset _ _
          have hdisj : Disjoint (pickBob (said ∪ A hist)) (said ∪ A hist) :=
            disjoint_left.mpr fun x hx => (mem_sdiff.mp (hsub hx)).2
          have hcard : (pickBob (said ∪ A hist)).card = min b (N - (said ∪ A hist).card) := by
            dsimp only [pickBob]
            rw [takeSmallest_card, card_sdiff_of_subset (subset_univ _),
              card_univ, Fintype.card_fin]
            exact min_eq_left (min_le_right _ _)
          rw [hmvB, hcard] at hbadB
          exact hbadB.elim (fun h => h rfl) (fun h => h hdisj)
        · right; left
          have hst_eq : B.transition (A hist) st (2 * r + 1) = enc (said ∪ A hist) := by
            dsimp only [B]
            rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨hrpos, hsaid⟩ | hcardN
            · simp
            · have hne1 : 2 * r + 1 ≠ 1 := by omega
              simp only [hne1, ↓reduceIte, ← hsaid]
            · exact absurd hcardN hfull
          refine ⟨Nat.succ_pos r, ?_⟩
          rw [hst_eq]
          simp [B]
  have hfin := hinv N
  cases h : playABRounds B A N with
  | bobLost => rw [h] at hfin; exact False.elim hfin
  | aliceLost => simp
  | ongoing _ _ _ => simp

end Papers.lipics_itcs_2019_36

end
