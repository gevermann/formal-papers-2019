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

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Space Lower Bound for Alice in the `(1, 1)`-Mirror Game

Formalizes Section 3 of the paper:
- `occurringSets` (`𝒮_r`) and `stateLabels` (`𝒰_x`),
- Lemma 12 (`lemma12_occurring_isCovering`),
- Lemma 13 (`lemma13_sdiff_odd`),
- Claim 14 (`claim14_stateLabels_card_le`),
- Theorem 11 / Theorem 1 (`theorem11_alice_space_lower_bound`,
  `theorem11_alice_space_lower_bound_littleO`, `theorem1_alice_space_lower_bound`),
- Non-vacuity witness (`exists_winning_aliceStrategy_linear_space`).
-/

public section

namespace Papers.lipics_itcs_2019_36

open Finset

/-! ### Basic Play Invariants -/

/-- Once Alice loses, subsequent rounds keep the status `.aliceLost`. -/
theorem playRounds_aliceLost_mono {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N)
    {r k : ℕ} (hrk : r ≤ k) (h : playRounds A B r = .aliceLost) :
    playRounds A B k = .aliceLost := by
  induction k with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; exact h
  | succ k ih =>
    rcases eq_or_lt_of_le hrk with rfl | hlt
    · exact h
    · rw [playRounds_succ A B k, ih (Nat.lt_succ_iff.mp hlt), playRound_aliceLost]

/-- Basic invariant of `playRounds`: if after `r` rounds (with `2 * r ≤ N`) the game is ongoing
with `(hist, said, st)`, then `said.card = 2 * r`, `hist.length = 2 * r`, and
`hist.toFinset = said`. -/
theorem playRounds_ongoing_inv {N m : ℕ} (A : AliceStrategy N m) (B : BobStrategy N) :
    ∀ {r : ℕ}, 2 * r ≤ N → ∀ {hist said st},
      playRounds A B r = .ongoing hist said st →
      said.card = 2 * r ∧ hist.length = 2 * r ∧ hist.toFinset = said
  | 0, _, hist, said, st, h => by
    simp only [playRounds_zero, GameStatus.ongoing.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp
  | r + 1, hr, hist, said, st, h => by
    rw [playRounds_succ] at h
    cases hprev : playRounds A B r with
    | aliceLost => rw [hprev, playRound_aliceLost] at h; cases h
    | bobLost => rw [hprev, playRound_bobLost] at h; cases h
    | ongoing h₀ s₀ st₀ =>
      obtain ⟨hs₀, hl₀, htf₀⟩ := playRounds_ongoing_inv A B (by omega) hprev
      rw [hprev, playRound_ongoing] at h
      have hne0 : s₀.card ≠ N := by omega
      simp only [hne0, ↓reduceIte] at h
      by_cases ha : A.move st₀ ∈ s₀
      · simp [ha] at h
      · simp only [ha, ↓reduceIte] at h
        have hcard1 : (insert (A.move st₀) s₀).card = 2 * r + 1 := by
          rw [card_insert_of_notMem ha, hs₀]
        have hne1 : (insert (A.move st₀) s₀).card ≠ N := by omega
        simp only [hne1, ↓reduceIte] at h
        set b := B (h₀ ++ [A.move st₀])
        by_cases hb : b ∈ insert (A.move st₀) s₀
        · simp [hb] at h
        · simp only [hb, ↓reduceIte, GameStatus.ongoing.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [card_insert_of_notMem hb, hcard1]; omega
          · simp [hl₀]; omega
          · ext x
            simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, mem_insert,
              ← htf₀]
            tauto

/-- If two strategies of Bob agree on all histories of length strictly less than `2 * r`, they
produce the exact same game status after `r` rounds (provided `2 * r ≤ N`). -/
theorem playRounds_congr_bob {N m : ℕ} (A : AliceStrategy N m) (B₁ B₂ : BobStrategy N) :
    ∀ {r : ℕ}, 2 * r ≤ N →
      (∀ h : List (Fin N), h.length < 2 * r → B₁ h = B₂ h) →
      playRounds A B₁ r = playRounds A B₂ r
  | 0, _, _ => rfl
  | r + 1, hr, hagree => by
    have hprev : playRounds A B₁ r = playRounds A B₂ r :=
      playRounds_congr_bob A B₁ B₂ (by omega) fun h hl => hagree h (by omega)
    rw [playRounds_succ, playRounds_succ, hprev]
    cases hst : playRounds A B₂ r with
    | aliceLost => rfl
    | bobLost => rfl
    | ongoing h₀ s₀ st₀ =>
      obtain ⟨_, hl₀, _⟩ := playRounds_ongoing_inv A B₂ (by omega) hst
      simp only [playRound_ongoing]
      have hlen : (h₀ ++ [A.move st₀]).length < 2 * (r + 1) := by
        simp [hl₀]; omega
      rw [hagree (h₀ ++ [A.move st₀]) hlen]

/-! ### Occurring Sets and Memory State Labels -/

/-- The collection `𝒮_r` of `r`-occurring subsets of `Fin N`: subsets that can appear as the
set of spoken elements immediately after `r` rounds (`2 * r` turns) against Alice's strategy `A`.
-/
noncomputable def occurringSets {N m : ℕ} (A : AliceStrategy N m) (r : ℕ) :
    Finset (Finset (Fin N)) := by
  classical
  exact univ.filter fun S => ∃ (B : BobStrategy N) (hist : List (Fin N)) (st : Fin (2 ^ m)),
    playRounds A B r = .ongoing hist S st

/-- The collection `𝒰_x` of `r`-occurring subsets labeling Alice's memory state `x` after `r`
rounds. -/
noncomputable def stateLabels {N m : ℕ} (A : AliceStrategy N m) (r : ℕ) (x : Fin (2 ^ m)) :
    Finset (Finset (Fin N)) := by
  classical
  exact univ.filter fun S => ∃ (B : BobStrategy N) (hist : List (Fin N)),
    playRounds A B r = .ongoing hist S x

theorem mem_occurringSets_iff {N m : ℕ} {A : AliceStrategy N m} {r : ℕ} {S : Finset (Fin N)} :
    S ∈ occurringSets A r ↔
      ∃ (B : BobStrategy N) (hist : List (Fin N)) (st : Fin (2 ^ m)),
        playRounds A B r = .ongoing hist S st := by
  classical
  simp [occurringSets]

theorem mem_stateLabels_iff {N m : ℕ} {A : AliceStrategy N m} {r : ℕ} {x : Fin (2 ^ m)}
    {S : Finset (Fin N)} :
    S ∈ stateLabels A r x ↔
      ∃ (B : BobStrategy N) (hist : List (Fin N)),
        playRounds A B r = .ongoing hist S x := by
  classical
  simp [stateLabels]

/-- Every `r`-occurring set belongs to `stateLabels A r x` for some memory state `x`. -/
theorem occurringSets_subset_biUnion_stateLabels {N m : ℕ} (A : AliceStrategy N m) (r : ℕ) :
    occurringSets A r ⊆ univ.biUnion (stateLabels A r) := by
  intro S hS
  rw [mem_occurringSets_iff] at hS
  rcases hS with ⟨B, hist, st, hplay⟩
  exact mem_biUnion.mpr ⟨st, mem_univ st, mem_stateLabels_iff.mpr ⟨B, hist, hplay⟩⟩

/-! ### Lemma 12: `𝒮_r` is `(2, r)`-Covering -/

/-- Bob's greedy targeting strategy for a subset `T`: say the smallest unsaid element of `T` if
one exists, otherwise the smallest unsaid element of `Fin N`. -/
private def greedyTargetBob {N : ℕ} (hN : 0 < N) (T : Finset (Fin N)) : BobStrategy N :=
  fun hist =>
    let S := hist.toFinset
    if hT : (T \ S).Nonempty then
      (T \ S).min' hT
    else if hU : (univ \ S).Nonempty then
      (univ \ S).min' hU
    else
      ⟨0, hN⟩

/-- Lemma 12: For `N > 0`, any winning strategy `A` of Alice, and any `r` with `2 * r ≤ N`,
the collection `𝒮_r` of `r`-occurring sets is `(2, r)`-covering. -/
theorem lemma12_occurring_isCovering {N m : ℕ} {A : AliceStrategy N m}
    (hN : 0 < N) (hwin : A.IsWinning) {r : ℕ} (hr : 2 * r ≤ N) :
    IsCovering 2 r (occurringSets A r) := by
  refine ⟨?_, ?_⟩
  · intro S hS
    rw [mem_occurringSets_iff] at hS
    rcases hS with ⟨B, hist, st, hplay⟩
    exact (playRounds_ongoing_inv A B hr hplay).1
  · intro T hT
    let B := greedyTargetBob hN T
    have hstep : ∀ j : ℕ, j ≤ r →
        ∃ (hist : List (Fin N)) (S : Finset (Fin N)) (st : Fin (2 ^ m)),
          playRounds A B j = .ongoing hist S st ∧ (T \ S).card ≤ r - j := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨[], ∅, A.init, rfl, ?_⟩
        simp [hT]
      | succ j ih =>
        intro hjr
        obtain ⟨h₀, s₀, st₀, hplay₀, hcard₀⟩ := ih (by omega)
        obtain ⟨hs₀, hl₀, htf₀⟩ := playRounds_ongoing_inv A B (by omega) hplay₀
        have hnotLost : playRounds A B (j + 1) ≠ .aliceLost := by
          intro hloss
          exact hwin B (playRounds_aliceLost_mono A B (by omega) hloss)
        have hne0 : s₀.card ≠ N := by omega
        have ha : A.move st₀ ∉ s₀ := by
          intro hamem
          apply hnotLost
          rw [playRounds_succ, hplay₀, playRound_ongoing]
          simp [hne0, hamem]
        set s₁ := insert (A.move st₀) s₀
        set h₁ := h₀ ++ [A.move st₀]
        have htf₁ : h₁.toFinset = s₁ := by
          ext x
          simp [h₁, s₁, htf₀, or_comm]
        have hs₁ : s₁.card = 2 * j + 1 := by
          rw [card_insert_of_notMem ha, hs₀]
        have hne1 : s₀.card + 1 ≠ N := by omega
        have hU : (univ \ s₁).Nonempty := by
          rw [← card_pos, card_sdiff_of_subset (subset_univ s₁), card_univ, Fintype.card_fin]
          omega
        have hb_notMem : B h₁ ∉ s₁ := by
          dsimp only [B, greedyTargetBob]
          rw [htf₁]
          split_ifs with hTne
          · exact (mem_sdiff.mp (min'_mem (T \ s₁) hTne)).2
          · exact (mem_sdiff.mp (min'_mem (univ \ s₁) hU)).2
        have hplay₁ : playRounds A B (j + 1) =
            .ongoing (h₁ ++ [B h₁]) (insert (B h₁) s₁) (A.transition (B h₁) st₀ (2 * j + 2)) := by
          rw [playRounds_succ, hplay₀, playRound_ongoing]
          simp [hne0, ha, hne1, hb_notMem, h₁, s₁]
        refine ⟨h₁ ++ [B h₁], insert (B h₁) s₁, A.transition (B h₁) st₀ (2 * j + 2), hplay₁, ?_⟩
        by_cases hTne : (T \ s₁).Nonempty
        · have hb_mem : B h₁ ∈ T \ s₁ := by
            dsimp only [B, greedyTargetBob]
            rw [htf₁, dite_eq_left hTne]
            exact min'_mem (T \ s₁) hTne
          have hsub : T \ insert (B h₁) s₁ = (T \ s₁).erase (B h₁) := by
            ext x
            simp only [mem_sdiff, mem_insert, mem_erase, not_or]
            tauto
          rw [hsub, card_erase_of_mem hb_mem]
          have hle1 : (T \ s₁).card ≤ (T \ s₀).card :=
            card_le_card (sdiff_subset_sdiff Subset.rfl (subset_insert _ _))
          have hpos : 0 < (T \ s₁).card := card_pos.mpr hTne
          omega
        · rw [not_nonempty_iff_eq_empty] at hTne
          have hempty : T \ insert (B h₁) s₁ = ∅ := by
            rw [← subset_empty, ← hTne]
            exact sdiff_subset_sdiff Subset.rfl (subset_insert _ _)
          rw [hempty, card_empty]
          exact Nat.zero_le _
    obtain ⟨hist, S, st, hplay, hdiff⟩ := hstep r le_rfl
    have hdiff0 : (T \ S).card = 0 := by omega
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hdiff0
    exact ⟨S, mem_occurringSets_iff.mpr ⟨B, hist, st, hplay⟩, hdiff0⟩

/-! ### Lemma 13 and Claim 14 -/

/-- Bob's avoidance strategy after round `r`: play the smallest element of `Fin N` that has not
yet been spoken and does not belong to `D`. -/
private def avoidDBob {N : ℕ} (hN : 0 < N) (D : Finset (Fin N)) : BobStrategy N :=
  fun hist =>
    let forbid := hist.toFinset ∪ D
    if hU : (univ \ forbid).Nonempty then
      (univ \ forbid).min' hU
    else
      ⟨0, hN⟩

/-- Lemma 13: When `N` is even and `A` is a winning strategy for Alice, any two distinct
`r`-occurring sets `S₁, S₂` labeling the same memory state `x` have odd `|S₁ \ S₂|`. -/
theorem lemma13_sdiff_odd {N m : ℕ} {A : AliceStrategy N m}
    (hEven : Even N) (hwin : A.IsWinning) {r : ℕ} (hr : 2 * r ≤ N) {x : Fin (2 ^ m)}
    {S₁ S₂ : Finset (Fin N)} (hS₁ : S₁ ∈ stateLabels A r x) (hS₂ : S₂ ∈ stateLabels A r x)
    (hne : S₁ ≠ S₂) :
    Odd (S₁ \ S₂).card := by
  by_contra hnotOdd
  have hEvenD₁ : Even (S₁ \ S₂).card := (Nat.not_odd_iff_even).mp hnotOdd
  rcases hEven with ⟨n, hn⟩
  have hN2n : N = 2 * n := by omega
  rcases mem_stateLabels_iff.mp hS₁ with ⟨B₁, hist₁, hplay₁⟩
  rcases mem_stateLabels_iff.mp hS₂ with ⟨B₂, hist₂, hplay₂⟩
  obtain ⟨hcard₁, hlen₁, htf₁⟩ := playRounds_ongoing_inv A B₁ hr hplay₁
  obtain ⟨hcard₂, hlen₂, htf₂⟩ := playRounds_ongoing_inv A B₂ hr hplay₂
  set D₁ := S₁ \ S₂
  set D₂ := S₂ \ S₁
  set D := D₁ ∪ D₂
  have hdisjD : Disjoint D₁ D₂ := disjoint_sdiff_sdiff
  have hD₁_eq_D₂ : D₁.card = D₂.card := by
    have h1 : (S₁ ∩ S₂).card + D₁.card = S₁.card := card_inter_add_card_sdiff S₁ S₂
    have h2 : (S₂ ∩ S₁).card + D₂.card = S₂.card := card_inter_add_card_sdiff S₂ S₁
    rw [inter_comm] at h2
    omega
  have hD₁_pos : 0 < D₁.card := by
    by_contra h0
    have hD₁e : D₁ = ∅ := card_eq_zero.mp (by omega)
    have hD₂e : D₂ = ∅ := card_eq_zero.mp (by omega)
    have h12 : S₁ ⊆ S₂ := sdiff_eq_empty_iff_subset.mp hD₁e
    have h21 : S₂ ⊆ S₁ := sdiff_eq_empty_iff_subset.mp hD₂e
    exact hne (Subset.antisymm h12 h21)
  rcases hEvenD₁ with ⟨k, hk⟩
  have hk_pos : 0 < k := by omega
  have hDcard : D.card = 4 * k := by
    rw [card_union_of_disjoint hdisjD]
    omega
  have hbound : 2 * r + 2 * k ≤ N := by
    have hdisj : Disjoint S₁ D₂ := disjoint_sdiff
    have hle : (S₁ ∪ D₂).card ≤ N := by
      simpa using card_le_univ (S₁ ∪ D₂)
    rw [card_union_of_disjoint hdisj, hcard₁, ← hD₁_eq_D₂] at hle
    omega
  have hNpos : 0 < N := by omega
  let B₁' : BobStrategy N := fun h => if h.length < 2 * r then B₁ h else avoidDBob hNpos D h
  let B₂' : BobStrategy N := fun h => if h.length < 2 * r then B₂ h else avoidDBob hNpos D h
  have hplay₁' : playRounds A B₁' r = .ongoing hist₁ S₁ x := by
    rw [playRounds_congr_bob A B₁' B₁ hr (fun h hl => by simp [B₁', hl])]
    exact hplay₁
  have hplay₂' : playRounds A B₂' r = .ongoing hist₂ S₂ x := by
    rw [playRounds_congr_bob A B₂' B₂ hr (fun h hl => by simp [B₂', hl])]
    exact hplay₂
  have hS₁_inter_D : S₁ ∩ D = D₁ := by
    ext z; simp only [mem_inter, D, mem_union, D₁, D₂, mem_sdiff]; tauto
  have hS₂_inter_D : S₂ ∩ D = D₂ := by
    ext z; simp only [mem_inter, D, mem_union, D₁, D₂, mem_sdiff]; tauto
  have hS₁_sdiff_D : S₁ \ D = S₂ \ D := by
    ext z; simp only [mem_sdiff, D, mem_union, D₁, D₂]; tauto
  have hlockstep : ∀ t : ℕ, t ≤ n - k - r →
      ∃ (h₁ h₂ : List (Fin N)) (U₁ U₂ : Finset (Fin N)) (y : Fin (2 ^ m)),
        playRounds A B₁' (r + t) = .ongoing h₁ U₁ y ∧
        playRounds A B₂' (r + t) = .ongoing h₂ U₂ y ∧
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
      have h2rt : 2 * (r + t) ≤ N := by omega
      obtain ⟨hc₁, hl₁, htf₁'⟩ := playRounds_ongoing_inv A B₁' h2rt hp₁
      obtain ⟨hc₂, hl₂, htf₂'⟩ := playRounds_ongoing_inv A B₂' h2rt hp₂
      have hne1 : U₁.card ≠ N := by omega
      have hne2 : U₂.card ≠ N := by omega
      have hnotLost1 : playRounds A B₁' (r + t + 1) ≠ .aliceLost := fun hl =>
        hwin B₁' (playRounds_aliceLost_mono A B₁' (by omega) hl)
      have hnotLost2 : playRounds A B₂' (r + t + 1) ≠ .aliceLost := fun hl =>
        hwin B₂' (playRounds_aliceLost_mono A B₂' (by omega) hl)
      set a := A.move y
      have ha₁ : a ∉ U₁ := by
        intro hamem
        apply hnotLost1
        rw [playRounds_succ, hp₁, playRound_ongoing]
        simp [hne1, a, hamem]
      have ha₂ : a ∉ U₂ := by
        intro hamem
        apply hnotLost2
        rw [playRounds_succ, hp₂, playRound_ongoing]
        simp [hne2, a, hamem]
      have haD : a ∉ D := by
        intro haD
        rcases mem_union.mp haD with h1 | h2
        · exact ha₁ (mem_inter.mp (hU₁D.symm ▸ h1)).1
        · exact ha₂ (mem_inter.mp (hU₂D.symm ▸ h2)).1
      set U₁' := insert a U₁
      set U₂' := insert a U₂
      set h₁' := h₁ ++ [a]
      set h₂' := h₂ ++ [a]
      have hc₁' : U₁'.card = 2 * (r + t) + 1 := by rw [card_insert_of_notMem ha₁, hc₁]
      have hc₂' : U₂'.card = 2 * (r + t) + 1 := by rw [card_insert_of_notMem ha₂, hc₂]
      have hne1' : U₁.card + 1 ≠ N := by omega
      have hne2' : U₂.card + 1 ≠ N := by omega
      have htf₁'' : h₁'.toFinset = U₁' := by
        ext z; simp [h₁', U₁', htf₁', or_comm]
      have htf₂'' : h₂'.toFinset = U₂' := by
        ext z; simp [h₂', U₂', htf₂', or_comm]
      have hforbid_eq : U₁' ∪ D = U₂' ∪ D := by
        ext z
        simp only [mem_union, U₁', U₂', mem_insert]
        by_cases hzD : z ∈ D
        · simp [hzD]
        · have hiff : z ∈ U₁ ↔ z ∈ U₂ := by
            have := Finset.ext_iff.mp hUeq z
            simpa [mem_sdiff, hzD] using this
          simp [hzD, hiff]
      have hforbid_card : (U₁' ∪ D).card < N := by
        have h1 : (U₁' ∪ D).card + (U₁' ∩ D).card = U₁'.card + D.card :=
          card_union_add_card_inter U₁' D
        have hinter : U₁' ∩ D = D₁ := by
          ext z
          simp only [mem_inter, U₁', mem_insert]
          constructor
          · rintro ⟨rfl | hz, hzD⟩
            · exact absurd hzD haD
            · exact hU₁D ▸ mem_inter.mpr ⟨hz, hzD⟩
          · intro hz
            have h := mem_inter.mp (hU₁D.symm ▸ hz)
            exact ⟨Or.inr h.1, h.2⟩
        rw [hinter] at h1
        omega
      have hU_nonempty : (univ \ (U₁' ∪ D)).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        omega
      have hl₁' : ¬ h₁'.length < 2 * r := by simp [h₁', hl₁]; omega
      have hl₂' : ¬ h₂'.length < 2 * r := by simp [h₂', hl₂]; omega
      have hb_eq : B₁' h₁' = B₂' h₂' := by
        dsimp only [B₁', B₂', avoidDBob]
        rw [ite_eq_right (fun h => absurd h hl₁'), ite_eq_right (fun h => absurd h hl₂'),
          htf₁'', htf₂'', hforbid_eq]
      set b := B₁' h₁'
      have hb_mem : b ∈ univ \ (U₁' ∪ D) := by
        dsimp only [b, B₁', avoidDBob]
        rw [ite_eq_right (fun h => absurd h hl₁'), htf₁'', dite_eq_left hU_nonempty]
        exact min'_mem _ hU_nonempty
      have hb_not_U₁' : b ∉ U₁' := fun h =>
        (mem_sdiff.mp hb_mem).2 (mem_union_left D h)
      have hb_not_U₂' : b ∉ U₂' := fun h =>
        (mem_sdiff.mp hb_mem).2 (hforbid_eq ▸ mem_union_left D h)
      have hb_not_D : b ∉ D := fun h =>
        (mem_sdiff.mp hb_mem).2 (mem_union_right U₁' h)
      refine ⟨h₁' ++ [b], h₂' ++ [b], insert b U₁', insert b U₂',
        A.transition b y (2 * (r + t) + 2), ?_, ?_, ?_, ?_, ?_⟩
      · rw [show r + (t + 1) = r + t + 1 by omega, playRounds_succ, hp₁, playRound_ongoing]
        simp [hne1, a, ha₁, hne1', b, hb_not_U₁', U₁', h₁']
      · rw [show r + (t + 1) = r + t + 1 by omega, playRounds_succ, hp₂, playRound_ongoing]
        simp [hne2, a, ha₂, hne2', ← hb_eq, b, hb_not_U₂', U₂', h₂']
      · ext z
        simp only [mem_inter, mem_insert, U₁']
        constructor
        · rintro ⟨rfl | rfl | hz, hzD⟩
          · exact absurd hzD hb_not_D
          · exact absurd hzD haD
          · exact hU₁D ▸ mem_inter.mpr ⟨hz, hzD⟩
        · intro hz
          have h := mem_inter.mp (hU₁D.symm ▸ hz)
          exact ⟨Or.inr (Or.inr h.1), h.2⟩
      · ext z
        simp only [mem_inter, mem_insert, U₂']
        constructor
        · rintro ⟨rfl | rfl | hz, hzD⟩
          · exact absurd hzD hb_not_D
          · exact absurd hzD haD
          · exact hU₂D ▸ mem_inter.mpr ⟨hz, hzD⟩
        · intro hz
          have h := mem_inter.mp (hU₂D.symm ▸ hz)
          exact ⟨Or.inr (Or.inr h.1), h.2⟩
      · ext z
        simp only [mem_sdiff, mem_insert, U₁', U₂']
        by_cases hzD : z ∈ D
        · simp [hzD]
        · have hiff : z ∈ U₁ ↔ z ∈ U₂ := by
            have := Finset.ext_iff.mp hUeq z
            simpa [mem_sdiff, hzD] using this
          simp [hzD, hiff]
  obtain ⟨h₁, h₂, U₁, U₂, y, hp₁, hp₂, hU₁D, hU₂D, hUeq⟩ := hlockstep (n - k - r) le_rfl
  have hrnk : r + (n - k - r) = n - k := by omega
  rw [hrnk] at hp₁ hp₂
  obtain ⟨hc₁, _, _⟩ := playRounds_ongoing_inv A B₁' (by omega) hp₁
  obtain ⟨hc₂, _, _⟩ := playRounds_ongoing_inv A B₂' (by omega) hp₂
  have hne1 : U₁.card ≠ N := by omega
  have hne2 : U₂.card ≠ N := by omega
  have hnotLost1 : playRounds A B₁' (n - k + 1) ≠ .aliceLost := fun hl =>
    hwin B₁' (playRounds_aliceLost_mono A B₁' (by omega) hl)
  have hnotLost2 : playRounds A B₂' (n - k + 1) ≠ .aliceLost := fun hl =>
    hwin B₂' (playRounds_aliceLost_mono A B₂' (by omega) hl)
  set a := A.move y
  have ha₁ : a ∉ U₁ := by
    intro hamem
    apply hnotLost1
    rw [playRounds_succ, hp₁, playRound_ongoing]
    simp [hne1, a, hamem]
  have ha₂ : a ∉ U₂ := by
    intro hamem
    apply hnotLost2
    rw [playRounds_succ, hp₂, playRound_ongoing]
    simp [hne2, a, hamem]
  have haD : a ∉ D := by
    intro haD
    rcases mem_union.mp haD with h1 | h2
    · exact ha₁ (mem_inter.mp (hU₁D.symm ▸ h1)).1
    · exact ha₂ (mem_inter.mp (hU₂D.symm ▸ h2)).1
  have hsub_compl : U₁ \ D = univ \ D := by
    apply eq_of_subset_of_card_le (sdiff_subset_sdiff (subset_univ U₁) Subset.rfl)
    have h1 : (U₁ ∩ D).card + (U₁ \ D).card = U₁.card := card_inter_add_card_sdiff U₁ D
    have h2 : (univ \ D).card = N - D.card := by
      rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin]
    rw [hU₁D] at h1
    omega
  have ha_mem : a ∈ U₁ \ D := by
    rw [hsub_compl]
    exact mem_sdiff.mpr ⟨mem_univ a, haD⟩
  exact ha₁ (mem_sdiff.mp ha_mem).1

/-- Claim 14: For even `N > 0`, a winning strategy `A` for Alice, `2 * r ≤ N`, and any memory
state `x`, the set `𝒰_x` of `r`-occurring labels for `x` has cardinality at most `N`. -/
theorem claim14_stateLabels_card_le {N m : ℕ} {A : AliceStrategy N m}
    (hEven : Even N) (hN : 0 < N) (hwin : A.IsWinning) {r : ℕ} (hr : 2 * r ≤ N)
    (x : Fin (2 ^ m)) :
    (stateLabels A r x).card ≤ N := by
  apply corollary4_evenOddTown_card_le hN
  refine ⟨?_, ?_⟩
  · intro S hS
    rcases mem_stateLabels_iff.mp hS with ⟨B, hist, hplay⟩
    have hc := (playRounds_ongoing_inv A B hr hplay).1
    exact ⟨r, by omega⟩
  · intro S₁ h₁ S₂ h₂ hne
    have hodd_sdiff := lemma13_sdiff_odd hEven hwin hr h₁ h₂ hne
    rcases mem_stateLabels_iff.mp h₁ with ⟨B₁, hist₁, hplay₁⟩
    have hc₁ := (playRounds_ongoing_inv A B₁ hr hplay₁).1
    have hadd : (S₁ ∩ S₂).card + (S₁ \ S₂).card = 2 * r := by
      rw [card_inter_add_card_sdiff, hc₁]
    rcases hodd_sdiff with ⟨j, hj⟩
    refine ⟨r - j - 1, ?_⟩
    omega

/-! ### Theorem 11 and Theorem 1: Linear Space Lower Bound for Alice -/

/-- Theorem 11 (explicit non-asymptotic form): For every even `N > 0` and every winning strategy
`A` for Alice weakly computable in `m` bits of memory,
`(log₂ 5 - 2) * N - log₂(N * (N + 1)) ≤ m`. -/
theorem theorem11_alice_space_lower_bound {N m : ℕ} {A : AliceStrategy N m}
    (hEven : Even N) (hN : 0 < N) (hwin : A.IsWinning) :
    (Real.logb 2 5 - 2) * (N : ℝ) - Real.logb 2 ((N : ℝ) * ((N : ℝ) + 1)) ≤ (m : ℝ) := by
  set r := N / 5
  have hr : 2 * r ≤ N := by omega
  have hcov : IsCovering 2 r (occurringSets A r) := lemma12_occurring_isCovering hN hwin hr
  have hlower : (2 : ℝ) ^ ((Real.logb 2 5 - 2) * (N : ℝ)) / ((N : ℝ) + 1) ≤
      ((occurringSets A r).card : ℝ) :=
    corollary10_covering_two_card_ge hcov
  have hupper_nat : (occurringSets A r).card ≤ 2 ^ m * N := by
    calc (occurringSets A r).card
        ≤ (univ.biUnion (stateLabels A r)).card :=
          card_le_card (occurringSets_subset_biUnion_stateLabels A r)
      _ ≤ ∑ x : Fin (2 ^ m), (stateLabels A r x).card := card_biUnion_le
      _ ≤ ∑ _x : Fin (2 ^ m), N :=
          sum_le_sum fun x _ => claim14_stateLabels_card_le hEven hN hwin hr x
      _ = 2 ^ m * N := by simp
  have hupper : ((occurringSets A r).card : ℝ) ≤ (2 : ℝ) ^ m * (N : ℝ) := by
    exact_mod_cast hupper_nat
  have hcomb : (2 : ℝ) ^ ((Real.logb 2 5 - 2) * (N : ℝ)) / ((N : ℝ) * ((N : ℝ) + 1)) ≤
      (2 : ℝ) ^ m := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [div_le_iff₀ (mul_pos hNpos hN1pos)]
    have h1 := (div_le_iff₀ hN1pos).mp (hlower.trans hupper)
    linarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcomb
  rw [Real.logb_div (by positivity) (by positivity),
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  exact hlog

/-- Theorem 11 (asymptotic `- o(N)` form): If `N` is even (`N > 0`), any deterministic winning
strategy for Alice in the mirror game requires at least `(log₂ 5 - 2) * N - o(N)` bits of space. -/
theorem theorem11_alice_space_lower_bound_littleO :
    ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun N : ℕ => (N : ℝ)) ∧
      ∀ (N m : ℕ) (A : AliceStrategy N m), Even N → 0 < N → A.IsWinning →
        (Real.logb 2 5 - 2) * (N : ℝ) - f N ≤ (m : ℝ) := by
  let f : ℕ → ℝ := fun N => Real.logb 2 ((N : ℝ) * ((N : ℝ) + 1))
  have hf : f =o[Filter.atTop] (fun N : ℕ => (N : ℝ)) := by
    have h2 : (fun N : ℕ => 2 * Real.logb 2 ((N : ℝ) + 1)) =o[Filter.atTop]
        (fun N : ℕ => (N : ℝ)) :=
      logb_add_one_isLittleO.const_mul_left 2
    refine Asymptotics.IsBigO.trans_isLittleO ?_ h2
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : 0 ≤ Real.logb 2 ((N : ℝ) * ((N : ℝ) + 1)) :=
      Real.logb_nonneg (by norm_num) (by nlinarith)
    have h2' : 0 ≤ 2 * Real.logb 2 ((N : ℝ) + 1) :=
      mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by linarith))
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2', one_mul]
    have hle : (N : ℝ) * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
    calc Real.logb 2 ((N : ℝ) * ((N : ℝ) + 1))
        ≤ Real.logb 2 (((N : ℝ) + 1) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
      _ = 2 * Real.logb 2 ((N : ℝ) + 1) := by
          rw [Real.logb_pow]; norm_num
  exact ⟨f, hf, fun _ _ _ hEven hN hwin => theorem11_alice_space_lower_bound hEven hN hwin⟩

/-- Theorem 1 (restatement of Theorem 11): If `N` is even (`N > 0`), any winning strategy for
Alice in the mirror game requires at least `(log₂ 5 - 2) * N - o(N)` bits of space. -/
theorem theorem1_alice_space_lower_bound :
    ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun N : ℕ => (N : ℝ)) ∧
      ∀ (N m : ℕ) (A : AliceStrategy N m), Even N → 0 < N → A.IsWinning →
        (Real.logb 2 5 - 2) * (N : ℝ) - f N ≤ (m : ℝ) := by
  obtain ⟨f, hf, hbound⟩ := theorem11_alice_space_lower_bound_littleO
  exact ⟨f, hf, fun N m A hEven hN hwin => hbound N m A hEven hN hwin⟩

/-! ### Non-Vacuity Witness: Alice Has an `N`-Bit Winning Strategy -/

/-- Non-vacuity witness: for every `N > 0`, Alice has a deterministic winning strategy using `N`
bits of memory (storing the entire set of spoken elements and always playing the smallest unsaid
element). -/
theorem exists_winning_aliceStrategy_linear_space (N : ℕ) (hN : 0 < N) :
    ∃ A : AliceStrategy N N, A.IsWinning := by
  let enc : Finset (Fin N) ≃ Fin (2 ^ N) :=
    (Fintype.equivFin (Finset (Fin N))).trans
      (finCongr (by rw [Fintype.card_finset, Fintype.card_fin]))
  let pickNext : Finset (Fin N) → Fin N := fun S =>
    if h : (univ \ S).Nonempty then (univ \ S).min' h else ⟨0, hN⟩
  let A : AliceStrategy N N :=
    { init := enc ∅
      transition := fun b st _ =>
        let S := enc.symm st
        enc (insert b (insert (pickNext S) S))
      move := fun st => pickNext (enc.symm st) }
  refine ⟨A, fun B => ?_⟩
  have hinv : ∀ r : ℕ, match playRounds A B r with
      | .aliceLost => False
      | .bobLost => True
      | .ongoing _ said st => st = enc said ∨ said.card = N := by
    intro r
    induction r with
    | zero => exact Or.inl rfl
    | succ r ih =>
      rw [playRounds_succ]
      cases h : playRounds A B r with
      | aliceLost => rw [h] at ih; exact ih
      | bobLost => simp [playRound_bobLost]
      | ongoing hist said st =>
        rw [h] at ih
        simp only [playRound_ongoing]
        split_ifs with hfull ha hfull1 hb
        · exact Or.inr hfull
        · exfalso
          rcases ih with rfl | hN'
          · have hU : (univ \ said).Nonempty := by
              rw [← card_pos, card_sdiff_of_subset (subset_univ said), card_univ, Fintype.card_fin]
              have hle : said.card ≤ N := by simpa using card_le_univ said
              omega
            have hmem : A.move (enc said) ∈ univ \ said := by
              simp only [A, Equiv.symm_apply_apply, pickNext, dite_eq_left hU]
              exact min'_mem _ hU
            exact (mem_sdiff.mp hmem).2 ha
          · exact hfull hN'
        · exact Or.inr hfull1
        · trivial
        · rcases ih with rfl | hN'
          · exact Or.inl (by simp [A, Equiv.symm_apply_apply])
          · exact absurd hN' hfull
  have hfin := hinv ((N + 1) / 2)
  cases h : playRounds A B ((N + 1) / 2) with
  | aliceLost => rw [h] at hfin; exact False.elim hfin
  | bobLost => simp
  | ongoing _ _ _ => simp

end Papers.lipics_itcs_2019_36

end
