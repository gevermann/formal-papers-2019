module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Garlík, "Resolution Lower Bounds for
   Refutation Statements", lipics-mfcs-2019-37, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2019.37. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2019_37.AdversaryBase
import Mathlib.Tactic.Linarith

/-!
# Adversary trimming and atomic block extensions (`V`, `I`, `D`)

Defines `AdversaryInvariant` (Lemma 19 (i)–(ii)) and `usedAtLevel`, proves the trimming lemma
reducing any admissible assignment to `< t / 4` used indices per level using Lemma 11 and Lemma 15,
and provides the atomic `V`, `I`, and `D` block-extension lemmas preserving admissibility,
`AdversaryInvariant`, and unused indices on all other levels.
-/

public section

namespace Papers.lipics_mfcs_2019_37

open Cslib.Logic.PL

/-! ### Adversary invariant (Lemma 19 (i)–(ii)) and level-usage accounting -/

/-- The invariant maintained by the adversary in Lemma 19:
(i) every literal of `E` whose variable is in `dom(σ)` is falsified by `σ`,
(ii) every `Z`-block whose home pair is `Z`-important in `E` is completely set in `σ`. -/
@[expose] def AdversaryInvariant {n r s t : ℕ} (E : Clause (RefVar n r s t))
    (σ : RefPartialAssign n r s t) : Prop :=
  (∀ l ∈ E, σ l.1 ≠ some l.2) ∧
  (∀ (i : Fin s) (j : Fin t), isDMentioned E i j → isSetD σ i j) ∧
  (∀ j : Fin t, isIImportant E j → isSetI σ j) ∧
  (∀ (i : Fin (s - 1)) (j : Fin t), isVImportant E i j → isSetV σ i j) ∧
  (∀ (i : Fin (s - 1)) (j : Fin t), isLImportant E i j → isSetL σ i j) ∧
  (∀ (i : Fin (s - 1)) (j : Fin t), isRImportant E i j → isSetR σ i j)

/-- A pair `(i, j)` is *used* by partial assignment `σ` if any block with home pair `(i, j)` is
set in `σ` or some `L`/`R` block on level `i + 1` points to `(i, j)`. -/
@[expose] def isUsedAt {n r s t : ℕ} (σ : RefPartialAssign n r s t) (i : Fin s) (j : Fin t) :
    Prop :=
  isSetD σ i j ∨
  (i.val = 0 ∧ isSetI σ j) ∨
  (∃ i' : Fin (s - 1), i = finLevelSucc i' ∧ (isSetV σ i' j ∨ isSetL σ i' j ∨ isSetR σ i' j)) ∨
  (∃ (i' : Fin (s - 1)) (jp : Fin t), i = finLevelPred i' ∧
    (isSetLTo σ i' jp j ∨ isSetRTo σ i' jp j))

/-- The finite set of indices `j : Fin t` used at level `i` by `σ`. -/
@[expose] noncomputable def usedAtLevel {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin s) : Finset (Fin t) := by
  classical
  exact Finset.univ.filter fun j => isUsedAt σ i j

/-- Membership characterization for `usedAtLevel`. -/
@[simp] theorem mem_usedAtLevel_iff {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin s) (j : Fin t) : j ∈ usedAtLevel σ i ↔ isUsedAt σ i j := by
  classical
  simp [usedAtLevel]

/-! ### Trimming an admissible assignment to `< t / 4` used indices per level -/

private def trimKeepL {n r s t : ℕ} (ρ : RefPartialAssign n r s t)
    (E : Clause (RefVar n r s t)) (i : Fin (s - 1)) (j : Fin t) : Prop :=
  isSetL ρ i j ∨ isLImportant E i j

private def trimKeepR {n r s t : ℕ} (ρ : RefPartialAssign n r s t)
    (E : Clause (RefVar n r s t)) (i : Fin (s - 1)) (j : Fin t) : Prop :=
  isSetR ρ i j ∨ isRImportant E i j

private def trimKeepD {n r s t : ℕ} (ρ σ : RefPartialAssign n r s t)
    (E : Clause (RefVar n r s t)) (i : Fin s) (j : Fin t) : Prop :=
  isSetD ρ i j ∨
  isDMentioned E i j ∨
  (∃ i' : Fin (s - 1), i = finLevelSucc i' ∧ (trimKeepL ρ E i' j ∨ trimKeepR ρ E i' j)) ∨
  (∃ (i' : Fin (s - 1)) (jp : Fin t), i = finLevelPred i' ∧
    ((trimKeepL ρ E i' jp ∧ isSetLTo σ i' jp j) ∨
     (trimKeepR ρ E i' jp ∧ isSetRTo σ i' jp j)))

private def trimKeepV {n r s t : ℕ} (ρ σ : RefPartialAssign n r s t)
    (E : Clause (RefVar n r s t)) (i : Fin (s - 1)) (j : Fin t) : Prop :=
  isSetV ρ i j ∨ isVImportant E i j ∨ trimKeepD ρ σ E (finLevelSucc i) j

private def trimKeepI {n r s t : ℕ} (hs : 1 ≤ s) (ρ σ : RefPartialAssign n r s t)
    (E : Clause (RefVar n r s t)) (j : Fin t) : Prop :=
  isSetI ρ j ∨ isIImportant E j ∨ trimKeepD ρ σ E ⟨0, hs⟩ j

private noncomputable def trimAssign {n r s t : ℕ} (hs : 1 ≤ s)
    (ρ σ : RefPartialAssign n r s t) (E : Clause (RefVar n r s t)) : RefPartialAssign n r s t := by
  classical
  exact fun v =>
    match v with
    | RefVar.D i j k b => if trimKeepD ρ σ E i j then σ (RefVar.D i j k b) else none
    | RefVar.V i j k => if trimKeepV ρ σ E i j then σ (RefVar.V i j k) else none
    | RefVar.I j m => if trimKeepI hs ρ σ E j then σ (RefVar.I j m) else none
    | RefVar.L i j j' => if trimKeepL ρ E i j then σ (RefVar.L i j j') else none
    | RefVar.R i j j' => if trimKeepR ρ E i j then σ (RefVar.R i j j') else none

private theorem trimAssign_eq_some_imp {n r s t : ℕ} {hs : 1 ≤ s}
    {ρ σ : RefPartialAssign n r s t} {E : Clause (RefVar n r s t)} {v : RefVar n r s t} {b : Bool}
    (h : trimAssign hs ρ σ E v = some b) : σ v = some b := by
  cases v <;> simp only [trimAssign] at h <;> split_ifs at h <;> exact h

/-- Trimming lemma (Step 1 of Lemma 19): given an admissible `σ` satisfying `AdversaryInvariant E σ`
for a clause `E` satisfying `GoodClauseLemma15 w E` under a sample `ω` satisfying `GoodLemma11 M`,
there exists an admissible `σ'` satisfying `AdversaryInvariant E σ'` with `< t / 4` used indices on
every level. -/
theorem exists_trimmed_admissible {n r s t : ℕ} {p w : ℝ}
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (F : Fin r → Clause (Fin n)) (M : ℕ) (hM : 2 * M ≤ t)
    (hM_le : (M : ℝ) ≤ 2 * p * (t : ℝ))
    (h18 : 10 * p * (t : ℝ) + 4 * w < (t : ℝ) / 4)
    (ω : RestrictionSample n r s t) (h11 : ω.GoodLemma11 M)
    (E : Clause (RefVar n r s t)) (hGE : RestrictionSample.GoodClauseLemma15 w E)
    (σ : RefPartialAssign n r s t)
    (hadm : IsAdmissible F (by omega) (by omega) (ω.toPartialAssign (by omega) M hM) σ)
    (hinv : AdversaryInvariant E σ) :
    ∃ σ' : RefPartialAssign n r s t,
      IsAdmissible F (by omega) (by omega) (ω.toPartialAssign (by omega) M hM) σ' ∧
      AdversaryInvariant E σ' ∧
      ∀ i : Fin s, ((usedAtLevel σ' i).card : ℝ) < (t : ℝ) / 4 := by
  classical
  let ρ := ω.toPartialAssign (by omega) M hM
  let σ' := trimAssign (by omega) ρ σ E
  refine ⟨σ', ?_⟩
  obtain ⟨hext, hC1D, hC1V, hC1I, hC1L, hC1R, hC2L, hC2R, hC3V, hC3I,
    hC4a, hC4b, hC5, hC6, hC7L, hC7R, hC8L, hC8R, hC9⟩ := hadm
  obtain ⟨hinv1, hinvD, hinvI, hinvV, hinvL, hinvR⟩ := hinv
  have hkeepL_set : ∀ i j, trimKeepL ρ E i j → isSetL σ i j := by
    intro i j h
    rcases h with ⟨j', hj'⟩ | himp
    · exact ⟨j', isSetLTo_of_extends hext hj'⟩
    · exact hinvL i j himp
  have hkeepR_set : ∀ i j, trimKeepR ρ E i j → isSetR σ i j := by
    intro i j h
    rcases h with ⟨j', hj'⟩ | himp
    · exact ⟨j', isSetRTo_of_extends hext hj'⟩
    · exact hinvR i j himp
  have hkeepD_set : ∀ i j, trimKeepD ρ σ E i j → isSetD σ i j := by
    intro i j h
    rcases h with ⟨C, hC⟩ | hm | ⟨i', rfl, hL | hR⟩ | ⟨i', jp, rfl, ⟨_, hL⟩ | ⟨_, hR⟩⟩
    · exact ⟨C, isSetDTo_of_extends hext hC⟩
    · exact hinvD i j hm
    · obtain ⟨j', hj'⟩ := hkeepL_set i' j hL; exact (hC2L i' j j' hj').1
    · obtain ⟨j', hj'⟩ := hkeepR_set i' j hR; exact (hC2R i' j j' hj').1
    · exact (hC2L i' jp j hL).2
    · exact (hC2R i' jp j hR).2
  have hkeepV_set : ∀ i j, trimKeepV ρ σ E i j → isSetV σ i j := by
    intro i j h
    rcases h with ⟨k, hk⟩ | himp | hD
    · exact ⟨k, isSetVTo_of_extends hext hk⟩
    · exact hinvV i j himp
    · exact hC3V i j (hkeepD_set _ _ hD)
  have hkeepI_set : ∀ j, trimKeepI (by omega) ρ σ E j → isSetI σ j := by
    intro j h
    rcases h with ⟨m, hm⟩ | himp | hD
    · exact ⟨m, isSetITo_of_extends hext hm⟩
    · exact hinvI j himp
    · exact hC3I j (hkeepD_set _ _ hD)
  have hD_imp : ∀ i j C, isSetDTo σ' i j C → trimKeepD ρ σ E i j ∧ isSetDTo σ i j C := by
    intro i j C hC
    by_cases hk : trimKeepD ρ σ E i j
    · refine ⟨hk, fun k b => ?_⟩
      have h := hC k b; simp only [σ', trimAssign, hk, ↓reduceIte] at h; exact h
    · exfalso; have h := hC ⟨0, by omega⟩ false
      simp only [σ', trimAssign, hk, ↓reduceIte] at h; exact nomatch h
  have hV_imp : ∀ i j k, isSetVTo σ' i j k → trimKeepV ρ σ E i j ∧ isSetVTo σ i j k := by
    intro i j k hk'
    by_cases hk : trimKeepV ρ σ E i j
    · refine ⟨hk, fun k' => ?_⟩
      have h := hk' k'; simp only [σ', trimAssign, hk, ↓reduceIte] at h; exact h
    · exfalso; have h := hk' ⟨0, by omega⟩
      simp only [σ', trimAssign, hk, ↓reduceIte] at h; exact nomatch h
  have hI_imp : ∀ j m, isSetITo σ' j m → trimKeepI (by omega) ρ σ E j ∧ isSetITo σ j m := by
    intro j m hm
    by_cases hk : trimKeepI (by omega) ρ σ E j
    · refine ⟨hk, fun m' => ?_⟩
      have h := hm m'; simp only [σ', trimAssign, hk, ↓reduceIte] at h; exact h
    · exfalso; have h := hm ⟨0, by omega⟩
      simp only [σ', trimAssign, hk, ↓reduceIte] at h; exact nomatch h
  have hL_imp : ∀ i j j', isSetLTo σ' i j j' → trimKeepL ρ E i j ∧ isSetLTo σ i j j' := by
    intro i j j' hL
    by_cases hk : trimKeepL ρ E i j
    · refine ⟨hk, fun j'' => ?_⟩
      have h := hL j''; simp only [σ', trimAssign, hk, ↓reduceIte] at h; exact h
    · exfalso; have h := hL ⟨0, by omega⟩
      simp only [σ', trimAssign, hk, ↓reduceIte] at h; exact nomatch h
  have hR_imp : ∀ i j j', isSetRTo σ' i j j' → trimKeepR ρ E i j ∧ isSetRTo σ i j j' := by
    intro i j j' hR
    by_cases hk : trimKeepR ρ E i j
    · refine ⟨hk, fun j'' => ?_⟩
      have h := hR j''; simp only [σ', trimAssign, hk, ↓reduceIte] at h; exact h
    · exfalso; have h := hR ⟨0, by omega⟩
      simp only [σ', trimAssign, hk, ↓reduceIte] at h; exact nomatch h
  have hD_of : ∀ i j, trimKeepD ρ σ E i j → isSetD σ' i j := by
    intro i j hk
    obtain ⟨C, hC⟩ := hkeepD_set i j hk
    exact ⟨C, fun k b => by simp only [σ', trimAssign, hk, ↓reduceIte]; exact hC k b⟩
  have hV_of : ∀ i j, trimKeepV ρ σ E i j → isSetV σ' i j := by
    intro i j hk
    obtain ⟨k, hk'⟩ := hkeepV_set i j hk
    exact ⟨k, fun k' => by simp only [σ', trimAssign, hk, ↓reduceIte]; exact hk' k'⟩
  have hI_of : ∀ j, trimKeepI (by omega) ρ σ E j → isSetI σ' j := by
    intro j hk
    obtain ⟨m, hm⟩ := hkeepI_set j hk
    exact ⟨m, fun m' => by simp only [σ', trimAssign, hk, ↓reduceIte]; exact hm m'⟩
  have hL_of : ∀ i j, trimKeepL ρ E i j → isSetL σ' i j := by
    intro i j hk
    obtain ⟨j', hj'⟩ := hkeepL_set i j hk
    exact ⟨j', fun j'' => by simp only [σ', trimAssign, hk, ↓reduceIte]; exact hj' j''⟩
  have hR_of : ∀ i j, trimKeepR ρ E i j → isSetR σ' i j := by
    intro i j hk
    obtain ⟨j', hj'⟩ := hkeepR_set i j hk
    exact ⟨j', fun j'' => by simp only [σ', trimAssign, hk, ↓reduceIte]; exact hj' j''⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Admissibility of `σ'`
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v b hv
      cases v with
      | D i j k b' =>
        have hset : isSetD ρ i j := by
          cases haD : ω.aD i j
          · rw [ω.toPartialAssign_D_unset (hs := by omega) (M := M) (hM := hM) haD k b'] at hv
            exact nomatch hv
          · exact ⟨_, ω.toPartialAssign_D_set (hs := by omega) (M := M) (hM := hM) haD⟩
        have hk : trimKeepD ρ σ E i j := Or.inl hset
        simp only [σ', trimAssign, hk, ↓reduceIte]
        exact hext _ _ hv
      | V i j k =>
        have hset : isSetV ρ i j := by
          cases haV : ω.aV i j
          · rw [ω.toPartialAssign_V_unset (hs := by omega) (M := M) (hM := hM) haV k] at hv
            exact nomatch hv
          · exact ⟨_, ω.toPartialAssign_V_set (hs := by omega) (M := M) (hM := hM) haV⟩
        have hk : trimKeepV ρ σ E i j := Or.inl hset
        simp only [σ', trimAssign, hk, ↓reduceIte]
        exact hext _ _ hv
      | I j m =>
        have hset : isSetI ρ j := by
          by_cases hI : ω.aI j = true ∧ ω.aD ⟨0, by omega⟩ j = false
          · exact ⟨_, ω.toPartialAssign_I_set (hs := by omega) (M := M) (hM := hM) hI.1 hI.2⟩
          · have hun : ω.aI j = false ∨ ω.aD ⟨0, by omega⟩ j = true := by
              cases h1 : ω.aI j
              · exact Or.inl rfl
              · cases h2 : ω.aD ⟨0, by omega⟩ j
                · exact absurd ⟨h1, h2⟩ hI
                · exact Or.inr rfl
            rw [ω.toPartialAssign_I_unset (hs := by omega) (M := M) (hM := hM) hun m] at hv
            exact nomatch hv
        have hk : trimKeepI (by omega) ρ σ E j := Or.inl hset
        simp only [σ', trimAssign, hk, ↓reduceIte]
        exact hext _ _ hv
      | L i j j' =>
        have hset : isSetL ρ i j := by
          cases hL : ω.leftChild M hM i j
          · rw [ω.toPartialAssign_L_unset (hs := by omega) (M := M) (hM := hM) hL j'] at hv
            exact nomatch hv
          · exact ⟨_, ω.toPartialAssign_L_set (hs := by omega) (M := M) (hM := hM) hL⟩
        have hk : trimKeepL ρ E i j := Or.inl hset
        simp only [σ', trimAssign, hk, ↓reduceIte]
        exact hext _ _ hv
      | R i j j' =>
        have hset : isSetR ρ i j := by
          cases hR : ω.rightChild M hM i j
          · rw [ω.toPartialAssign_R_unset (hs := by omega) (M := M) (hM := hM) hR j'] at hv
            exact nomatch hv
          · exact ⟨_, ω.toPartialAssign_R_set (hs := by omega) (M := M) (hM := hM) hR⟩
        have hk : trimKeepR ρ E i j := Or.inl hset
        simp only [σ', trimAssign, hk, ↓reduceIte]
        exact hext _ _ hv
    · intro i j; by_cases hk : trimKeepD ρ σ E i j
      · exact Or.inl (hD_of i j hk)
      · exact Or.inr fun k b => by simp only [σ', trimAssign, hk, ↓reduceIte]
    · intro i j; by_cases hk : trimKeepV ρ σ E i j
      · exact Or.inl (hV_of i j hk)
      · exact Or.inr fun k => by simp only [σ', trimAssign, hk, ↓reduceIte]
    · intro j; by_cases hk : trimKeepI (by omega) ρ σ E j
      · exact Or.inl (hI_of j hk)
      · exact Or.inr fun m => by simp only [σ', trimAssign, hk, ↓reduceIte]
    · intro i j; by_cases hk : trimKeepL ρ E i j
      · exact Or.inl (hL_of i j hk)
      · exact Or.inr fun j' => by simp only [σ', trimAssign, hk, ↓reduceIte]
    · intro i j; by_cases hk : trimKeepR ρ E i j
      · exact Or.inl (hR_of i j hk)
      · exact Or.inr fun j' => by simp only [σ', trimAssign, hk, ↓reduceIte]
    · intro i j j' hL
      obtain ⟨hkL, hLσ⟩ := hL_imp i j j' hL
      exact ⟨hD_of _ _ (Or.inr (Or.inr (Or.inl ⟨i, rfl, Or.inl hkL⟩))),
        hD_of _ _ (Or.inr (Or.inr (Or.inr ⟨i, j, rfl, Or.inl ⟨hkL, hLσ⟩⟩)))⟩
    · intro i j j' hR
      obtain ⟨hkR, hRσ⟩ := hR_imp i j j' hR
      exact ⟨hD_of _ _ (Or.inr (Or.inr (Or.inl ⟨i, rfl, Or.inr hkR⟩))),
        hD_of _ _ (Or.inr (Or.inr (Or.inr ⟨i, j, rfl, Or.inr ⟨hkR, hRσ⟩⟩)))⟩
    · intro i j ⟨C, hC⟩; exact hV_of i j (Or.inr (Or.inr (hD_imp _ _ _ hC).1))
    · intro j ⟨C, hC⟩; exact hI_of j (Or.inr (Or.inr (hD_imp _ _ _ hC).1))
    · intro i j C hC; exact hC4a i j C (hD_imp _ _ _ hC).2
    · intro i j C k hC hlt hk; exact hC4b i j C k (hD_imp _ _ _ hC).2 hlt (hV_imp _ _ _ hk).2
    · intro C hC; exact hC5 C (hD_imp _ _ _ hC).2
    · intro j C m hC hm; exact hC6 j C m (hD_imp _ _ _ hC).2 (hI_imp _ _ hm).2
    · intro i j j' k C' hL hk hC'
      exact hC7L i j j' k C' (hL_imp _ _ _ hL).2 (hV_imp _ _ _ hk).2 (hD_imp _ _ _ hC').2
    · intro i j j' k C' hR hk hC'
      exact hC7R i j j' k C' (hR_imp _ _ _ hR).2 (hV_imp _ _ _ hk).2 (hD_imp _ _ _ hC').2
    · intro i j j' k C C' hL hk hC hC'
      exact hC8L i j j' k C C' (hL_imp _ _ _ hL).2 (hV_imp _ _ _ hk).2
        (hD_imp _ _ _ hC).2 (hD_imp _ _ _ hC').2
    · intro i j j' k C C' hR hk hC hC'
      exact hC8R i j j' k C C' (hR_imp _ _ _ hR).2 (hV_imp _ _ _ hk).2
        (hD_imp _ _ _ hC).2 (hD_imp _ _ _ hC').2
    · intro i j₁ j₂ j'
      exact ⟨fun h1 h2 => (hC9 i j₁ j₂ j').1 (hL_imp _ _ _ h1).2 (hL_imp _ _ _ h2).2,
        fun h1 h2 => (hC9 i j₁ j₂ j').2.1 (hR_imp _ _ _ h1).2 (hR_imp _ _ _ h2).2,
        fun ⟨h1, h2⟩ => (hC9 i j₁ j₂ j').2.2 ⟨(hL_imp _ _ _ h1).2, (hR_imp _ _ _ h2).2⟩⟩
  · -- `AdversaryInvariant E σ'`
    refine ⟨fun l hl h => hinv1 l hl (trimAssign_eq_some_imp h),
      fun i j h => hD_of i j (Or.inr (Or.inl h)),
      fun j h => hI_of j (Or.inr (Or.inl h)),
      fun i j h => hV_of i j (Or.inr (Or.inl h)),
      fun i j h => hL_of i j (Or.inr h),
      fun i j h => hR_of i j (Or.inr h)⟩
  · -- Cardinality bound `((usedAtLevel σ' i).card : ℝ) < t / 4` on every level `i : Fin s`
    intro i
    obtain ⟨h11D, h11RL, h11V, h11I⟩ := h11
    obtain ⟨hGE_D, hGE_I, hGE_V, hGE_L, hGE_R, _, _⟩ := hGE
    let R1 : Finset (Fin t) := Finset.univ.filter fun j => ω.aD i j = true
    let R2 : Finset (Fin t) :=
      if hi0 : i.val = 0 then Finset.univ.filter fun j => ω.aI j = true
      else Finset.univ.filter fun j => ω.aV ⟨i.val - 1, by omega⟩ j = true
    let R3 : Finset (Fin t) :=
      if hi0 : i.val = 0 then ∅
      else ω.levelA ⟨i.val - 1, by omega⟩
    let R4 : Finset (Fin t) :=
      if his : i.val < s - 1 then
        (ω.levelA ⟨i.val, his⟩).image fun jp =>
          (ω.leftChild M hM ⟨i.val, his⟩ jp).getD ⟨0, by omega⟩
      else ∅
    let R5 : Finset (Fin t) :=
      if his : i.val < s - 1 then
        (ω.levelA ⟨i.val, his⟩).image fun jp =>
          (ω.rightChild M hM ⟨i.val, his⟩ jp).getD ⟨0, by omega⟩
      else ∅
    let E1 : Finset (Fin t) := Finset.univ.filter fun j => isDMentioned E i j
    let E2 : Finset (Fin t) :=
      if hi0 : i.val = 0 then Finset.univ.filter fun j => isIImportant E j
      else Finset.univ.filter fun j => isVImportant E ⟨i.val - 1, by omega⟩ j
    let E3a : Finset (Fin t) :=
      if hi0 : i.val = 0 then ∅
      else Finset.univ.filter fun j => isLImportant E ⟨i.val - 1, by omega⟩ j
    let E3b : Finset (Fin t) :=
      if his : i.val < s - 1 then
        (Finset.univ.filter fun jp : Fin t => isLImportant E ⟨i.val, his⟩ jp).image fun jp =>
          if h : ∃ j', isSetLTo σ ⟨i.val, his⟩ jp j' then h.choose else ⟨0, by omega⟩
      else ∅
    let E4a : Finset (Fin t) :=
      if hi0 : i.val = 0 then ∅
      else Finset.univ.filter fun j => isRImportant E ⟨i.val - 1, by omega⟩ j
    let E4b : Finset (Fin t) :=
      if his : i.val < s - 1 then
        (Finset.univ.filter fun jp : Fin t => isRImportant E ⟨i.val, his⟩ jp).image fun jp =>
          if h : ∃ j', isSetRTo σ ⟨i.val, his⟩ jp j' then h.choose else ⟨0, by omega⟩
      else ∅
    have hρD : ∀ i' j, isSetD ρ i' j → ω.aD i' j = true := fun i' j ⟨C, hC⟩ => by
      cases h : ω.aD i' j
      · have h0 := hC ⟨0, by omega⟩ false
        dsimp only [ρ] at h0
        rw [ω.toPartialAssign_D_unset (hs := by omega) (M := M) (hM := hM) h] at h0
        exact nomatch h0
      · rfl
    have hρI : ∀ j, isSetI ρ j → ω.aI j = true := fun j ⟨m, hm⟩ => by
      cases h : ω.aI j
      · have h0 := hm m
        dsimp only [ρ] at h0
        rw [ω.toPartialAssign_I_unset (hs := by omega) (M := M) (hM := hM) (Or.inl h)] at h0
        exact nomatch h0
      · rfl
    have hρV : ∀ i' j, isSetV ρ i' j → ω.aV i' j = true := fun i' j ⟨k, hk⟩ => by
      cases h : ω.aV i' j
      · have h0 := hk k
        dsimp only [ρ] at h0
        rw [ω.toPartialAssign_V_unset (hs := by omega) (M := M) (hM := hM) h] at h0
        exact nomatch h0
      · rfl
    have hρL : ∀ i' j, isSetL ρ i' j → ∃ j', ω.leftChild M hM i' j = some j' :=
      fun i' j ⟨j₀, hj₀⟩ => by
        cases h : ω.leftChild M hM i' j
        · have h0 := hj₀ j₀
          dsimp only [ρ] at h0
          rw [ω.toPartialAssign_L_unset (hs := by omega) (M := M) (hM := hM) h] at h0
          exact nomatch h0
        · exact ⟨_, rfl⟩
    have hρR : ∀ i' j, isSetR ρ i' j → ∃ j', ω.rightChild M hM i' j = some j' :=
      fun i' j ⟨j₀, hj₀⟩ => by
        cases h : ω.rightChild M hM i' j
        · have h0 := hj₀ j₀
          dsimp only [ρ] at h0
          rw [ω.toPartialAssign_R_unset (hs := by omega) (M := M) (hM := hM) h] at h0
          exact nomatch h0
        · exact ⟨_, rfl⟩
    have hlevelA_of_L : ∀ i' j j', ω.leftChild M hM i' j = some j' → j ∈ ω.levelA i' :=
      fun _ _ _ h => ω.mem_levelA_of_leftChild_eq_some M hM h
    have hlevelA_of_R : ∀ i' j j', ω.rightChild M hM i' j = some j' → j ∈ ω.levelA i' :=
      fun _ _ _ h => ω.mem_levelA_of_rightChild_eq_some M hM h
    let U := R1 ∪ (R2 ∪ (R3 ∪ (R4 ∪ (R5 ∪ (E1 ∪ (E2 ∪ (E3a ∪ (E3b ∪ (E4a ∪ E4b)))))))))
    have hcover_D : ∀ j, trimKeepD ρ σ E i j → j ∈ U := by
      intro j hD
      rcases hD with hρ | hm | ⟨i', hi', hL | hR⟩ | ⟨i', jp, hi', ⟨hL, hLσ⟩ | ⟨hR, hRσ⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hρD i j hρ⟩)
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_)))))
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩
      · have hval := congrArg Fin.val hi'
        simp only [val_finLevelSucc] at hval
        have hi0 : i.val ≠ 0 := by omega
        have hi'eq : i' = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rcases hL with hρL' | himpL
        · obtain ⟨j', hj'⟩ := hρL _ j hρL'
          refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
          simp only [R3, hi0, ↓reduceDIte]
          rw [← hi'eq]
          exact hlevelA_of_L _ _ _ hj'
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_left _ ?_)))))))
          simp only [E3a, hi0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hi'eq]
          exact himpL
      · have hval := congrArg Fin.val hi'
        simp only [val_finLevelSucc] at hval
        have hi0 : i.val ≠ 0 := by omega
        have hi'eq : i' = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rcases hR with hρR' | himpR
        · obtain ⟨j', hj'⟩ := hρR _ j hρR'
          refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
          simp only [R3, hi0, ↓reduceDIte]
          rw [← hi'eq]
          exact hlevelA_of_R _ _ _ hj'
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_left _ ?_)))))))))
          simp only [E4a, hi0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hi'eq]
          exact himpR
      · have hval := congrArg Fin.val hi'
        simp only [val_finLevelPred] at hval
        have his : i.val < s - 1 := by omega
        have hi'eq : i' = ⟨i.val, his⟩ := Fin.ext (by dsimp; omega)
        rw [hi'eq] at hL hLσ
        rcases hL with hρL' | himpL
        · obtain ⟨j', hj'⟩ := hρL _ jp hρL'
          have hjeq : j = j' := isSetLTo_unique hLσ (isSetLTo_of_extends hext
            (ω.toPartialAssign_L_set (hs := by omega) (M := M) (hM := hM) hj'))
          subst hjeq
          refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ ?_)))
          simp only [R4, his, ↓reduceDIte, Finset.mem_image]
          exact ⟨jp, hlevelA_of_L _ _ _ hj', by simp [hj']⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_left _ ?_))))))))
          simp only [E3b, his, ↓reduceDIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          have hex : ∃ j', isSetLTo σ ⟨i.val, his⟩ jp j' := ⟨j, hLσ⟩
          refine ⟨jp, himpL, ?_⟩
          simp only [hex, ↓reduceDIte]
          exact isSetLTo_unique hex.choose_spec hLσ
      · have hval := congrArg Fin.val hi'
        simp only [val_finLevelPred] at hval
        have his : i.val < s - 1 := by omega
        have hi'eq : i' = ⟨i.val, his⟩ := Fin.ext (by dsimp; omega)
        rw [hi'eq] at hR hRσ
        rcases hR with hρR' | himpR
        · obtain ⟨j', hj'⟩ := hρR _ jp hρR'
          have hjeq : j = j' := isSetRTo_unique hRσ (isSetRTo_of_extends hext
            (ω.toPartialAssign_R_set (hs := by omega) (M := M) (hM := hM) hj'))
          subst hjeq
          refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))))
          simp only [R5, his, ↓reduceDIte, Finset.mem_image]
          exact ⟨jp, hlevelA_of_R _ _ _ hj', by simp [hj']⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_right _ ?_)))))))))
          simp only [E4b, his, ↓reduceDIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          have hex : ∃ j', isSetRTo σ ⟨i.val, his⟩ jp j' := ⟨j, hRσ⟩
          refine ⟨jp, himpR, ?_⟩
          simp only [hex, ↓reduceDIte]
          exact isSetRTo_unique hex.choose_spec hRσ
    have hsubU : usedAtLevel σ' i ⊆ U := by
      intro j hj
      have hu : isUsedAt σ' i j := (Finset.mem_filter.1 hj).2
      rcases hu with ⟨C, hC⟩ | ⟨hi0, ⟨m, hm⟩⟩ | ⟨i', hi', hV | hL | hR⟩ |
          ⟨i', jp, hi', hL | hR⟩
      · exact hcover_D j (hD_imp _ _ _ hC).1
      · rcases (hI_imp j m hm).1 with hρ | himp | hD
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          simp only [R2, hi0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hρI j hρ
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_left _ ?_))))))
          simp only [E2, hi0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact himp
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [← hi_eq] at hD
          exact hcover_D j hD
      · obtain ⟨k, hk⟩ := hV
        have hval := congrArg Fin.val hi'
        simp only [val_finLevelSucc] at hval
        have hi0 : i.val ≠ 0 := by omega
        have hi'eq : i' = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rcases (hV_imp i' j k hk).1 with hρ | himp | hD
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          simp only [R2, hi0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hi'eq]; exact hρV i' j hρ
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_left _ ?_))))))
          simp only [E2, hi0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hi'eq]; exact himp
        · rw [← hi'] at hD; exact hcover_D j hD
      · obtain ⟨j', hj'⟩ := hL
        exact hcover_D j (Or.inr (Or.inr (Or.inl ⟨i', hi', Or.inl (hL_imp _ _ _ hj').1⟩)))
      · obtain ⟨j', hj'⟩ := hR
        exact hcover_D j (Or.inr (Or.inr (Or.inl ⟨i', hi', Or.inr (hR_imp _ _ _ hj').1⟩)))
      · exact hcover_D j (Or.inr (Or.inr (Or.inr ⟨i', jp, hi', Or.inl (hL_imp _ _ _ hL)⟩)))
      · exact hcover_D j (Or.inr (Or.inr (Or.inr ⟨i', jp, hi', Or.inr (hR_imp _ _ _ hR)⟩)))
    have cR1 : R1.card ≤ M := h11D i
    have cR2 : R2.card ≤ M := by
      dsimp only [R2]; split_ifs
      · exact h11I
      · exact h11V _
    have cR3 : R3.card ≤ M := by
      dsimp only [R3]; split_ifs
      · simp
      · exact h11RL _
    have cR4 : R4.card ≤ M := by
      dsimp only [R4]; split_ifs
      · exact Finset.card_image_le.trans (h11RL _)
      · simp
    have cR5 : R5.card ≤ M := by
      dsimp only [R5]; split_ifs
      · exact Finset.card_image_le.trans (h11RL _)
      · simp
    have cE1 : (E1.card : ℝ) ≤ w := by
      have hle : E1.card ≤
          (Finset.univ.filter fun u : Fin s × Fin t => isDMentioned E u.1 u.2).card := by
        refine Finset.card_le_card_of_injOn (fun j => (i, j)) ?_ ?_
        · intro j hj
          simp only [E1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj
        · intro _ _ _ _ h; exact (Prod.mk.inj h).2
      exact (Nat.cast_le.2 hle).trans hGE_D
    have cE2 : (E2.card : ℝ) ≤ w := by
      dsimp only [E2]; split_ifs with hi0
      · exact hGE_I
      · have hle : (Finset.univ.filter fun j => isVImportant E ⟨i.val - 1, by omega⟩ j).card ≤
            (Finset.univ.filter fun u : Fin (s - 1) × Fin t => isVImportant E u.1 u.2).card := by
          refine Finset.card_le_card_of_injOn (fun j => (⟨i.val - 1, by omega⟩, j)) ?_ ?_
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact hj
          · intro _ _ _ _ h; exact (Prod.mk.inj h).2
        exact (Nat.cast_le.2 hle).trans hGE_V
    have cE3 : (E3a.card : ℝ) + (E3b.card : ℝ) ≤ w := by
      let WL := Finset.univ.filter fun u : Fin (s - 1) × Fin t => isLImportant E u.1 u.2
      let A : Finset (Fin (s - 1) × Fin t) :=
        if hi0 : i.val = 0 then ∅
        else (Finset.univ.filter fun j => isLImportant E ⟨i.val - 1, by omega⟩ j).image
          fun j => (⟨i.val - 1, by omega⟩, j)
      let B : Finset (Fin (s - 1) × Fin t) :=
        if his : i.val < s - 1 then
          (Finset.univ.filter fun jp => isLImportant E ⟨i.val, his⟩ jp).image
            fun jp => (⟨i.val, his⟩, jp)
        else ∅
      have hA : E3a.card = A.card := by
        dsimp only [E3a, A]; split_ifs
        · rfl
        · exact (Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2).symm
      have hB : E3b.card ≤ B.card := by
        dsimp only [E3b, B]; split_ifs
        · rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2]
          exact Finset.card_image_le
        · exact le_rfl
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro ⟨i₁, j₁⟩ h1 h2
        dsimp only [A, B] at h1 h2
        split_ifs at h1 h2 with hi0 his
        · simp at h1
        · simp at h1
        · simp only [Finset.mem_image] at h1 h2
          obtain ⟨_, _, h1e⟩ := h1
          obtain ⟨_, _, h2e⟩ := h2
          have hv1 := congrArg (fun u : Fin (s - 1) × Fin t => u.1.val) h1e
          have hv2 := congrArg (fun u : Fin (s - 1) × Fin t => u.1.val) h2e
          dsimp only at hv1 hv2
          omega
        · simp at h2
      have hsubWL : A ∪ B ⊆ WL := by
        intro u hu
        rcases Finset.mem_union.1 hu with h1 | h2
        · dsimp only [A] at h1; split_ifs at h1 with hi0
          · simp at h1
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h1
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩
        · dsimp only [B] at h2; split_ifs at h2 with his
          · obtain ⟨jp, hjp, rfl⟩ := Finset.mem_image.1 h2
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hjp).2⟩
          · simp at h2
      have hnat : E3a.card + E3b.card ≤ WL.card := by
        calc E3a.card + E3b.card ≤ A.card + B.card := Nat.add_le_add hA.le hB
          _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ WL.card := Finset.card_le_card hsubWL
      exact_mod_cast (Nat.cast_le (α := ℝ).2 hnat).trans hGE_L
    have cE4 : (E4a.card : ℝ) + (E4b.card : ℝ) ≤ w := by
      let WR := Finset.univ.filter fun u : Fin (s - 1) × Fin t => isRImportant E u.1 u.2
      let A : Finset (Fin (s - 1) × Fin t) :=
        if hi0 : i.val = 0 then ∅
        else (Finset.univ.filter fun j => isRImportant E ⟨i.val - 1, by omega⟩ j).image
          fun j => (⟨i.val - 1, by omega⟩, j)
      let B : Finset (Fin (s - 1) × Fin t) :=
        if his : i.val < s - 1 then
          (Finset.univ.filter fun jp => isRImportant E ⟨i.val, his⟩ jp).image
            fun jp => (⟨i.val, his⟩, jp)
        else ∅
      have hA : E4a.card = A.card := by
        dsimp only [E4a, A]; split_ifs
        · rfl
        · exact (Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2).symm
      have hB : E4b.card ≤ B.card := by
        dsimp only [E4b, B]; split_ifs
        · rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2]
          exact Finset.card_image_le
        · exact le_rfl
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro ⟨i₁, j₁⟩ h1 h2
        dsimp only [A, B] at h1 h2
        split_ifs at h1 h2 with hi0 his
        · simp at h1
        · simp at h1
        · simp only [Finset.mem_image] at h1 h2
          obtain ⟨_, _, h1e⟩ := h1
          obtain ⟨_, _, h2e⟩ := h2
          have hv1 := congrArg (fun u : Fin (s - 1) × Fin t => u.1.val) h1e
          have hv2 := congrArg (fun u : Fin (s - 1) × Fin t => u.1.val) h2e
          dsimp only at hv1 hv2
          omega
        · simp at h2
      have hsubWR : A ∪ B ⊆ WR := by
        intro u hu
        rcases Finset.mem_union.1 hu with h1 | h2
        · dsimp only [A] at h1; split_ifs at h1 with hi0
          · simp at h1
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h1
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩
        · dsimp only [B] at h2; split_ifs at h2 with his
          · obtain ⟨jp, hjp, rfl⟩ := Finset.mem_image.1 h2
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hjp).2⟩
          · simp at h2
      have hnat : E4a.card + E4b.card ≤ WR.card := by
        calc E4a.card + E4b.card ≤ A.card + B.card := Nat.add_le_add hA.le hB
          _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ WR.card := Finset.card_le_card hsubWR
      exact_mod_cast (Nat.cast_le (α := ℝ).2 hnat).trans hGE_R
    have hcard_le : (usedAtLevel σ' i).card ≤
        R1.card + R2.card + R3.card + R4.card + R5.card +
        E1.card + E2.card + E3a.card + E3b.card + E4a.card + E4b.card := by
      have h0 := Finset.card_le_card hsubU
      dsimp only [U] at h0
      have h1 := Finset.card_union_le R1
        (R2 ∪ (R3 ∪ (R4 ∪ (R5 ∪ (E1 ∪ (E2 ∪ (E3a ∪ (E3b ∪ (E4a ∪ E4b)))))))))
      have h2 := Finset.card_union_le R2
        (R3 ∪ (R4 ∪ (R5 ∪ (E1 ∪ (E2 ∪ (E3a ∪ (E3b ∪ (E4a ∪ E4b))))))))
      have h3 := Finset.card_union_le R3 (R4 ∪ (R5 ∪ (E1 ∪ (E2 ∪ (E3a ∪ (E3b ∪ (E4a ∪ E4b)))))))
      have h4 := Finset.card_union_le R4 (R5 ∪ (E1 ∪ (E2 ∪ (E3a ∪ (E3b ∪ (E4a ∪ E4b))))))
      have h5 := Finset.card_union_le R5 (E1 ∪ (E2 ∪ (E3a ∪ (E3b ∪ (E4a ∪ E4b)))))
      have h6 := Finset.card_union_le E1 (E2 ∪ (E3a ∪ (E3b ∪ (E4a ∪ E4b))))
      have h7 := Finset.card_union_le E2 (E3a ∪ (E3b ∪ (E4a ∪ E4b)))
      have h8 := Finset.card_union_le E3a (E3b ∪ (E4a ∪ E4b))
      have h9 := Finset.card_union_le E3b (E4a ∪ E4b)
      have h10 := Finset.card_union_le E4a E4b
      omega
    have hcard_r : ((usedAtLevel σ' i).card : ℝ) ≤
        (R1.card : ℝ) + (R2.card : ℝ) + (R3.card : ℝ) + (R4.card : ℝ) + (R5.card : ℝ) +
        (E1.card : ℝ) + (E2.card : ℝ) + (E3a.card : ℝ) + (E3b.card : ℝ) +
        (E4a.card : ℝ) + (E4b.card : ℝ) := by
      exact_mod_cast hcard_le
    have hR1 : (R1.card : ℝ) ≤ M := by exact_mod_cast cR1
    have hR2 : (R2.card : ℝ) ≤ M := by exact_mod_cast cR2
    have hR3 : (R3.card : ℝ) ≤ M := by exact_mod_cast cR3
    have hR4 : (R4.card : ℝ) ≤ M := by exact_mod_cast cR4
    have hR5 : (R5.card : ℝ) ≤ M := by exact_mod_cast cR5
    linarith

/-! ### Atomic block-update operations (`V`, `I`, `D`, `L`, `R`) -/

/-- Override `V(i, j, ·)` with `k`. -/
@[expose] def updV {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin (s - 1)) (j : Fin t) (k : Fin n) : RefPartialAssign n r s t
  | RefVar.V i' j' k' => if i' = i ∧ j' = j then some (decide (k' = k)) else σ (RefVar.V i' j' k')
  | v => σ v

/-- Override `I(j, ·)` with `m`. -/
@[expose] def updI {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (j : Fin t) (m : Fin r) : RefPartialAssign n r s t
  | RefVar.I j' m' => if j' = j then some (decide (m' = m)) else σ (RefVar.I j' m')
  | v => σ v

/-- Override `D(i, j, ·, ·)` with literal set `C`. -/
@[expose] def updD {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin s) (j : Fin t) (C : Finset (Literal (Fin n))) : RefPartialAssign n r s t
  | RefVar.D i' j' k b =>
      if i' = i ∧ j' = j then some (decide ((k, b) ∈ C)) else σ (RefVar.D i' j' k b)
  | v => σ v

/-- Override `L(i, j, ·)` with `j₀`. -/
@[expose] def updL {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin (s - 1)) (j j₀ : Fin t) : RefPartialAssign n r s t
  | RefVar.L i' j' j'' =>
      if i' = i ∧ j' = j then some (decide (j'' = j₀)) else σ (RefVar.L i' j' j'')
  | v => σ v

/-- Value of `updL` on the updated `L(i, j, ·)` block. -/
@[simp] theorem updL_L_self {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin (s - 1)) (j j₀ j'' : Fin t) :
    updL σ i j j₀ (RefVar.L i j j'') = some (decide (j'' = j₀)) := by
  simp [updL]

/-- Value of `updL` on any other `L(i', j', ·)` block. -/
theorem updL_L_of_ne {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    {i i' : Fin (s - 1)} {j j' j₀ j'' : Fin t} (h : ¬ (i' = i ∧ j' = j)) :
    updL σ i j j₀ (RefVar.L i' j' j'') = σ (RefVar.L i' j' j'') := by
  simp [updL, h]

/-- Override `R(i, j, ·)` with `j₀`. -/
@[expose] def updR {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin (s - 1)) (j j₀ : Fin t) : RefPartialAssign n r s t
  | RefVar.R i' j' j'' =>
      if i' = i ∧ j' = j then some (decide (j'' = j₀)) else σ (RefVar.R i' j' j'')
  | v => σ v

/-- Value of `updR` on the updated `R(i, j, ·)` block. -/
@[simp] theorem updR_R_self {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin (s - 1)) (j j₀ j'' : Fin t) :
    updR σ i j j₀ (RefVar.R i j j'') = some (decide (j'' = j₀)) := by
  simp [updR]

/-- Value of `updR` on any other `R(i', j', ·)` block. -/
theorem updR_R_of_ne {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    {i i' : Fin (s - 1)} {j j' j₀ j'' : Fin t} (h : ¬ (i' = i ∧ j' = j)) :
    updR σ i j j₀ (RefVar.R i' j' j'') = σ (RefVar.R i' j' j'') := by
  simp [updR, h]

theorem exists_good_V_val {n r s t : ℕ} (hn : 1 ≤ n)
    (E : Clause (RefVar n r s t)) (i : Fin (s - 1)) (j : Fin t)
    (hnot : ¬ isVImportant E i j) :
    (∀ k : Fin n, (RefVar.V i j k, false) ∉ E) ∧
    ∃ k₀ : Fin n, (RefVar.V i j k₀, true) ∉ E := by
  have hneg : ∀ k : Fin n, (RefVar.V i j k, false) ∉ E :=
    fun k hk => hnot (Or.inl ⟨k, hk⟩)
  refine ⟨hneg, ?_⟩
  have hlt : ((Finset.univ.filter fun k : Fin n => (RefVar.V i j k, true) ∈ E).card : ℝ) <
      (n : ℝ) / 2 := lt_of_not_ge fun hge => hnot (Or.inr hge)
  have hlt_n : (Finset.univ.filter fun k : Fin n => (RefVar.V i j k, true) ∈ E).card < n := by
    have : ((Finset.univ.filter fun k : Fin n => (RefVar.V i j k, true) ∈ E).card : ℝ) <
        (n : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      linarith
    exact_mod_cast this
  have hne : (Finset.univ.filter fun k : Fin n => (RefVar.V i j k, true) ∈ E) ≠ Finset.univ := by
    intro heq; rw [heq, Finset.card_univ, Fintype.card_fin] at hlt_n; exact lt_irrefl _ hlt_n
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, hne⟩)
  exact ⟨k₀, fun hm => hk₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)⟩

theorem exists_good_I_val {n r s t : ℕ} (hr : 1 ≤ r)
    (E : Clause (RefVar n r s t)) (j : Fin t) (hnot : ¬ isIImportant E j) :
    (∀ m : Fin r, (RefVar.I j m, false) ∉ E) ∧
    ∃ m₀ : Fin r, (RefVar.I j m₀, true) ∉ E := by
  have hneg : ∀ m : Fin r, (RefVar.I j m, false) ∉ E :=
    fun m hm => hnot (Or.inl ⟨m, hm⟩)
  refine ⟨hneg, ?_⟩
  have hlt : ((Finset.univ.filter fun m : Fin r => (RefVar.I j m, true) ∈ E).card : ℝ) <
      (r : ℝ) / 2 := lt_of_not_ge fun hge => hnot (Or.inr hge)
  have hlt_r : (Finset.univ.filter fun m : Fin r => (RefVar.I j m, true) ∈ E).card < r := by
    have : ((Finset.univ.filter fun m : Fin r => (RefVar.I j m, true) ∈ E).card : ℝ) <
        (r : ℝ) := by
      have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr
      linarith
    exact_mod_cast this
  have hne : (Finset.univ.filter fun m : Fin r => (RefVar.I j m, true) ∈ E) ≠ Finset.univ := by
    intro heq; rw [heq, Finset.card_univ, Fintype.card_fin] at hlt_r; exact lt_irrefl _ hlt_r
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, hne⟩)
  exact ⟨m₀, fun hm => hm₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)⟩

/-- Extending an admissible `σ` on an unset `V(i, j)` block with an explicit value `k₀`. -/
theorem updV_admissible {n r s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (F : Fin r → Clause (Fin n)) (ρ σ : RefPartialAssign n r s t)
    (E : Clause (RefVar n r s t))
    (hadm : IsAdmissible F hs ht ρ σ) (hinv : AdversaryInvariant E σ)
    (i : Fin (s - 1)) (j : Fin t) (hunV : isUnsetV σ i j) (k₀ : Fin n)
    (hneg : ∀ k : Fin n, (RefVar.V i j k, false) ∉ E)
    (hpos : (RefVar.V i j k₀, true) ∉ E) :
    let τ := updV σ i j k₀
    Extends τ σ ∧ IsAdmissible F hs ht ρ τ ∧ AdversaryInvariant E τ ∧ isSetVTo τ i j k₀ ∧
    ∀ i' : Fin s, i' ≠ finLevelSucc i → ∀ j' : Fin t, isUsedAt τ i' j' ↔ isUsedAt σ i' j' := by
  have hunD : isUnsetD σ (finLevelSucc i) j := by
    rcases hadm.2.1 (finLevelSucc i) j with hsetD | hunD
    · obtain ⟨k, hk⟩ := hadm.2.2.2.2.2.2.2.2.1 i j hsetD
      have := (hk k).symm.trans (hunV k); exact nomatch this
    · exact hunD
  let τ := updV σ i j k₀
  have hextστ : Extends τ σ := by
    intro v b hv
    cases v with
    | V i' j' k' =>
      dsimp only [τ, updV]
      split_ifs with h
      · exfalso; rcases h with ⟨rfl, rfl⟩; rw [hunV k'] at hv; exact nomatch hv
      · exact hv
    | _ => exact hv
  have hV_iff : ∀ i' j' k', isSetVTo τ i' j' k' ↔
      (i' = i ∧ j' = j ∧ k' = k₀) ∨ (¬ (i' = i ∧ j' = j) ∧ isSetVTo σ i' j' k') := by
    intro i' j' k'
    by_cases h : i' = i ∧ j' = j
    · rcases h with ⟨rfl, rfl⟩
      constructor
      · intro hset
        have h0 : isSetVTo τ i' j' k₀ := fun x => by simp [τ, updV]
        exact Or.inl ⟨rfl, rfl, isSetVTo_unique hset h0⟩
      · rintro (⟨_, _, rfl⟩ | ⟨hnot, _⟩)
        · exact fun x => by simp [τ, updV]
        · exact absurd ⟨rfl, rfl⟩ hnot
    · constructor
      · intro hset; exact Or.inr ⟨h, fun x => by simpa [τ, updV, h] using hset x⟩
      · rintro (⟨rfl, rfl, _⟩ | ⟨_, hset⟩)
        · exact absurd ⟨rfl, rfl⟩ h
        · exact fun x => by simpa [τ, updV, h] using hset x
  have hsetV_ij : isSetVTo τ i j k₀ := fun x => by simp [τ, updV]
  obtain ⟨hext, hC1D, hC1V, hC1I, hC1L, hC1R, hC2L, hC2R, hC3V, hC3I,
    hC4a, hC4b, hC5, hC6, hC7L, hC7R, hC8L, hC8R, hC9⟩ := hadm
  refine ⟨hextστ, ?_, ?_, hsetV_ij, ?_⟩
  · refine ⟨fun v b hv => hextστ v b (hext v b hv),
      hC1D, fun i' j' => by
        by_cases h : i' = i ∧ j' = j
        · rcases h with ⟨rfl, rfl⟩; exact Or.inl ⟨k₀, hsetV_ij⟩
        · rcases hC1V i' j' with ⟨k, hk⟩ | hun
          · exact Or.inl ⟨k, (hV_iff i' j' k).2 (Or.inr ⟨h, hk⟩)⟩
          · exact Or.inr fun k => by simpa [τ, updV, h] using hun k,
      hC1I, hC1L, hC1R, hC2L, hC2R,
      fun i' j' hD => let ⟨k, hk⟩ := hC3V i' j' hD; ⟨k, isSetVTo_of_extends hextστ hk⟩,
      hC3I, hC4a,
      fun i' j' C k hC hlt hk => by
        rcases (hV_iff i' j' k).1 hk with ⟨rfl, rfl, _⟩ | ⟨_, hkσ⟩
        · exfalso; have := (hC ⟨0, hn⟩ false).symm.trans (hunD ⟨0, hn⟩ false); exact nomatch this
        · exact hC4b i' j' C k hC hlt hkσ,
      hC5, hC6,
      fun i' j' j'' k C' hL hk hC' => by
        rcases (hV_iff i' j' k).1 hk with ⟨rfl, rfl, _⟩ | ⟨_, hkσ⟩
        · exfalso; obtain ⟨C, hC⟩ := (hC2L i' j' j'' hL).1
          have := (hC ⟨0, hn⟩ false).symm.trans (hunD ⟨0, hn⟩ false); exact nomatch this
        · exact hC7L i' j' j'' k C' hL hkσ hC',
      fun i' j' j'' k C' hR hk hC' => by
        rcases (hV_iff i' j' k).1 hk with ⟨rfl, rfl, _⟩ | ⟨_, hkσ⟩
        · exfalso; obtain ⟨C, hC⟩ := (hC2R i' j' j'' hR).1
          have := (hC ⟨0, hn⟩ false).symm.trans (hunD ⟨0, hn⟩ false); exact nomatch this
        · exact hC7R i' j' j'' k C' hR hkσ hC',
      fun i' j' j'' k C C' hL hk hC hC' => by
        rcases (hV_iff i' j' k).1 hk with ⟨rfl, rfl, _⟩ | ⟨_, hkσ⟩
        · exfalso; have := (hC ⟨0, hn⟩ false).symm.trans (hunD ⟨0, hn⟩ false); exact nomatch this
        · exact hC8L i' j' j'' k C C' hL hkσ hC hC',
      fun i' j' j'' k C C' hR hk hC hC' => by
        rcases (hV_iff i' j' k).1 hk with ⟨rfl, rfl, _⟩ | ⟨_, hkσ⟩
        · exfalso; have := (hC ⟨0, hn⟩ false).symm.trans (hunD ⟨0, hn⟩ false); exact nomatch this
        · exact hC8R i' j' j'' k C C' hR hkσ hC hC',
      hC9⟩
  · refine ⟨?_, hinv.2.1, hinv.2.2.1,
      fun i' j' h => let ⟨k, hk⟩ := hinv.2.2.2.1 i' j' h; ⟨k, isSetVTo_of_extends hextστ hk⟩,
      hinv.2.2.2.2.1, hinv.2.2.2.2.2⟩
    intro ⟨v, b⟩ hl heq
    cases v with
    | V i' j' k' =>
      dsimp only [τ, updV] at heq
      split_ifs at heq with h
      · rcases h with ⟨rfl, rfl⟩
        cases b
        · exact hneg k' hl
        · have hk' : k' = k₀ := by simpa using heq
          subst hk'; exact hpos hl
      · exact hinv.1 _ hl heq
    | _ => exact hinv.1 _ hl heq
  · intro i' hne j'
    unfold isUsedAt
    constructor
    · rintro (hD | hI | ⟨i'', hi'', ⟨k, hk⟩ | hL | hR⟩ | hB)
      · exact Or.inl hD
      · exact Or.inr (Or.inl hI)
      · rcases (hV_iff i'' j' k).1 hk with ⟨rfl, rfl, _⟩ | ⟨_, hkσ⟩
        · exact absurd hi'' hne
        · exact Or.inr (Or.inr (Or.inl ⟨i'', hi'', Or.inl ⟨k, hkσ⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨i'', hi'', Or.inr (Or.inl hL)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨i'', hi'', Or.inr (Or.inr hR)⟩))
      · exact Or.inr (Or.inr (Or.inr hB))
    · rintro (hD | hI | ⟨i'', hi'', ⟨k, hk⟩ | hL | hR⟩ | hB)
      · exact Or.inl hD
      · exact Or.inr (Or.inl hI)
      · exact Or.inr (Or.inr (Or.inl ⟨i'', hi'', Or.inl ⟨k, isSetVTo_of_extends hextστ hk⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨i'', hi'', Or.inr (Or.inl hL)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨i'', hi'', Or.inr (Or.inr hR)⟩))
      · exact Or.inr (Or.inr (Or.inr hB))

/-- Extending an admissible `σ` on an unset `I(j)` block with an explicit value `m₀`. -/
theorem updI_admissible {n r s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (F : Fin r → Clause (Fin n)) (ρ σ : RefPartialAssign n r s t)
    (E : Clause (RefVar n r s t))
    (hadm : IsAdmissible F hs ht ρ σ) (hinv : AdversaryInvariant E σ)
    (j : Fin t) (hunI : isUnsetI σ j) (m₀ : Fin r)
    (hneg : ∀ m : Fin r, (RefVar.I j m, false) ∉ E)
    (hpos : (RefVar.I j m₀, true) ∉ E) :
    let τ := updI σ j m₀
    Extends τ σ ∧ IsAdmissible F hs ht ρ τ ∧ AdversaryInvariant E τ ∧ isSetITo τ j m₀ ∧
    ∀ i' : Fin s, i' ≠ ⟨0, hs⟩ → ∀ j' : Fin t, isUsedAt τ i' j' ↔ isUsedAt σ i' j' := by
  have hunD : isUnsetD σ ⟨0, hs⟩ j := by
    rcases hadm.2.1 ⟨0, hs⟩ j with hsetD | hunD
    · obtain ⟨m, hm⟩ := hadm.2.2.2.2.2.2.2.2.2.1 j hsetD
      have := (hm m).symm.trans (hunI m); exact nomatch this
    · exact hunD
  let τ := updI σ j m₀
  have hextστ : Extends τ σ := by
    intro v b hv
    cases v with
    | I j' m' =>
      dsimp only [τ, updI]
      split_ifs with h
      · subst h; rw [hunI m'] at hv; exact nomatch hv
      · exact hv
    | _ => exact hv
  have hI_iff : ∀ j' m', isSetITo τ j' m' ↔
      (j' = j ∧ m' = m₀) ∨ (j' ≠ j ∧ isSetITo σ j' m') := by
    intro j' m'
    by_cases h : j' = j
    · subst h
      constructor
      · intro hset
        have h0 : isSetITo τ j' m₀ := fun x => by simp [τ, updI]
        exact Or.inl ⟨rfl, isSetITo_unique hset h0⟩
      · rintro (⟨_, rfl⟩ | ⟨hnot, _⟩)
        · exact fun x => by simp [τ, updI]
        · exact absurd rfl hnot
    · constructor
      · intro hset; exact Or.inr ⟨h, fun x => by simpa [τ, updI, h] using hset x⟩
      · rintro (⟨rfl, _⟩ | ⟨_, hset⟩)
        · exact absurd rfl h
        · exact fun x => by simpa [τ, updI, h] using hset x
  have hsetI_j : isSetITo τ j m₀ := fun x => by simp [τ, updI]
  obtain ⟨hext, hC1D, hC1V, hC1I, hC1L, hC1R, hC2L, hC2R, hC3V, hC3I,
    hC4a, hC4b, hC5, hC6, hC7L, hC7R, hC8L, hC8R, hC9⟩ := hadm
  refine ⟨hextστ, ?_, ?_, hsetI_j, ?_⟩
  · refine ⟨fun v b hv => hextστ v b (hext v b hv),
      hC1D, hC1V, fun j' => by
        by_cases h : j' = j
        · subst h; exact Or.inl ⟨m₀, hsetI_j⟩
        · rcases hC1I j' with ⟨m, hm⟩ | hun
          · exact Or.inl ⟨m, (hI_iff j' m).2 (Or.inr ⟨h, hm⟩)⟩
          · exact Or.inr fun m => by simpa [τ, updI, h] using hun m,
      hC1L, hC1R, hC2L, hC2R, hC3V,
      fun j' hD => let ⟨m, hm⟩ := hC3I j' hD; ⟨m, isSetITo_of_extends hextστ hm⟩,
      hC4a, hC4b, hC5,
      fun j' C m hC hm => by
        rcases (hI_iff j' m).1 hm with ⟨rfl, _⟩ | ⟨_, hmσ⟩
        · exfalso; have := (hC ⟨0, hn⟩ false).symm.trans (hunD ⟨0, hn⟩ false); exact nomatch this
        · exact hC6 j' C m hC hmσ,
      hC7L, hC7R, hC8L, hC8R, hC9⟩
  · refine ⟨?_, hinv.2.1,
      fun j' h => let ⟨m, hm⟩ := hinv.2.2.1 j' h; ⟨m, isSetITo_of_extends hextστ hm⟩,
      hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2⟩
    intro ⟨v, b⟩ hl heq
    cases v with
    | I j' m' =>
      dsimp only [τ, updI] at heq
      split_ifs at heq with h
      · subst h
        cases b
        · exact hneg m' hl
        · have hm' : m' = m₀ := by simpa using heq
          subst hm'; exact hpos hl
      · exact hinv.1 _ hl heq
    | _ => exact hinv.1 _ hl heq
  · intro i' hne j'
    unfold isUsedAt
    constructor
    · rintro (hD | ⟨hi0, _⟩ | hVLR | hB)
      · exact Or.inl hD
      · exact absurd (Fin.ext hi0) hne
      · exact Or.inr (Or.inr (Or.inl hVLR))
      · exact Or.inr (Or.inr (Or.inr hB))
    · rintro (hD | ⟨hi0, _⟩ | hVLR | hB)
      · exact Or.inl hD
      · exact absurd (Fin.ext hi0) hne
      · exact Or.inr (Or.inr (Or.inl hVLR))
      · exact Or.inr (Or.inr (Or.inr hB))

/-- Extending an admissible `σ` on an unset `D(i, j)` block with an explicit clause `C`. -/
theorem updD_admissible {n r s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (F : Fin r → Clause (Fin n)) (ρ σ : RefPartialAssign n r s t)
    (E : Clause (RefVar n r s t))
    (hadm : IsAdmissible F hs ht ρ σ) (hinv : AdversaryInvariant E σ)
    (i : Fin s) (j : Fin t) (C : Finset (Literal (Fin n)))
    (hunD : isUnsetD σ i j) (hnotM : ¬ isDMentioned E i j)
    (hntC : LitSetNonTaut C) (hcardC : min (s - 1 - i.val) n ≤ C.card)
    (hVcompat : ∀ (i' : Fin (s - 1)), i = finLevelSucc i' →
      isSetV σ i' j ∧ ∀ k, isSetVTo σ i' j k → C.card < n → (k, true) ∉ C ∧ (k, false) ∉ C)
    (hIcompat : i = ⟨0, hs⟩ → isSetI σ j ∧ ∀ m, isSetITo σ j m → ∀ l ∈ F m, l ∈ C)
    (htop : i = ⟨s - 1, by omega⟩ → j = ⟨t - 1, by omega⟩ → C = ∅) :
    let τ := updD σ i j C
    Extends τ σ ∧ IsAdmissible F hs ht ρ τ ∧ AdversaryInvariant E τ ∧ isSetDTo τ i j C ∧
    ∀ i' : Fin s, i' ≠ i → ∀ j' : Fin t, isUsedAt τ i' j' ↔ isUsedAt σ i' j' := by
  let τ := updD σ i j C
  have hextστ : Extends τ σ := by
    intro v b hv
    cases v with
    | D i' j' k b' =>
      dsimp only [τ, updD]
      split_ifs with h
      · exfalso; rcases h with ⟨rfl, rfl⟩; rw [hunD k b'] at hv; exact nomatch hv
      · exact hv
    | _ => exact hv
  have hD_iff : ∀ i' j' C', isSetDTo τ i' j' C' ↔
      (i' = i ∧ j' = j ∧ C' = C) ∨ (¬ (i' = i ∧ j' = j) ∧ isSetDTo σ i' j' C') := by
    intro i' j' C'
    by_cases h : i' = i ∧ j' = j
    · rcases h with ⟨rfl, rfl⟩
      constructor
      · intro hset
        have h0 : isSetDTo τ i' j' C := fun k b => by simp [τ, updD]
        exact Or.inl ⟨rfl, rfl, isSetDTo_unique hset h0⟩
      · rintro (⟨_, _, rfl⟩ | ⟨hnot, _⟩)
        · exact fun k b => by simp [τ, updD]
        · exact absurd ⟨rfl, rfl⟩ hnot
    · constructor
      · intro hset; exact Or.inr ⟨h, fun k b => by simpa [τ, updD, h] using hset k b⟩
      · rintro (⟨rfl, rfl, _⟩ | ⟨_, hset⟩)
        · exact absurd ⟨rfl, rfl⟩ h
        · exact fun k b => by simpa [τ, updD, h] using hset k b
  have hsetD_ij : isSetDTo τ i j C := fun k b => by simp [τ, updD]
  obtain ⟨hext, hC1D, hC1V, hC1I, hC1L, hC1R, hC2L, hC2R, hC3V, hC3I,
    hC4a, hC4b, hC5, hC6, hC7L, hC7R, hC8L, hC8R, hC9⟩ := hadm
  have hnoParentL : ∀ (i' : Fin (s - 1)) (j'' : Fin t), i = finLevelSucc i' →
      ¬ isSetLTo σ i' j j'' := fun i' j'' hi' hL => by
    obtain ⟨C', hC'⟩ := (hC2L i' j j'' hL).1
    rw [← hi'] at hC'
    have := (hC' ⟨0, hn⟩ false).symm.trans (hunD ⟨0, hn⟩ false); exact nomatch this
  have hnoParentR : ∀ (i' : Fin (s - 1)) (j'' : Fin t), i = finLevelSucc i' →
      ¬ isSetRTo σ i' j j'' := fun i' j'' hi' hR => by
    obtain ⟨C', hC'⟩ := (hC2R i' j j'' hR).1
    rw [← hi'] at hC'
    have := (hC' ⟨0, hn⟩ false).symm.trans (hunD ⟨0, hn⟩ false); exact nomatch this
  have hnoChildL : ∀ (i' : Fin (s - 1)) (jp : Fin t), i = finLevelPred i' →
      ¬ isSetLTo σ i' jp j := fun i' jp hi' hL => by
    obtain ⟨C', hC'⟩ := (hC2L i' jp j hL).2
    rw [← hi'] at hC'
    have := (hC' ⟨0, hn⟩ false).symm.trans (hunD ⟨0, hn⟩ false); exact nomatch this
  have hnoChildR : ∀ (i' : Fin (s - 1)) (jp : Fin t), i = finLevelPred i' →
      ¬ isSetRTo σ i' jp j := fun i' jp hi' hR => by
    obtain ⟨C', hC'⟩ := (hC2R i' jp j hR).2
    rw [← hi'] at hC'
    have := (hC' ⟨0, hn⟩ false).symm.trans (hunD ⟨0, hn⟩ false); exact nomatch this
  refine ⟨hextστ, ?_, ?_, hsetD_ij, ?_⟩
  · refine ⟨fun v b hv => hextστ v b (hext v b hv),
      fun i' j' => by
        by_cases h : i' = i ∧ j' = j
        · rcases h with ⟨rfl, rfl⟩; exact Or.inl ⟨C, hsetD_ij⟩
        · rcases hC1D i' j' with ⟨C', hC'⟩ | hun
          · exact Or.inl ⟨C', (hD_iff i' j' C').2 (Or.inr ⟨h, hC'⟩)⟩
          · exact Or.inr fun k b => by simpa [τ, updD, h] using hun k b,
      hC1V, hC1I, hC1L, hC1R,
      fun i' j' j'' hL =>
        let ⟨⟨C1, h1⟩, ⟨C2, h2⟩⟩ := hC2L i' j' j'' hL
        ⟨⟨C1, isSetDTo_of_extends hextστ h1⟩, ⟨C2, isSetDTo_of_extends hextστ h2⟩⟩,
      fun i' j' j'' hR =>
        let ⟨⟨C1, h1⟩, ⟨C2, h2⟩⟩ := hC2R i' j' j'' hR
        ⟨⟨C1, isSetDTo_of_extends hextστ h1⟩, ⟨C2, isSetDTo_of_extends hextστ h2⟩⟩,
      fun i' j' ⟨C', hC'⟩ => by
        rcases (hD_iff _ _ _).1 hC' with ⟨h1, rfl, _⟩ | ⟨_, hσ⟩
        · exact (hVcompat i' h1.symm).1
        · exact hC3V i' j' ⟨C', hσ⟩,
      fun j' ⟨C', hC'⟩ => by
        rcases (hD_iff _ _ _).1 hC' with ⟨h1, rfl, _⟩ | ⟨_, hσ⟩
        · exact (hIcompat h1.symm).1
        · exact hC3I j' ⟨C', hσ⟩,
      fun i' j' C' hC' => by
        rcases (hD_iff _ _ _).1 hC' with ⟨rfl, rfl, rfl⟩ | ⟨_, hσ⟩
        · exact ⟨hntC, hcardC⟩
        · exact hC4a i' j' C' hσ,
      fun i' j' C' k hC' hlt hk => by
        rcases (hD_iff _ _ _).1 hC' with ⟨h1, rfl, rfl⟩ | ⟨_, hσ⟩
        · exact (hVcompat i' h1.symm).2 k hk hlt
        · exact hC4b i' j' C' k hσ hlt hk,
      fun C' hC' => by
        rcases (hD_iff _ _ _).1 hC' with ⟨h1, h2, rfl⟩ | ⟨_, hσ⟩
        · exact htop h1.symm h2.symm
        · exact hC5 C' hσ,
      fun j' C' m hC' hm => by
        rcases (hD_iff _ _ _).1 hC' with ⟨h1, rfl, rfl⟩ | ⟨_, hσ⟩
        · exact (hIcompat h1.symm).2 m hm
        · exact hC6 j' C' m hσ hm,
      fun i' j' j'' k C' hL hk hC' => by
        rcases (hD_iff _ _ _).1 hC' with ⟨h1, rfl, _⟩ | ⟨_, hσ⟩
        · exact absurd hL (hnoChildL i' j' h1.symm)
        · exact hC7L i' j' j'' k C' hL hk hσ,
      fun i' j' j'' k C' hR hk hC' => by
        rcases (hD_iff _ _ _).1 hC' with ⟨h1, rfl, _⟩ | ⟨_, hσ⟩
        · exact absurd hR (hnoChildR i' j' h1.symm)
        · exact hC7R i' j' j'' k C' hR hk hσ,
      fun i' j' j'' k C₁ C₂ hL hk hC₁ hC₂ => by
        rcases (hD_iff _ _ _).1 hC₁ with ⟨h1, rfl, _⟩ | ⟨_, hσ₁⟩
        · exact absurd hL (hnoParentL i' j'' h1.symm)
        · rcases (hD_iff _ _ _).1 hC₂ with ⟨h2, rfl, _⟩ | ⟨_, hσ₂⟩
          · exact absurd hL (hnoChildL i' j' h2.symm)
          · exact hC8L i' j' j'' k C₁ C₂ hL hk hσ₁ hσ₂,
      fun i' j' j'' k C₁ C₂ hR hk hC₁ hC₂ => by
        rcases (hD_iff _ _ _).1 hC₁ with ⟨h1, rfl, _⟩ | ⟨_, hσ₁⟩
        · exact absurd hR (hnoParentR i' j'' h1.symm)
        · rcases (hD_iff _ _ _).1 hC₂ with ⟨h2, rfl, _⟩ | ⟨_, hσ₂⟩
          · exact absurd hR (hnoChildR i' j' h2.symm)
          · exact hC8R i' j' j'' k C₁ C₂ hR hk hσ₁ hσ₂,
      hC9⟩
  · refine ⟨?_,
      fun i' j' h => let ⟨C', hC'⟩ := hinv.2.1 i' j' h; ⟨C', isSetDTo_of_extends hextστ hC'⟩,
      hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2⟩
    intro ⟨v, b⟩ hl heq
    cases v with
    | D i' j' k b' =>
      dsimp only [τ, updD] at heq
      split_ifs at heq with h
      · rcases h with ⟨rfl, rfl⟩
        exact hnotM ⟨k, b', b, hl⟩
      · exact hinv.1 _ hl heq
    | _ => exact hinv.1 _ hl heq
  · intro i' hne j'
    unfold isUsedAt
    constructor
    · rintro (⟨C', hC'⟩ | hI | hVLR | hB)
      · rcases (hD_iff _ _ _).1 hC' with ⟨rfl, rfl, _⟩ | ⟨_, hσ⟩
        · exact absurd rfl hne
        · exact Or.inl ⟨C', hσ⟩
      · exact Or.inr (Or.inl hI)
      · exact Or.inr (Or.inr (Or.inl hVLR))
      · exact Or.inr (Or.inr (Or.inr hB))
    · rintro (⟨C', hC'⟩ | hI | hVLR | hB)
      · exact Or.inl ⟨C', isSetDTo_of_extends hextστ hC'⟩
      · exact Or.inr (Or.inl hI)
      · exact Or.inr (Or.inr (Or.inl hVLR))
      · exact Or.inr (Or.inr (Or.inr hB))

/-- Extending an admissible `σ` on an unset `D(i, j)` block (setting `V(i - 1, j)` or `I(j)` first
if needed), without changing `isUsedAt` on any other level `i' ≠ i`. -/
theorem extend_unset_D {n r s t : ℕ}
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (F : Fin r → Clause (Fin n)) (hntF : ∀ m : Fin r, Clause.IsNonTaut (F m))
    (ρ σ : RefPartialAssign n r s t) (E : Clause (RefVar n r s t))
    (hadm : IsAdmissible F (by omega) (by omega) ρ σ) (hinv : AdversaryInvariant E σ)
    (i : Fin s) (j : Fin t) (hunD : isUnsetD σ i j) :
    ∃ τ : RefPartialAssign n r s t,
      Extends τ σ ∧ IsAdmissible F (by omega) (by omega) ρ τ ∧ AdversaryInvariant E τ ∧
      isSetD τ i j ∧
      ∀ i' : Fin s, i' ≠ i → ∀ j' : Fin t, isUsedAt τ i' j' ↔ isUsedAt σ i' j' := by
  have hnotM : ¬ isDMentioned E i j := fun h => by
    obtain ⟨C, hC⟩ := hinv.2.1 i j h
    have := (hC ⟨0, by omega⟩ false).symm.trans (hunD ⟨0, by omega⟩ false); exact nomatch this
  by_cases hi0 : i.val = 0
  · -- Level `0`: set `I(j)` if unset, then set `D(0, j)` to `extendNonTaut (F m).toFinset`.
    have hs0 : 0 < s := by omega
    have hi_eq : i = ⟨0, hs0⟩ := Fin.ext hi0
    rw [hi_eq] at hunD hnotM ⊢
    have hstepI : ∃ σ₁, Extends σ₁ σ ∧ IsAdmissible F (by omega) (by omega) ρ σ₁ ∧
        AdversaryInvariant E σ₁ ∧ isSetI σ₁ j ∧ isUnsetD σ₁ ⟨0, hs0⟩ j ∧
        ∀ i' : Fin s, i' ≠ ⟨0, hs0⟩ → ∀ j' : Fin t, isUsedAt σ₁ i' j' ↔ isUsedAt σ i' j' := by
      rcases hadm.2.2.2.1 j with hsetI | hunI
      · exact ⟨σ, fun _ _ h => h, hadm, hinv, hsetI, hunD, fun _ _ _ => Iff.rfl⟩
      · have hnotImp : ¬ isIImportant E j := fun h => by
          obtain ⟨m, hm⟩ := hinv.2.2.1 j h
          have := (hm m).symm.trans (hunI m); exact nomatch this
        obtain ⟨hneg, m₀, hpos⟩ := exists_good_I_val hr E j hnotImp
        obtain ⟨hext1, hadm1, hinv1, hsetI1, hused1⟩ :=
          updI_admissible (by omega) (by omega) (by omega) F ρ σ E hadm hinv j hunI m₀ hneg hpos
        exact ⟨updI σ j m₀, hext1, hadm1, hinv1, ⟨m₀, hsetI1⟩, hunD, hused1⟩
    obtain ⟨σ₁, hext1, hadm1, hinv1, ⟨m, hm⟩, hunD1, hused1⟩ := hstepI
    have hnt_Fm : LitSetNonTaut (F m).toFinset := by
      intro k ⟨ht', hf'⟩
      exact hntF m k ⟨List.mem_toFinset.1 ht', List.mem_toFinset.1 hf'⟩
    let C := extendNonTaut (F m).toFinset
    have hcardC : min (s - 1 - (⟨0, hs0⟩ : Fin s).val) n ≤ C.card := by
      rw [card_extendNonTaut hnt_Fm]; exact min_le_right _ _
    obtain ⟨hext2, hadm2, hinv2, hsetD2, hused2⟩ :=
      updD_admissible (by omega) (by omega) (by omega) F ρ σ₁ E hadm1 hinv1
        ⟨0, hs0⟩ j C hunD1 hnotM (litSetNonTaut_extendNonTaut hnt_Fm) hcardC
        (fun i' hi' => by
          have := congrArg Fin.val hi'; simp only [val_finLevelSucc] at this; omega)
        (fun _ => ⟨⟨m, hm⟩, fun m' hm' l hl => by
          have hmeq : m' = m := isSetITo_unique hm' hm
          subst hmeq
          exact subset_extendNonTaut _ (List.mem_toFinset.2 hl)⟩)
        (fun htop _ => by have := congrArg Fin.val htop; dsimp at this; omega)
    exact ⟨updD σ₁ ⟨0, hs0⟩ j C, fun v b hv => hext2 v b (hext1 v b hv), hadm2, hinv2,
      ⟨C, hsetD2⟩, fun i' hne j' => (hused2 i' hne j').trans (hused1 i' hne j')⟩
  · -- Level `i ≥ 1`: set `V(i - 1, j)` if unset, then set `D(i, j)` to `∅` (if top) or size-`n`.
    let i0 : Fin (s - 1) := ⟨i.val - 1, by omega⟩
    have hi_eq : i = finLevelSucc i0 := Fin.ext (by simp [i0]; omega)
    have hstepV : ∃ σ₁, Extends σ₁ σ ∧ IsAdmissible F (by omega) (by omega) ρ σ₁ ∧
        AdversaryInvariant E σ₁ ∧ isSetV σ₁ i0 j ∧ isUnsetD σ₁ i j ∧
        ∀ i' : Fin s, i' ≠ i → ∀ j' : Fin t, isUsedAt σ₁ i' j' ↔ isUsedAt σ i' j' := by
      rcases hadm.2.2.1 i0 j with hsetV | hunV
      · exact ⟨σ, fun _ _ h => h, hadm, hinv, hsetV, hunD, fun _ _ _ => Iff.rfl⟩
      · have hnotImp : ¬ isVImportant E i0 j := fun h => by
          obtain ⟨k, hk⟩ := hinv.2.2.2.1 i0 j h
          have := (hk k).symm.trans (hunV k); exact nomatch this
        obtain ⟨hneg, k₀, hpos⟩ := exists_good_V_val (by omega) E i0 j hnotImp
        obtain ⟨hext1, hadm1, hinv1, hsetV1, hused1⟩ :=
          updV_admissible (by omega) (by omega) (by omega) F ρ σ E hadm hinv i0 j hunV k₀ hneg hpos
        exact ⟨updV σ i0 j k₀, hext1, hadm1, hinv1, ⟨k₀, hsetV1⟩, hunD,
          fun i' hne => hused1 i' (hi_eq ▸ hne)⟩
    obtain ⟨σ₁, hext1, hadm1, hinv1, hsetV1, hunD1, hused1⟩ := hstepV
    have hs1 : s - 1 < s := by omega
    have ht1 : t - 1 < t := by omega
    by_cases htop : i = ⟨s - 1, hs1⟩ ∧ j = ⟨t - 1, ht1⟩
    · rcases htop with ⟨hi_top, hj_top⟩
      have hcard0 : min (s - 1 - i.val) n ≤ (∅ : Finset (Literal (Fin n))).card := by
        have hv := congrArg Fin.val hi_top; dsimp at hv; rw [hv]; simp
      obtain ⟨hext2, hadm2, hinv2, hsetD2, hused2⟩ :=
        updD_admissible (by omega) (by omega) (by omega) F ρ σ₁ E hadm1 hinv1
          i j ∅ hunD1 hnotM (fun _ h => by simp at h) hcard0
          (fun i' hi' => by
            have hi'eq : i' = i0 := Fin.ext (by
              have := congrArg Fin.val (hi'.symm.trans hi_eq)
              simp only [val_finLevelSucc] at this; omega)
            subst hi'eq
            exact ⟨hsetV1, fun k _ _ => by simp⟩)
          (fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega)
          (fun _ _ => rfl)
      exact ⟨updD σ₁ i j ∅,
        fun v b hv => hext2 v b (hext1 v b hv), hadm2, hinv2, ⟨∅, hsetD2⟩,
        fun i' hne j' => (hused2 i' hne j').trans (hused1 i' hne j')⟩
    · let C := signToLitSet (fun _ : Fin n => false)
      have hcardC : min (s - 1 - i.val) n ≤ C.card := by
        rw [card_signToLitSet]; exact min_le_right _ _
      obtain ⟨hext2, hadm2, hinv2, hsetD2, hused2⟩ :=
        updD_admissible (by omega) (by omega) (by omega) F ρ σ₁ E hadm1 hinv1
          i j C hunD1 hnotM (nonTaut_signToLitSet _) hcardC
          (fun i' hi' => by
            have hi'eq : i' = i0 := Fin.ext (by
              have := congrArg Fin.val (hi'.symm.trans hi_eq)
              simp only [val_finLevelSucc] at this; omega)
            subst hi'eq
            refine ⟨hsetV1, fun _ _ hlt => ?_⟩
            rw [card_signToLitSet] at hlt
            exact absurd hlt (lt_irrefl _))
          (fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega)
          (fun h1 h2 => absurd ⟨h1, h2⟩ htop)
      exact ⟨updD σ₁ i j C, fun v b hv => hext2 v b (hext1 v b hv), hadm2, hinv2, ⟨C, hsetD2⟩,
        fun i' hne j' => (hused2 i' hne j').trans (hused1 i' hne j')⟩

end Papers.lipics_mfcs_2019_37
