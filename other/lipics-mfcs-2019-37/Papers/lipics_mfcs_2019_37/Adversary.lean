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

public import Papers.lipics_mfcs_2019_37.AMRef
public import Papers.lipics_mfcs_2019_37.AdversaryTrim
import Mathlib.Tactic.Linarith

/-!
# Adversary step (Lemma 19) and Resolution lower bounds (Theorems 8, 1, and 2)

Completes the adversary extension step for `L`/`R` blocks, proves Lemma 19, derives a contradiction
against any short resolution refutation of `REF_{s, t}^F ↾ ρ` via Lemmas 17, 18 (repaired), and 19,
and proves Theorem 8 (generalized to `r ≥ 2, t ≥ (max r n)^(3 + ε)`), Theorem 1 (`REF_{s, t}^F`),
and Theorem 2 (Atserias–Müller `REF(F, s̃)`).
-/

public section

namespace Papers.lipics_mfcs_2019_37

open Cslib.Logic.PL

/-! ### Atomic `L` and `R` edge updates -/

private theorem updL_admissible {n r s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    (F : Fin r → Clause (Fin n)) (ρ σ : RefPartialAssign n r s t)
    (E : Clause (RefVar n r s t))
    (hadm : IsAdmissible F hs ht ρ σ) (hinv : AdversaryInvariant E σ)
    (i : Fin (s - 1)) (j j₀ : Fin t) (hunL : isUnsetL σ i j)
    (C C' : Finset (Literal (Fin n))) (k : Fin n)
    (hDp : isSetDTo σ (finLevelSucc i) j C) (hDc : isSetDTo σ (finLevelPred i) j₀ C')
    (hV : isSetVTo σ i j k)
    (hC7 : (k, true) ∈ C')
    (hC8 : ∀ (k' : Fin n) (b : Bool), (k', b) ≠ (k, true) → (k', b) ∈ C' → (k', b) ∈ C)
    (hfresh : ∀ jp : Fin t, ¬ isSetLTo σ i jp j₀ ∧ ¬ isSetRTo σ i jp j₀)
    (hneg : ∀ j' : Fin t, (RefVar.L i j j', false) ∉ E)
    (hpos : (RefVar.L i j j₀, true) ∉ E) :
    let τ := updL σ i j j₀
    Extends τ σ ∧ IsAdmissible F hs ht ρ τ ∧ AdversaryInvariant E τ ∧ isSetLTo τ i j j₀ := by
  let τ := updL σ i j j₀
  have hextστ : Extends τ σ := by
    intro v b hv
    cases v with
    | L i' j' j'' =>
      by_cases h : i' = i ∧ j' = j
      · rcases h with ⟨rfl, rfl⟩; rw [hunL j''] at hv; exact nomatch hv
      · dsimp only [τ]; rw [updL_L_of_ne σ h]; exact hv
    | _ => exact hv
  have hL_iff : ∀ i' j' j'', isSetLTo τ i' j' j'' ↔
      (i' = i ∧ j' = j ∧ j'' = j₀) ∨ (¬ (i' = i ∧ j' = j) ∧ isSetLTo σ i' j' j'') := by
    intro i' j' j''
    by_cases h : i' = i ∧ j' = j
    · rcases h with ⟨rfl, rfl⟩
      constructor
      · intro hset
        have h0 : isSetLTo τ i' j' j₀ := fun x => updL_L_self σ i' j' j₀ x
        exact Or.inl ⟨rfl, rfl, isSetLTo_unique hset h0⟩
      · rintro (⟨_, _, rfl⟩ | ⟨hnot, _⟩)
        · exact fun x => updL_L_self σ i' j' j'' x
        · exact absurd ⟨rfl, rfl⟩ hnot
    · constructor
      · intro hset; exact Or.inr ⟨h, fun x => by simpa [τ, updL_L_of_ne σ h] using hset x⟩
      · rintro (⟨rfl, rfl, _⟩ | ⟨_, hset⟩)
        · exact absurd ⟨rfl, rfl⟩ h
        · exact fun x => by simpa [τ, updL_L_of_ne σ h] using hset x
  have hsetL_ij : isSetLTo τ i j j₀ := fun x => updL_L_self σ i j j₀ x
  obtain ⟨hext, hC1D, hC1V, hC1I, hC1L, hC1R, hC2L, hC2R, hC3V, hC3I,
    hC4a, hC4b, hC5, hC6, hC7L, hC7R, hC8L, hC8R, hC9⟩ := hadm
  refine ⟨hextστ, ?_, ?_, hsetL_ij⟩
  · refine ⟨fun v b hv => hextστ v b (hext v b hv),
      hC1D, hC1V, hC1I,
      fun i' j' => by
        by_cases h : i' = i ∧ j' = j
        · rcases h with ⟨rfl, rfl⟩; exact Or.inl ⟨j₀, hsetL_ij⟩
        · rcases hC1L i' j' with ⟨j'', hj''⟩ | hun
          · exact Or.inl ⟨j'', (hL_iff i' j' j'').2 (Or.inr ⟨h, hj''⟩)⟩
          · exact Or.inr fun j'' => by simpa [τ, updL_L_of_ne σ h] using hun j'',
      hC1R,
      fun i' j' j'' hL => by
        rcases (hL_iff i' j' j'').1 hL with ⟨rfl, rfl, rfl⟩ | ⟨_, hσ⟩
        · exact ⟨⟨C, hDp⟩, ⟨C', hDc⟩⟩
        · exact hC2L i' j' j'' hσ,
      hC2R, hC3V, hC3I, hC4a, hC4b, hC5, hC6,
      fun i' j' j'' k' C₂ hL hk' hC₂ => by
        rcases (hL_iff i' j' j'').1 hL with ⟨rfl, rfl, rfl⟩ | ⟨_, hσ⟩
        · rw [isSetVTo_unique hk' hV, isSetDTo_unique hC₂ hDc]; exact hC7
        · exact hC7L i' j' j'' k' C₂ hσ hk' hC₂,
      hC7R,
      fun i' j' j'' k' C₁ C₂ hL hk' hC₁ hC₂ => by
        rcases (hL_iff i' j' j'').1 hL with ⟨rfl, rfl, rfl⟩ | ⟨_, hσ⟩
        · rw [isSetVTo_unique hk' hV, isSetDTo_unique hC₁ hDp, isSetDTo_unique hC₂ hDc]
          exact hC8
        · exact hC8L i' j' j'' k' C₁ C₂ hσ hk' hC₁ hC₂,
      hC8R,
      fun i' j₁ j₂ j' => ⟨fun h1 h2 => by
          rcases (hL_iff i' j₁ j').1 h1 with ⟨rfl, rfl, rfl⟩ | ⟨_, hσ1⟩
          · rcases (hL_iff i' j₂ j').1 h2 with ⟨_, rfl, _⟩ | ⟨_, hσ2⟩
            · rfl
            · exact absurd hσ2 (hfresh j₂).1
          · rcases (hL_iff i' j₂ j').1 h2 with ⟨rfl, rfl, rfl⟩ | ⟨_, hσ2⟩
            · exact absurd hσ1 (hfresh j₁).1
            · exact (hC9 i' j₁ j₂ j').1 hσ1 hσ2,
        (hC9 i' j₁ j₂ j').2.1,
        fun ⟨h1, h2⟩ => by
          rcases (hL_iff i' j₁ j').1 h1 with ⟨rfl, rfl, rfl⟩ | ⟨_, hσ1⟩
          · exact absurd h2 (hfresh j₂).2
          · exact (hC9 i' j₁ j₂ j').2.2 ⟨hσ1, h2⟩⟩⟩
  · refine ⟨?_, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1,
      fun i' j' h => let ⟨j'', hj''⟩ := hinv.2.2.2.2.1 i' j' h;
        ⟨j'', isSetLTo_of_extends hextστ hj''⟩,
      hinv.2.2.2.2.2⟩
    intro ⟨v, b⟩ hl heq
    cases v with
    | L i' j' j'' =>
      by_cases h : i' = i ∧ j' = j
      · rcases h with ⟨rfl, rfl⟩
        dsimp only [τ] at heq
        rw [updL_L_self] at heq
        cases b
        · exact hneg j'' hl
        · have hj'' : j'' = j₀ := by simpa using heq
          subst hj''; exact hpos hl
      · dsimp only [τ] at heq
        rw [updL_L_of_ne σ h] at heq
        exact hinv.1 _ hl heq
    | _ => exact hinv.1 _ hl heq

private theorem updR_admissible {n r s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    (F : Fin r → Clause (Fin n)) (ρ σ : RefPartialAssign n r s t)
    (E : Clause (RefVar n r s t))
    (hadm : IsAdmissible F hs ht ρ σ) (hinv : AdversaryInvariant E σ)
    (i : Fin (s - 1)) (j j₀ : Fin t) (hunR : isUnsetR σ i j)
    (C C' : Finset (Literal (Fin n))) (k : Fin n)
    (hDp : isSetDTo σ (finLevelSucc i) j C) (hDc : isSetDTo σ (finLevelPred i) j₀ C')
    (hV : isSetVTo σ i j k)
    (hC7 : (k, false) ∈ C')
    (hC8 : ∀ (k' : Fin n) (b : Bool), (k', b) ≠ (k, false) → (k', b) ∈ C' → (k', b) ∈ C)
    (hfresh : ∀ jp : Fin t, ¬ isSetLTo σ i jp j₀ ∧ ¬ isSetRTo σ i jp j₀)
    (hneg : ∀ j' : Fin t, (RefVar.R i j j', false) ∉ E)
    (hpos : (RefVar.R i j j₀, true) ∉ E) :
    let τ := updR σ i j j₀
    Extends τ σ ∧ IsAdmissible F hs ht ρ τ ∧ AdversaryInvariant E τ ∧ isSetRTo τ i j j₀ := by
  let τ := updR σ i j j₀
  have hextστ : Extends τ σ := by
    intro v b hv
    cases v with
    | R i' j' j'' =>
      by_cases h : i' = i ∧ j' = j
      · rcases h with ⟨rfl, rfl⟩; rw [hunR j''] at hv; exact nomatch hv
      · dsimp only [τ]; rw [updR_R_of_ne σ h]; exact hv
    | _ => exact hv
  have hR_iff : ∀ i' j' j'', isSetRTo τ i' j' j'' ↔
      (i' = i ∧ j' = j ∧ j'' = j₀) ∨ (¬ (i' = i ∧ j' = j) ∧ isSetRTo σ i' j' j'') := by
    intro i' j' j''
    by_cases h : i' = i ∧ j' = j
    · rcases h with ⟨rfl, rfl⟩
      constructor
      · intro hset
        have h0 : isSetRTo τ i' j' j₀ := fun x => updR_R_self σ i' j' j₀ x
        exact Or.inl ⟨rfl, rfl, isSetRTo_unique hset h0⟩
      · rintro (⟨_, _, rfl⟩ | ⟨hnot, _⟩)
        · exact fun x => updR_R_self σ i' j' j'' x
        · exact absurd ⟨rfl, rfl⟩ hnot
    · constructor
      · intro hset; exact Or.inr ⟨h, fun x => by simpa [τ, updR_R_of_ne σ h] using hset x⟩
      · rintro (⟨rfl, rfl, _⟩ | ⟨_, hset⟩)
        · exact absurd ⟨rfl, rfl⟩ h
        · exact fun x => by simpa [τ, updR_R_of_ne σ h] using hset x
  have hsetR_ij : isSetRTo τ i j j₀ := fun x => updR_R_self σ i j j₀ x
  obtain ⟨hext, hC1D, hC1V, hC1I, hC1L, hC1R, hC2L, hC2R, hC3V, hC3I,
    hC4a, hC4b, hC5, hC6, hC7L, hC7R, hC8L, hC8R, hC9⟩ := hadm
  refine ⟨hextστ, ?_, ?_, hsetR_ij⟩
  · refine ⟨fun v b hv => hextστ v b (hext v b hv),
      hC1D, hC1V, hC1I, hC1L,
      fun i' j' => by
        by_cases h : i' = i ∧ j' = j
        · rcases h with ⟨rfl, rfl⟩; exact Or.inl ⟨j₀, hsetR_ij⟩
        · rcases hC1R i' j' with ⟨j'', hj''⟩ | hun
          · exact Or.inl ⟨j'', (hR_iff i' j' j'').2 (Or.inr ⟨h, hj''⟩)⟩
          · exact Or.inr fun j'' => by simpa [τ, updR_R_of_ne σ h] using hun j'',
      hC2L,
      fun i' j' j'' hR => by
        rcases (hR_iff i' j' j'').1 hR with ⟨rfl, rfl, rfl⟩ | ⟨_, hσ⟩
        · exact ⟨⟨C, hDp⟩, ⟨C', hDc⟩⟩
        · exact hC2R i' j' j'' hσ,
      hC3V, hC3I, hC4a, hC4b, hC5, hC6, hC7L,
      fun i' j' j'' k' C₂ hR hk' hC₂ => by
        rcases (hR_iff i' j' j'').1 hR with ⟨rfl, rfl, rfl⟩ | ⟨_, hσ⟩
        · rw [isSetVTo_unique hk' hV, isSetDTo_unique hC₂ hDc]; exact hC7
        · exact hC7R i' j' j'' k' C₂ hσ hk' hC₂,
      hC8L,
      fun i' j' j'' k' C₁ C₂ hR hk' hC₁ hC₂ => by
        rcases (hR_iff i' j' j'').1 hR with ⟨rfl, rfl, rfl⟩ | ⟨_, hσ⟩
        · rw [isSetVTo_unique hk' hV, isSetDTo_unique hC₁ hDp, isSetDTo_unique hC₂ hDc]
          exact hC8
        · exact hC8R i' j' j'' k' C₁ C₂ hσ hk' hC₁ hC₂,
      fun i' j₁ j₂ j' => ⟨(hC9 i' j₁ j₂ j').1,
        fun h1 h2 => by
          rcases (hR_iff i' j₁ j').1 h1 with ⟨rfl, rfl, rfl⟩ | ⟨_, hσ1⟩
          · rcases (hR_iff i' j₂ j').1 h2 with ⟨_, rfl, _⟩ | ⟨_, hσ2⟩
            · rfl
            · exact absurd hσ2 (hfresh j₂).2
          · rcases (hR_iff i' j₂ j').1 h2 with ⟨rfl, rfl, rfl⟩ | ⟨_, hσ2⟩
            · exact absurd hσ1 (hfresh j₁).2
            · exact (hC9 i' j₁ j₂ j').2.1 hσ1 hσ2,
        fun ⟨h1, h2⟩ => by
          rcases (hR_iff i' j₂ j').1 h2 with ⟨rfl, rfl, rfl⟩ | ⟨_, hσ2⟩
          · exact absurd h1 (hfresh j₁).1
          · exact (hC9 i' j₁ j₂ j').2.2 ⟨h1, hσ2⟩⟩⟩
  · refine ⟨?_, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1,
      fun i' j' h => let ⟨j'', hj''⟩ := hinv.2.2.2.2.2 i' j' h;
        ⟨j'', isSetRTo_of_extends hextστ hj''⟩⟩
    intro ⟨v, b⟩ hl heq
    cases v with
    | R i' j' j'' =>
      by_cases h : i' = i ∧ j' = j
      · rcases h with ⟨rfl, rfl⟩
        dsimp only [τ] at heq
        rw [updR_R_self] at heq
        cases b
        · exact hneg j'' hl
        · have hj'' : j'' = j₀ := by simpa using heq
          subst hj''; exact hpos hl
      · dsimp only [τ] at heq
        rw [updR_R_of_ne σ h] at heq
        exact hinv.1 _ hl heq
    | _ => exact hinv.1 _ hl heq

/-! ### Child-clause builder and unified `L`/`R` extension -/

private theorem build_child_clause {n s : ℕ} (i : Fin (s - 1))
    {C : Finset (Literal (Fin n))} (hnt : LitSetNonTaut C)
    (hcard : min (s - 1 - (finLevelSucc i).val) n ≤ C.card)
    (k : Fin n) (hkpiv : C.card < n → (k, true) ∉ C ∧ (k, false) ∉ C)
    (bSide : Bool) :
    ∃ C' : Finset (Literal (Fin n)),
      LitSetNonTaut C' ∧
      min (s - 1 - (finLevelPred i).val) n ≤ C'.card ∧
      (k, bSide) ∈ C' ∧
      ∀ (k' : Fin n) (b : Bool), (k', b) ≠ (k, bSide) → (k', b) ∈ C' → (k', b) ∈ C := by
  have hle_n : C.card ≤ n := by
    have hinj : Function.Injective (fun x : {l : Literal (Fin n) // l ∈ C} => x.1.1) := by
      rintro ⟨⟨k₁, b₁⟩, h₁⟩ ⟨⟨k₂, b₂⟩, h₂⟩ heq
      dsimp only at heq; subst heq
      apply Subtype.ext
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd ⟨h₂, h₁⟩ (hnt k₁)
      · exact absurd ⟨h₁, h₂⟩ (hnt k₁)
      · rfl
    have := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_coe, Fintype.card_fin] using this
  by_cases hlt : C.card < n
  · obtain ⟨hnt_t, hnt_f⟩ := hkpiv hlt
    refine ⟨insert (k, bSide) C, ?_, ?_, Finset.mem_insert_self _ _, ?_⟩
    · intro k' ⟨ht', hf'⟩
      rcases Finset.mem_insert.1 ht' with h1 | h1 <;>
      rcases Finset.mem_insert.1 hf' with h2 | h2
      · have := (Prod.mk.inj (h1.trans h2.symm)).2; exact Bool.noConfusion this
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact hnt_f h2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact hnt_t h1
      · exact hnt k' ⟨h1, h2⟩
    · have hnm : (k, bSide) ∉ C := by cases bSide <;> assumption
      rw [Finset.card_insert_of_notMem hnm]
      simp only [val_finLevelSucc, val_finLevelPred] at hcard ⊢
      omega
    · intro k' b hne hm
      rcases Finset.mem_insert.1 hm with h1 | h1
      · exact absurd h1 hne
      · exact h1
  · have heq_n : C.card = n := le_antisymm hle_n (Nat.le_of_not_lt hlt)
    let C' := insert (k, bSide) (C.erase (k, !bSide))
    refine ⟨C', ?_, ?_, Finset.mem_insert_self _ _, ?_⟩
    · intro k' ⟨ht', hf'⟩
      rcases Finset.mem_insert.1 ht' with h1 | h1 <;>
      rcases Finset.mem_insert.1 hf' with h2 | h2
      · have := (Prod.mk.inj (h1.trans h2.symm)).2; exact Bool.noConfusion this
      · obtain ⟨rfl, hb⟩ := Prod.mk.inj h1
        have hne_er := (Finset.mem_erase.1 h2).1
        rw [← hb] at hne_er; exact hne_er rfl
      · obtain ⟨rfl, hb⟩ := Prod.mk.inj h2
        have hne_er := (Finset.mem_erase.1 h1).1
        rw [← hb] at hne_er; exact hne_er rfl
      · exact hnt k' ⟨(Finset.mem_erase.1 h1).2, (Finset.mem_erase.1 h2).2⟩
    · have hC'_card : C'.card = n := by
        by_cases hm : (k, bSide) ∈ C
        · have hnot : (k, !bSide) ∉ C := by
            cases bSide
            · exact fun h => hnt k ⟨h, hm⟩
            · exact fun h => hnt k ⟨hm, h⟩
          have heq : C' = C := by
            dsimp only [C']
            rw [Finset.erase_eq_of_notMem hnot, Finset.insert_eq_of_mem hm]
          rw [heq, heq_n]
        · have hmem_neg : (k, !bSide) ∈ C := by
            rcases exists_bool_mem_of_litSetNonTaut_card hnt heq_n k with ht' | hf'
            · cases bSide
              · exact ht'
              · exact absurd ht' hm
            · cases bSide
              · exact absurd hf' hm
              · exact hf'
          have hnm : (k, bSide) ∉ C.erase (k, !bSide) := fun h => hm (Finset.mem_erase.1 h).2
          have hpos : 1 ≤ C.card := Finset.card_pos.2 ⟨_, hmem_neg⟩
          dsimp only [C']
          rw [Finset.card_insert_of_notMem hnm, Finset.card_erase_of_mem hmem_neg]
          omega
      rw [hC'_card]; exact min_le_right _ _
    · intro k' b hne hm
      rcases Finset.mem_insert.1 hm with h1 | h1
      · exact absurd h1 hne
      · exact (Finset.mem_erase.1 h1).2

private theorem exists_free_index {t : ℕ} (F1 F2 F3 : Finset (Fin t))
    (h1 : (F1.card : ℝ) < (t : ℝ) / 2)
    (h2 : (F2.card : ℝ) < (t : ℝ) / 4)
    (h3 : (F3.card : ℝ) ≤ (t : ℝ) / 4) :
    ∃ j₀ : Fin t, j₀ ∉ F1 ∧ j₀ ∉ F2 ∧ j₀ ∉ F3 := by
  have hlt_r : ((F1 ∪ (F2 ∪ F3)).card : ℝ) < (t : ℝ) := by
    have hu1 := Finset.card_union_le F1 (F2 ∪ F3)
    have hu2 := Finset.card_union_le F2 F3
    have hnat : (F1 ∪ (F2 ∪ F3)).card ≤ F1.card + F2.card + F3.card := by omega
    have hr : ((F1 ∪ (F2 ∪ F3)).card : ℝ) ≤ (F1.card : ℝ) + (F2.card : ℝ) + (F3.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hlt : (F1 ∪ (F2 ∪ F3)).card < t := by exact_mod_cast hlt_r
  have hne : F1 ∪ (F2 ∪ F3) ≠ Finset.univ := fun heq => by
    rw [heq, Finset.card_univ, Fintype.card_fin] at hlt; exact lt_irrefl _ hlt
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, hne⟩)
  exact ⟨j₀, fun h => hj₀ (Finset.mem_union_left _ h),
    fun h => hj₀ (Finset.mem_union_right _ (Finset.mem_union_left _ h)),
    fun h => hj₀ (Finset.mem_union_right _ (Finset.mem_union_right _ h))⟩

private theorem card_le_n_of_litSetNonTaut {n : ℕ} {C : Finset (Literal (Fin n))}
    (hnt : LitSetNonTaut C) : C.card ≤ n := by
  have hinj : Function.Injective (fun x : {l : Literal (Fin n) // l ∈ C} => x.1.1) := by
    rintro ⟨⟨k₁, b₁⟩, h₁⟩ ⟨⟨k₂, b₂⟩, h₂⟩ heq
    dsimp only at heq; subst heq
    apply Subtype.ext
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd ⟨h₂, h₁⟩ (hnt k₁)
    · exact absurd ⟨h₁, h₂⟩ (hnt k₁)
    · rfl
  have := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_coe, Fintype.card_fin] using this

/-- Extending an admissible `σ` on an unset `L(i, j)` (`side = false`) or `R(i, j)` (`side = true`)
block, assuming `usedAtLevel σ (finLevelPred i)` has size `< t / 4` and `GoodClauseLemma15 w E`. -/
private theorem extend_unset_LR {n r s t : ℕ} {w : ℝ}
    (hs : n + 1 ≤ s) (ht : 2 ≤ t) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (F : Fin r → Clause (Fin n)) (hunsat : ¬ (cnfOfFamily F).Satisfiable)
    (hntF : ∀ m : Fin r, Clause.IsNonTaut (F m))
    (ρ σ : RefPartialAssign n r s t) (E : Clause (RefVar n r s t))
    (hGE : RestrictionSample.GoodClauseLemma15 w E)
    (hadm : IsAdmissible F (by omega) (by omega) ρ σ) (hinv : AdversaryInvariant E σ)
    (i : Fin (s - 1)) (j : Fin t) (side : Bool)
    (hused_lt : ((usedAtLevel σ (finLevelPred i)).card : ℝ) < (t : ℝ) / 4) :
    ∃ τ : RefPartialAssign n r s t,
      Extends τ σ ∧ IsAdmissible F (by omega) (by omega) ρ τ ∧ AdversaryInvariant E τ ∧
      (if side then isSetR τ i j else isSetL τ i j) := by
  classical
  have hne_lev : finLevelPred i ≠ finLevelSucc i := by
    intro h; have := congrArg Fin.val h
    simp only [val_finLevelPred, val_finLevelSucc] at this; omega
  -- Step 1: Ensure `D(finLevelSucc i, j)` is set without altering `usedAtLevel` on `i`.
  have hstepD : ∃ σ₁, Extends σ₁ σ ∧ IsAdmissible F (by omega) (by omega) ρ σ₁ ∧
      AdversaryInvariant E σ₁ ∧ isSetD σ₁ (finLevelSucc i) j ∧
      ((usedAtLevel σ₁ (finLevelPred i)).card : ℝ) < (t : ℝ) / 4 := by
    rcases hadm.2.1 (finLevelSucc i) j with hsetD | hunD
    · exact ⟨σ, fun _ _ h => h, hadm, hinv, hsetD, hused_lt⟩
    · obtain ⟨σ₁, hext1, hadm1, hinv1, hsetD1, hused1⟩ :=
        extend_unset_D (by omega) ht hn hr F hntF ρ σ E hadm hinv (finLevelSucc i) j hunD
      have hcard_eq : usedAtLevel σ₁ (finLevelPred i) = usedAtLevel σ (finLevelPred i) := by
        ext j'; simp only [mem_usedAtLevel_iff]
        exact hused1 (finLevelPred i) hne_lev j'
      exact ⟨σ₁, hext1, hadm1, hinv1, hsetD1, hcard_eq ▸ hused_lt⟩
  obtain ⟨σ₁, hext1, hadm1, hinv1, ⟨C, hDp⟩, hused1_lt⟩ := hstepD
  -- If `L(i, j)` (resp. `R(i, j)`) is already set in `σ₁`, we are already done!
  have hcheck_LR : (if side then isSetR σ₁ i j else isSetL σ₁ i j) ∨
      (if side then isUnsetR σ₁ i j else isUnsetL σ₁ i j) := by
    cases side
    · exact hadm1.2.2.2.2.1 i j
    · exact hadm1.2.2.2.2.2.1 i j
  rcases hcheck_LR with hdone | hunLR
  · exact ⟨σ₁, hext1, hadm1, hinv1, hdone⟩
  -- Otherwise `L`/`R` is unset in `σ₁`, hence `(i, j)` is NOT `L`/`R`-important in `E`.
  let varOf (j' : Fin t) : RefVar n r s t := if side then RefVar.R i j j' else RefVar.L i j j'
  have hnegLR : ∀ j' : Fin t, (varOf j', false) ∉ E := by
    intro j' hm
    cases side with
    | false =>
      obtain ⟨j₀, hj₀⟩ := hinv1.2.2.2.2.1 i j (Or.inl ⟨j', hm⟩)
      have := (hj₀ j₀).symm.trans (hunLR j₀); exact nomatch this
    | true =>
      obtain ⟨j₀, hj₀⟩ := hinv1.2.2.2.2.2 i j (Or.inl ⟨j', hm⟩)
      have := (hj₀ j₀).symm.trans (hunLR j₀); exact nomatch this
  let F_LR : Finset (Fin t) := Finset.univ.filter fun j' => (varOf j', true) ∈ E
  have hFLR_lt : (F_LR.card : ℝ) < (t : ℝ) / 2 := by
    by_contra hge; push Not at hge
    cases side with
    | false =>
      obtain ⟨j₀, hj₀⟩ := hinv1.2.2.2.2.1 i j (Or.inr hge)
      have := (hj₀ j₀).symm.trans (hunLR j₀); exact nomatch this
    | true =>
      obtain ⟨j₀, hj₀⟩ := hinv1.2.2.2.2.2 i j (Or.inr hge)
      have := (hj₀ j₀).symm.trans (hunLR j₀); exact nomatch this
  -- Extract pivot `k` for `(i, j)` and build the child clause `C'`:
  obtain ⟨k, hV⟩ := hadm1.2.2.2.2.2.2.2.2.1 i j ⟨C, hDp⟩
  obtain ⟨hntC, hcardC⟩ := hadm1.2.2.2.2.2.2.2.2.2.2.1 (finLevelSucc i) j C hDp
  have hkpiv : C.card < n → (k, true) ∉ C ∧ (k, false) ∉ C :=
    fun hlt => hadm1.2.2.2.2.2.2.2.2.2.2.2.1 i j C k hDp hlt hV
  obtain ⟨C', hntC', hcardC', hC7', hC8'⟩ :=
    build_child_clause i hntC hcardC k hkpiv (!side)
  -- Helper: from `j₀ ∉ usedAtLevel σ₁ (finLevelPred i)`, extract unsetness + freshness:
  have hun_of_unused : ∀ j₀ : Fin t, j₀ ∉ usedAtLevel σ₁ (finLevelPred i) →
      isUnsetD σ₁ (finLevelPred i) j₀ ∧ ¬ isDMentioned E (finLevelPred i) j₀ ∧
      (∀ jp : Fin t, ¬ isSetLTo σ₁ i jp j₀ ∧ ¬ isSetRTo σ₁ i jp j₀) := by
    intro j₀ hj₀
    have hnu : ¬ isUsedAt σ₁ (finLevelPred i) j₀ := fun h =>
      hj₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hunD' : isUnsetD σ₁ (finLevelPred i) j₀ := by
      rcases hadm1.2.1 (finLevelPred i) j₀ with hset | hun
      · exact absurd (Or.inl hset) hnu
      · exact hun
    have hnotM : ¬ isDMentioned E (finLevelPred i) j₀ := fun hm =>
      hnu (Or.inl (hinv1.2.1 (finLevelPred i) j₀ hm))
    have hfr : ∀ jp : Fin t, ¬ isSetLTo σ₁ i jp j₀ ∧ ¬ isSetRTo σ₁ i jp j₀ := fun jp =>
      ⟨fun hL => hnu (Or.inr (Or.inr (Or.inr ⟨i, jp, rfl, Or.inl hL⟩))),
       fun hR => hnu (Or.inr (Or.inr (Or.inr ⟨i, jp, rfl, Or.inr hR⟩)))⟩
    exact ⟨hunD', hnotM, hfr⟩
  -- Helper: finish once we have `σ₃` extending `σ₁` with `D(finLevelPred i, j₀) = C'`, `j₀ ∉ F_LR`,
  -- and unchanged `L`/`R` on level `i`:
  have hfinish : ∀ (σ₃ : RefPartialAssign n r s t) (j₀ : Fin t),
      Extends σ₃ σ₁ → IsAdmissible F (by omega) (by omega) ρ σ₃ → AdversaryInvariant E σ₃ →
      isSetDTo σ₃ (finLevelPred i) j₀ C' →
      (if side then isUnsetR σ₃ i j else isUnsetL σ₃ i j) →
      (∀ jp : Fin t, ¬ isSetLTo σ₃ i jp j₀ ∧ ¬ isSetRTo σ₃ i jp j₀) →
      j₀ ∉ F_LR →
      ∃ τ : RefPartialAssign n r s t,
        Extends τ σ ∧ IsAdmissible F (by omega) (by omega) ρ τ ∧ AdversaryInvariant E τ ∧
        (if side then isSetR τ i j else isSetL τ i j) := by
    intro σ₃ j₀ hext3 hadm3 hinv3 hDc hunLR3 hfr3 hj₀FLR
    have hposLR : (varOf j₀, true) ∉ E := fun h =>
      hj₀FLR (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hDp3 : isSetDTo σ₃ (finLevelSucc i) j C := isSetDTo_of_extends hext3 hDp
    have hV3 : isSetVTo σ₃ i j k := isSetVTo_of_extends hext3 hV
    cases side with
    | false =>
      obtain ⟨hext4, hadm4, hinv4, hsetL4⟩ :=
        updL_admissible (by omega) (by omega) F ρ σ₃ E hadm3 hinv3 i j j₀ hunLR3 C C' k
          hDp3 hDc hV3 hC7' hC8' hfr3 hnegLR hposLR
      exact ⟨updL σ₃ i j j₀, fun v b hv => hext4 v b (hext3 v b (hext1 v b hv)),
        hadm4, hinv4, ⟨j₀, hsetL4⟩⟩
    | true =>
      obtain ⟨hext4, hadm4, hinv4, hsetR4⟩ :=
        updR_admissible (by omega) (by omega) F ρ σ₃ E hadm3 hinv3 i j j₀ hunLR3 C C' k
          hDp3 hDc hV3 hC7' hC8' hfr3 hnegLR hposLR
      exact ⟨updR σ₃ i j j₀, fun v b hv => hext4 v b (hext3 v b (hext1 v b hv)),
        hadm4, hinv4, ⟨j₀, hsetR4⟩⟩
  -- Step 2: Case split on `i.val = 0` (child on level 0) vs `0 < i.val` (child on level ≥ 1).
  by_cases hi0 : i.val = 0
  · -- Child is on level `0`, so `C'.card = n` (`s - 1 ≥ n`), pick `m₀` with `F m₀ ⊆ C'`.
    have hpred0 : finLevelPred i = ⟨0, by omega⟩ := Fin.ext (by simp [hi0])
    have hC'_card : C'.card = n := by
      have hge : n ≤ C'.card := by
        have hmin : min (s - 1 - (finLevelPred i).val) n = n := by
          simp only [val_finLevelPred, hi0, Nat.sub_zero]; exact min_eq_right (by omega)
        rwa [hmin] at hcardC'
      exact le_antisymm (card_le_n_of_litSetNonTaut hntC') hge
    obtain ⟨m₀, hm₀⟩ := exists_clause_subset_of_unsat F hunsat hntC' hC'_card
    let F_I : Finset (Fin t) := Finset.univ.filter fun j' => (RefVar.I j' m₀, true) ∈ E
    have hFI_le : (F_I.card : ℝ) ≤ (t : ℝ) / 4 := hGE.2.2.2.2.2.1 m₀
    obtain ⟨j₀, hj₀FLR, hj₀used, hj₀FI⟩ := exists_free_index F_LR (usedAtLevel σ₁ (finLevelPred i))
      F_I hFLR_lt hused1_lt hFI_le
    obtain ⟨hunD', hnotM, hfr⟩ := hun_of_unused j₀ hj₀used
    have hnu : ¬ isUsedAt σ₁ (finLevelPred i) j₀ := fun h =>
      hj₀used (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hunI : isUnsetI σ₁ j₀ := by
      rcases hadm1.2.2.2.1 j₀ with hset | hun
      · exact absurd (Or.inr (Or.inl ⟨by simp [hi0], hset⟩)) hnu
      · exact hun
    have hnegI : ∀ m : Fin r, (RefVar.I j₀ m, false) ∉ E := fun m hm =>
      hnu (Or.inr (Or.inl ⟨by simp [hi0], hinv1.2.2.1 j₀ (Or.inl ⟨m, hm⟩)⟩))
    have hposI : (RefVar.I j₀ m₀, true) ∉ E := fun h =>
      hj₀FI (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨hext2, hadm2, hinv2, hsetI2, _⟩ :=
      updI_admissible (by omega) (by omega) (by omega) F ρ σ₁ E hadm1 hinv1 j₀ hunI m₀ hnegI hposI
    let σ₂ := updI σ₁ j₀ m₀
    have hcard_pred : min (s - 1 - (finLevelPred i).val) n ≤ C'.card := hcardC'
    obtain ⟨hext3, hadm3, hinv3, hsetD3, _⟩ :=
      updD_admissible (by omega) (by omega) (by omega) F ρ σ₂ E hadm2 hinv2
        (finLevelPred i) j₀ C' hunD' hnotM hntC' hcard_pred
        (fun i' hi' => by
          have := congrArg Fin.val hi'; simp only [val_finLevelPred, val_finLevelSucc] at this
          omega)
        (fun _ => ⟨⟨m₀, hsetI2⟩, fun m' hm' => by
          rw [isSetITo_unique hm' hsetI2]; exact hm₀⟩)
        (fun htop _ => by
          have := congrArg Fin.val htop; simp only [val_finLevelPred] at this; omega)
    exact hfinish (updD σ₂ (finLevelPred i) j₀ C') j₀
      (fun v b hv => hext3 v b (hext2 v b hv)) hadm3 hinv3 hsetD3 hunLR hfr hj₀FLR
  · -- Child is on level `i.val ≥ 1`: `i' := ⟨i.val - 1, _⟩`, `finLevelSucc i' = finLevelPred i`.
    let i' : Fin (s - 1) := ⟨i.val - 1, by omega⟩
    have hi'_eq : finLevelSucc i' = finLevelPred i := Fin.ext (by simp [i']; omega)
    -- Pick `(j₀, k₁)` depending on whether `C'.card < n`:
    have hpick : ∃ (j₀ : Fin t) (k₁ : Fin n),
        j₀ ∉ F_LR ∧ j₀ ∉ usedAtLevel σ₁ (finLevelPred i) ∧
        (RefVar.V i' j₀ k₁, true) ∉ E ∧
        (C'.card < n → (k₁, true) ∉ C' ∧ (k₁, false) ∉ C') := by
      by_cases hltC' : C'.card < n
      · obtain ⟨k₁, hk1_t, hk1_f⟩ := exists_unused_var hltC'
        have hrange1 : s - n ≤ i'.val + 1 := by
          simp only [val_finLevelPred] at hcardC'
          have : s - 1 - i.val < n := by omega
          dsimp only [i']; omega
        have hrange2 : i'.val + 1 ≤ s - 2 := by dsimp only [i']; omega
        let F_V : Finset (Fin t) := Finset.univ.filter fun j' => (RefVar.V i' j' k₁, true) ∈ E
        have hFV_le : (F_V.card : ℝ) ≤ (t : ℝ) / 4 := hGE.2.2.2.2.2.2 i' k₁ hrange1 hrange2
        obtain ⟨j₀, hj₀FLR, hj₀used, hj₀FV⟩ := exists_free_index F_LR
          (usedAtLevel σ₁ (finLevelPred i)) F_V hFLR_lt hused1_lt hFV_le
        exact ⟨j₀, k₁, hj₀FLR, hj₀used,
          fun h => hj₀FV (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩),
          fun _ => ⟨hk1_t, hk1_f⟩⟩
      · obtain ⟨j₀, hj₀FLR, hj₀used, _⟩ := exists_free_index F_LR
          (usedAtLevel σ₁ (finLevelPred i)) ∅ hFLR_lt hused1_lt
          (by simp only [Finset.card_empty, Nat.cast_zero]; exact div_nonneg (Nat.cast_nonneg _)
                (by norm_num))
        have hnu : ¬ isUsedAt σ₁ (finLevelPred i) j₀ := fun h =>
          hj₀used (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        have hnotVimp : ¬ isVImportant E i' j₀ := fun hm =>
          hnu (Or.inr (Or.inr (Or.inl ⟨i', hi'_eq.symm, Or.inl (hinv1.2.2.2.1 i' j₀ hm)⟩)))
        obtain ⟨_, k₁, hk1_pos⟩ := exists_good_V_val (by omega) E i' j₀ hnotVimp
        exact ⟨j₀, k₁, hj₀FLR, hj₀used, hk1_pos, fun hlt => absurd hlt hltC'⟩
    obtain ⟨j₀, k₁, hj₀FLR, hj₀used, hposV, hk1_unused⟩ := hpick
    obtain ⟨hunD', hnotM, hfr⟩ := hun_of_unused j₀ hj₀used
    have hnu : ¬ isUsedAt σ₁ (finLevelPred i) j₀ := fun h =>
      hj₀used (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hunV : isUnsetV σ₁ i' j₀ := by
      rcases hadm1.2.2.1 i' j₀ with hset | hun
      · exact absurd (Or.inr (Or.inr (Or.inl ⟨i', hi'_eq.symm, Or.inl hset⟩))) hnu
      · exact hun
    have hnegV : ∀ k' : Fin n, (RefVar.V i' j₀ k', false) ∉ E := fun k' hm =>
      hnu (Or.inr (Or.inr (Or.inl ⟨i', hi'_eq.symm,
        Or.inl (hinv1.2.2.2.1 i' j₀ (Or.inl ⟨k', hm⟩))⟩)))
    obtain ⟨hext2, hadm2, hinv2, hsetV2, _⟩ :=
      updV_admissible (by omega) (by omega) (by omega) F ρ σ₁ E hadm1 hinv1
        i' j₀ hunV k₁ hnegV hposV
    let σ₂ := updV σ₁ i' j₀ k₁
    obtain ⟨hext3, hadm3, hinv3, hsetD3, _⟩ :=
      updD_admissible (by omega) (by omega) (by omega) F ρ σ₂ E hadm2 hinv2
        (finLevelPred i) j₀ C' hunD' hnotM hntC' hcardC'
        (fun i'' hi'' => by
          have hi''eq : i'' = i' := Fin.ext (by
            have := congrArg Fin.val (hi''.symm.trans hi'_eq.symm)
            simp only [val_finLevelSucc] at this; omega)
          subst hi''eq
          exact ⟨⟨k₁, hsetV2⟩, fun k' hk' hlt => by
            rw [isSetVTo_unique hk' hsetV2]; exact hk1_unused hlt⟩)
        (fun h0 => by have := congrArg Fin.val h0; simp only [val_finLevelPred] at this; omega)
        (fun htop _ => by
          have := congrArg Fin.val htop; simp only [val_finLevelPred] at this; omega)
    exact hfinish (updD σ₂ (finLevelPred i) j₀ C') j₀
      (fun v b hv => hext3 v b (hext2 v b hv)) hadm3 hinv3 hsetD3 hunLR hfr hj₀FLR

/-! ### Lemma 19: the adversary step -/

/-- **Lemma 19**: Suppose `E = E₀.resolvent E₁ v` satisfies `GoodClauseLemma15 w E` under a sample
`ω` satisfying `GoodLemma11 M` and `10 p t + 4 w < t / 4`, and `σ` is an admissible assignment
satisfying `AdversaryInvariant E σ`. Then there exists an admissible assignment `τ` satisfying
`AdversaryInvariant E₀ τ` or `AdversaryInvariant E₁ τ`. -/
theorem lemma19_adversary_step {n r s t : ℕ} {p w : ℝ}
    (hs : n + 1 ≤ s) (ht : 2 ≤ t) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (F : Fin r → Clause (Fin n)) (hunsat : ¬ (cnfOfFamily F).Satisfiable)
    (hntF : ∀ m : Fin r, Clause.IsNonTaut (F m))
    (M : ℕ) (hM : 2 * M ≤ t) (hM_le : (M : ℝ) ≤ 2 * p * (t : ℝ))
    (h18 : 10 * p * (t : ℝ) + 4 * w < (t : ℝ) / 4)
    (ω : RestrictionSample n r s t) (h11 : ω.GoodLemma11 M)
    {E₀ E₁ : Clause (RefVar n r s t)} {v : RefVar n r s t}
    (hGE : RestrictionSample.GoodClauseLemma15 w (E₀.resolvent E₁ v))
    (σ : RefPartialAssign n r s t)
    (hadm : IsAdmissible F (by omega) (by omega) (ω.toPartialAssign (by omega) M hM) σ)
    (hinv : AdversaryInvariant (E₀.resolvent E₁ v) σ) :
    ∃ τ : RefPartialAssign n r s t,
      IsAdmissible F (by omega) (by omega) (ω.toPartialAssign (by omega) M hM) τ ∧
      (AdversaryInvariant E₀ τ ∨ AdversaryInvariant E₁ τ) := by
  let ρ := ω.toPartialAssign (by omega) M hM
  let E := E₀.resolvent E₁ v
  -- Step 1: Trim `σ` to `σ'` with `< t / 4` used indices on every level.
  obtain ⟨σ', hadm', hinv', hused'⟩ :=
    exists_trimmed_admissible (by omega) ht hn hr F M hM hM_le h18 ω h11 E hGE σ hadm hinv
  -- Step 2: Extend `σ'` to an admissible `τ` satisfying `AdversaryInvariant E τ` and setting `v`.
  have hstep : ∃ τ : RefPartialAssign n r s t,
      IsAdmissible F (by omega) (by omega) ρ τ ∧ AdversaryInvariant E τ ∧
      ∃ b₀ : Bool, τ v = some b₀ := by
    cases hσ'v : σ' v with
    | some b₀ => exact ⟨σ', hadm', hinv', b₀, hσ'v⟩
    | none =>
      cases hv : v with
      | D i j k b =>
        have hunD : isUnsetD σ' i j := by
          rcases hadm'.2.1 i j with ⟨C, hC⟩ | hun
          · exfalso; rw [hv] at hσ'v; rw [hC k b] at hσ'v; exact nomatch hσ'v
          · exact hun
        obtain ⟨τ, _, hadmτ, hinvτ, ⟨C, hC⟩, _⟩ :=
          extend_unset_D (by omega) ht hn (by omega) F hntF ρ σ' E hadm' hinv' i j hunD
        exact ⟨τ, hadmτ, hinvτ, decide ((k, b) ∈ C), hC k b⟩
      | V i j k =>
        have hunV : isUnsetV σ' i j := by
          rcases hadm'.2.2.1 i j with ⟨k₀, hk₀⟩ | hun
          · exfalso; rw [hv] at hσ'v; rw [hk₀ k] at hσ'v; exact nomatch hσ'v
          · exact hun
        have hnotImp : ¬ isVImportant E i j := fun h => by
          obtain ⟨k₀, hk₀⟩ := hinv'.2.2.2.1 i j h
          have := (hk₀ k₀).symm.trans (hunV k₀); exact nomatch this
        obtain ⟨hneg, k₀, hpos⟩ := exists_good_V_val (by omega) E i j hnotImp
        obtain ⟨_, hadmτ, hinvτ, hsetV, _⟩ :=
          updV_admissible (by omega) (by omega) (by omega) F ρ σ' E hadm' hinv'
            i j hunV k₀ hneg hpos
        exact ⟨updV σ' i j k₀, hadmτ, hinvτ, decide (k = k₀), hsetV k⟩
      | I j m =>
        have hunI : isUnsetI σ' j := by
          rcases hadm'.2.2.2.1 j with ⟨m₀, hm₀⟩ | hun
          · exfalso; rw [hv] at hσ'v; rw [hm₀ m] at hσ'v; exact nomatch hσ'v
          · exact hun
        have hnotImp : ¬ isIImportant E j := fun h => by
          obtain ⟨m₀, hm₀⟩ := hinv'.2.2.1 j h
          have := (hm₀ m₀).symm.trans (hunI m₀); exact nomatch this
        obtain ⟨hneg, m₀, hpos⟩ := exists_good_I_val (by omega) E j hnotImp
        obtain ⟨_, hadmτ, hinvτ, hsetI, _⟩ :=
          updI_admissible (by omega) (by omega) (by omega) F ρ σ' E hadm' hinv' j hunI m₀ hneg hpos
        exact ⟨updI σ' j m₀, hadmτ, hinvτ, decide (m = m₀), hsetI m⟩
      | L i j j' =>
        obtain ⟨τ, _, hadmτ, hinvτ, ⟨j₀, hj₀⟩⟩ :=
          extend_unset_LR hs ht hn (by omega) F hunsat hntF ρ σ' E hGE hadm' hinv' i j false
            (hused' (finLevelPred i))
        exact ⟨τ, hadmτ, hinvτ, decide (j' = j₀), hj₀ j'⟩
      | R i j j' =>
        obtain ⟨τ, _, hadmτ, hinvτ, ⟨j₀, hj₀⟩⟩ :=
          extend_unset_LR hs ht hn (by omega) F hunsat hntF ρ σ' E hGE hadm' hinv' i j true
            (hused' (finLevelPred i))
        exact ⟨τ, hadmτ, hinvτ, decide (j' = j₀), hj₀ j'⟩
  -- Step 3: Pick `E₀` (if `τ v = some false`) or `E₁` (if `τ v = some true`) and check invariant.
  obtain ⟨τ, hadmτ, hinvτ, b₀, hτv⟩ := hstep
  have hlift : ∀ (E' : Clause (RefVar n r s t)) (bPiv : Bool),
      (∀ l ∈ E', l ∈ E ∨ l = (v, bPiv)) → τ v = some (!bPiv) → AdversaryInvariant E' τ := by
    intro E' bPiv hsub hτpiv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l hl heq
      rcases hsub l hl with hE | rfl
      · exact hinvτ.1 l hE heq
      · rw [hτpiv] at heq; cases bPiv <;> exact nomatch heq
    · intro i j ⟨k, b, pol, hl⟩
      rcases hsub _ hl with hE | hEq
      · exact hinvτ.2.1 i j ⟨k, b, pol, hE⟩
      · have hv_eq : v = RefVar.D i j k b := (Prod.mk.inj hEq).1.symm
        rcases hadmτ.2.1 i j with hset | hun
        · exact hset
        · exfalso; rw [hv_eq, hun k b] at hτpiv; exact nomatch hτpiv
    · intro j himp
      by_cases hEimp : isIImportant E j
      · exact hinvτ.2.2.1 j hEimp
      · -- Only possible if `v = RefVar.I j m` for some `m`!
        have hvI : ∃ m : Fin r, v = RefVar.I j m := by
          rcases himp with ⟨m, hm⟩ | hcard
          · rcases hsub _ hm with hE | hEq
            · exact absurd (Or.inl ⟨m, hE⟩) hEimp
            · exact ⟨m, (Prod.mk.inj hEq).1.symm⟩
          · by_contra hno
            have hle : (Finset.univ.filter fun m : Fin r => (RefVar.I j m, true) ∈ E').card ≤
                (Finset.univ.filter fun m : Fin r => (RefVar.I j m, true) ∈ E).card := by
              refine Finset.card_le_card fun m hm => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
              rcases hsub _ hm with hE | hEq
              · exact hE
              · exact absurd ⟨m, (Prod.mk.inj hEq).1.symm⟩ hno
            exact hEimp (Or.inr (hcard.trans (by exact_mod_cast hle)))
        obtain ⟨m, hvm⟩ := hvI
        rcases hadmτ.2.2.2.1 j with hset | hun
        · exact hset
        · exfalso; rw [hvm, hun m] at hτpiv; exact nomatch hτpiv
    · intro i j himp
      by_cases hEimp : isVImportant E i j
      · exact hinvτ.2.2.2.1 i j hEimp
      · have hvV : ∃ k : Fin n, v = RefVar.V i j k := by
          rcases himp with ⟨k, hk⟩ | hcard
          · rcases hsub _ hk with hE | hEq
            · exact absurd (Or.inl ⟨k, hE⟩) hEimp
            · exact ⟨k, (Prod.mk.inj hEq).1.symm⟩
          · by_contra hno
            have hle : (Finset.univ.filter fun k : Fin n => (RefVar.V i j k, true) ∈ E').card ≤
                (Finset.univ.filter fun k : Fin n => (RefVar.V i j k, true) ∈ E).card := by
              refine Finset.card_le_card fun k hk => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              rcases hsub _ hk with hE | hEq
              · exact hE
              · exact absurd ⟨k, (Prod.mk.inj hEq).1.symm⟩ hno
            exact hEimp (Or.inr (hcard.trans (by exact_mod_cast hle)))
        obtain ⟨k, hvk⟩ := hvV
        rcases hadmτ.2.2.1 i j with hset | hun
        · exact hset
        · exfalso; rw [hvk, hun k] at hτpiv; exact nomatch hτpiv
    · intro i j himp
      by_cases hEimp : isLImportant E i j
      · exact hinvτ.2.2.2.2.1 i j hEimp
      · have hvL : ∃ j' : Fin t, v = RefVar.L i j j' := by
          rcases himp with ⟨j', hj'⟩ | hcard
          · rcases hsub _ hj' with hE | hEq
            · exact absurd (Or.inl ⟨j', hE⟩) hEimp
            · exact ⟨j', (Prod.mk.inj hEq).1.symm⟩
          · by_contra hno
            have hle : (Finset.univ.filter fun j' : Fin t => (RefVar.L i j j', true) ∈ E').card ≤
                (Finset.univ.filter fun j' : Fin t => (RefVar.L i j j', true) ∈ E).card := by
              refine Finset.card_le_card fun j' hj' => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
              rcases hsub _ hj' with hE | hEq
              · exact hE
              · exact absurd ⟨j', (Prod.mk.inj hEq).1.symm⟩ hno
            exact hEimp (Or.inr (hcard.trans (by exact_mod_cast hle)))
        obtain ⟨j', hvj'⟩ := hvL
        rcases hadmτ.2.2.2.2.1 i j with hset | hun
        · exact hset
        · exfalso; rw [hvj', hun j'] at hτpiv; exact nomatch hτpiv
    · intro i j himp
      by_cases hEimp : isRImportant E i j
      · exact hinvτ.2.2.2.2.2 i j hEimp
      · have hvR : ∃ j' : Fin t, v = RefVar.R i j j' := by
          rcases himp with ⟨j', hj'⟩ | hcard
          · rcases hsub _ hj' with hE | hEq
            · exact absurd (Or.inl ⟨j', hE⟩) hEimp
            · exact ⟨j', (Prod.mk.inj hEq).1.symm⟩
          · by_contra hno
            have hle : (Finset.univ.filter fun j' : Fin t => (RefVar.R i j j', true) ∈ E').card ≤
                (Finset.univ.filter fun j' : Fin t => (RefVar.R i j j', true) ∈ E).card := by
              refine Finset.card_le_card fun j' hj' => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
              rcases hsub _ hj' with hE | hEq
              · exact hE
              · exact absurd ⟨j', (Prod.mk.inj hEq).1.symm⟩ hno
            exact hEimp (Or.inr (hcard.trans (by exact_mod_cast hle)))
        obtain ⟨j', hvj'⟩ := hvR
        rcases hadmτ.2.2.2.2.2.1 i j with hset | hun
        · exact hset
        · exfalso; rw [hvj', hun j'] at hτpiv; exact nomatch hτpiv
  cases b₀ with
  | false =>
    refine ⟨τ, hadmτ, Or.inl (hlift E₀ true (fun l hl => ?_) (by simpa using hτv))⟩
    by_cases heq : l = (v, true)
    · exact Or.inr heq
    · exact Or.inl (Clause.mem_resolvent.2 (Or.inl ⟨hl, heq⟩))
  | true =>
    refine ⟨τ, hadmτ, Or.inr (hlift E₁ false (fun l hl => ?_) (by simpa using hτv))⟩
    by_cases heq : l = (v, false)
    · exact Or.inr heq
    · exact Or.inl (Clause.mem_resolvent.2 (Or.inr ⟨hl, heq⟩))

/-! ### Contradiction from Lemmas 17, 18, and 19 -/

/-- Any axiom clause `c' ∈ (refFormula F s t).restrictBy ρ` satisfying `AdversaryInvariant c' σ`
for an admissible `σ` is in fact completely falsified by `σ`, contradicting Lemma 17. -/
private theorem axiom_invariant_implies_falsified {n r s t : ℕ}
    (hs : 2 ≤ s) (_ : 2 ≤ t) (_ : 2 ≤ n) (_ : 2 ≤ r)
    (F : Fin r → Clause (Fin n)) (M : ℕ) (hM : 2 * M ≤ t)
    (ω : RestrictionSample n r s t) (σ : RefPartialAssign n r s t)
    {c' : Clause (RefVar n r s t)}
    (hc' : c' ∈ (refFormula F s t).restrictBy (ω.toPartialAssign (by omega) M hM))
    (hinv : AdversaryInvariant c' σ) :
    ClauseFalsifiedBy σ c' := by
  let ρ := ω.toPartialAssign (by omega) M hM
  obtain ⟨c, hc, hnsat, rfl⟩ := CNF.mem_restrictBy.1 hc'
  have hof_some : ∀ l ∈ c.filter (fun l => decide (ρ l.1 = none)),
      (∃ b, σ l.1 = some b) → σ l.1 = some (!l.2) := by
    intro l hl ⟨b, hb⟩
    have hne := hinv.1 l hl
    cases hl2 : l.2 <;> cases b
    · exfalso; exact hne (by simpa [hl2] using hb)
    · exact hb
    · exact hb
    · exfalso; exact hne (by simpa [hl2] using hb)
  have hdom_of_D : ∀ i j k b pol, (RefVar.D i j k b, pol) ∈
      c.filter (fun l => decide (ρ l.1 = none)) → ∃ b', σ (RefVar.D i j k b) = some b' := by
    intro i j k b pol hl
    obtain ⟨C, hC⟩ := hinv.2.1 i j ⟨k, b, pol, hl⟩
    exact ⟨_, hC k b⟩
  have hdom_of_negV : ∀ i j k, (RefVar.V i j k, false) ∈
      c.filter (fun l => decide (ρ l.1 = none)) → ∃ b', σ (RefVar.V i j k) = some b' := by
    intro i j k hl
    obtain ⟨k₀, hk₀⟩ := hinv.2.2.2.1 i j (Or.inl ⟨k, hl⟩)
    exact ⟨_, hk₀ k⟩
  have hdom_of_negI : ∀ j m, (RefVar.I j m, false) ∈
      c.filter (fun l => decide (ρ l.1 = none)) → ∃ b', σ (RefVar.I j m) = some b' := by
    intro j m hl
    obtain ⟨m₀, hm₀⟩ := hinv.2.2.1 j (Or.inl ⟨m, hl⟩)
    exact ⟨_, hm₀ m⟩
  have hdom_of_negL : ∀ i j j', (RefVar.L i j j', false) ∈
      c.filter (fun l => decide (ρ l.1 = none)) → ∃ b', σ (RefVar.L i j j') = some b' := by
    intro i j j' hl
    obtain ⟨j₀, hj₀⟩ := hinv.2.2.2.2.1 i j (Or.inl ⟨j', hl⟩)
    exact ⟨_, hj₀ j'⟩
  have hdom_of_negR : ∀ i j j', (RefVar.R i j j', false) ∈
      c.filter (fun l => decide (ρ l.1 = none)) → ∃ b', σ (RefVar.R i j j') = some b' := by
    intro i j j' hl
    obtain ⟨j₀, hj₀⟩ := hinv.2.2.2.2.2 i j (Or.inl ⟨j', hl⟩)
    exact ⟨_, hj₀ j'⟩
  intro l hl
  refine hof_some l hl ?_
  have hlc : l ∈ c := (List.mem_filter.1 hl).1
  rcases mem_refFormula_iff.1 hc with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 |
      h11 | h12 | h13 | h14 | h15
  · obtain ⟨_, j, m, k, b, _, rfl⟩ := mem_refClauses1.1 h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl
    · exact hdom_of_negI j m hl
    · exact hdom_of_D _ j k b true hl
  · obtain ⟨i, j, k, rfl⟩ := mem_refClauses2.1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl
    · exact hdom_of_D i j k true false hl
    · exact hdom_of_D i j k false false hl
  · obtain ⟨i, j, j', k, rfl⟩ := mem_refClauses3.1 h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl | rfl
    · exact hdom_of_negL i j j' hl
    · exact hdom_of_negV i j k hl
    · exact hdom_of_D _ j' k true true hl
  · obtain ⟨i, j, j', k, rfl⟩ := mem_refClauses4.1 h4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl | rfl
    · exact hdom_of_negR i j j' hl
    · exact hdom_of_negV i j k hl
    · exact hdom_of_D _ j' k false true hl
  · obtain ⟨i, j, j', k, k', b, _, rfl⟩ := mem_refClauses5.1 h5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl | rfl | rfl
    · exact hdom_of_negL i j j' hl
    · exact hdom_of_negV i j k hl
    · exact hdom_of_D _ j' k' b false hl
    · exact hdom_of_D _ j k' b true hl
  · obtain ⟨i, j, j', k, k', b, _, rfl⟩ := mem_refClauses6.1 h6
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl | rfl | rfl
    · exact hdom_of_negR i j j' hl
    · exact hdom_of_negV i j k hl
    · exact hdom_of_D _ j' k' b false hl
    · exact hdom_of_D _ j k' b true hl
  · obtain ⟨_, _, k, b, rfl⟩ := mem_refClauses7.1 h7
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl
    exact hdom_of_D _ _ k b false hl
  · -- (8) `⋁_k V(i, j, k)`: `ρ` leaves entire `V(i, j)` unset, so all `n ≥ n/2` survive!
    obtain ⟨i, j, rfl⟩ := mem_refClauses8.1 h8
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hlc
    have haV : ω.aV i j = false := by
      cases h : ω.aV i j
      · rfl
      · exfalso
        have hmem : (RefVar.V (r := r) i j (ω.valV i j), true) ∈
            (List.finRange n).map fun k' => (RefVar.V (r := r) i j k', true) :=
          List.mem_map.2 ⟨ω.valV i j, List.mem_finRange _, rfl⟩
        have hsat := ω.toPartialAssign_V_set (hs := by omega) (M := M) (hM := hM) h (ω.valV i j)
        exact hnsat _ hmem (by simpa using hsat)
    have hfilt : (Finset.univ.filter fun k' : Fin n =>
        (RefVar.V i j k', true) ∈
          ((List.finRange n).map fun k' => (RefVar.V i j k', true)).filter
            fun l => decide (ρ l.1 = none)) = Finset.univ := by
      ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨List.mem_map.2 ⟨k', List.mem_finRange _, rfl⟩,
        ω.toPartialAssign_V_unset (hs := by omega) (M := M) (hM := hM) haV k'⟩
    have himp : isVImportant (((List.finRange n).map fun k' => (RefVar.V i j k', true)).filter
        fun l => decide (ρ l.1 = none)) i j := by
      right; rw [hfilt, Finset.card_univ, Fintype.card_fin]; linarith
    obtain ⟨k₀, hk₀⟩ := hinv.2.2.2.1 i j himp
    exact ⟨_, hk₀ k⟩
  · -- (9) `⋁_m I(j, m)`: `ρ` leaves entire `I(j)` unset, so all `r ≥ r/2` survive!
    obtain ⟨j, rfl⟩ := mem_refClauses9.1 h9
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 hlc
    have hun : ω.aI j = false ∨ ω.aD ⟨0, by omega⟩ j = true := by
      cases h1 : ω.aI j
      · exact Or.inl rfl
      · cases h2 : ω.aD ⟨0, by omega⟩ j
        · exfalso
          have hmem : (RefVar.I (n := n) (s := s) j (ω.valI j), true) ∈
              (List.finRange r).map fun m' => (RefVar.I (n := n) (s := s) j m', true) :=
            List.mem_map.2 ⟨ω.valI j, List.mem_finRange _, rfl⟩
          have hsat := ω.toPartialAssign_I_set (hs := by omega) (M := M) (hM := hM) h1 h2 (ω.valI j)
          exact hnsat _ hmem (by simpa using hsat)
        · exact Or.inr rfl
    have hfilt : (Finset.univ.filter fun m' : Fin r =>
        (RefVar.I j m', true) ∈
          ((List.finRange r).map fun m' => (RefVar.I j m', true)).filter
            fun l => decide (ρ l.1 = none)) = Finset.univ := by
      ext m'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨List.mem_map.2 ⟨m', List.mem_finRange _, rfl⟩,
        ω.toPartialAssign_I_unset (hs := by omega) (M := M) (hM := hM) hun m'⟩
    have himp : isIImportant (((List.finRange r).map fun m' => (RefVar.I j m', true)).filter
        fun l => decide (ρ l.1 = none)) j := by
      right; rw [hfilt, Finset.card_univ, Fintype.card_fin]; linarith
    obtain ⟨m₀, hm₀⟩ := hinv.2.2.1 j himp
    exact ⟨_, hm₀ m⟩
  · -- (10) `⋁_{j'} L(i, j, j')`
    obtain ⟨i, j, rfl⟩ := mem_refClauses10.1 h10
    obtain ⟨j', _, rfl⟩ := List.mem_map.1 hlc
    have hL : ω.leftChild M hM i j = none := by
      cases h : ω.leftChild M hM i j with
      | none => rfl
      | some j₀ =>
        exfalso
        have hmem : (RefVar.L (n := n) (r := r) i j j₀, true) ∈
            (List.finRange t).map fun j'' => (RefVar.L (n := n) (r := r) i j j'', true) :=
          List.mem_map.2 ⟨j₀, List.mem_finRange _, rfl⟩
        have hsat := ω.toPartialAssign_L_set (hs := by omega) (M := M) (hM := hM) h j₀
        exact hnsat _ hmem (by simpa using hsat)
    have hfilt : (Finset.univ.filter fun j'' : Fin t =>
        (RefVar.L i j j'', true) ∈
          ((List.finRange t).map fun j'' => (RefVar.L i j j'', true)).filter
            fun l => decide (ρ l.1 = none)) = Finset.univ := by
      ext j''; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨List.mem_map.2 ⟨j'', List.mem_finRange _, rfl⟩,
        ω.toPartialAssign_L_unset (hs := by omega) (M := M) (hM := hM) hL j''⟩
    have himp : isLImportant (((List.finRange t).map fun j'' => (RefVar.L i j j'', true)).filter
        fun l => decide (ρ l.1 = none)) i j := by
      right; rw [hfilt, Finset.card_univ, Fintype.card_fin]; linarith
    obtain ⟨j₀, hj₀⟩ := hinv.2.2.2.2.1 i j himp
    exact ⟨_, hj₀ j'⟩
  · -- (11) `⋁_{j'} R(i, j, j')`
    obtain ⟨i, j, rfl⟩ := mem_refClauses11.1 h11
    obtain ⟨j', _, rfl⟩ := List.mem_map.1 hlc
    have hR : ω.rightChild M hM i j = none := by
      cases h : ω.rightChild M hM i j with
      | none => rfl
      | some j₀ =>
        exfalso
        have hmem : (RefVar.R (n := n) (r := r) i j j₀, true) ∈
            (List.finRange t).map fun j'' => (RefVar.R (n := n) (r := r) i j j'', true) :=
          List.mem_map.2 ⟨j₀, List.mem_finRange _, rfl⟩
        have hsat := ω.toPartialAssign_R_set (hs := by omega) (M := M) (hM := hM) h j₀
        exact hnsat _ hmem (by simpa using hsat)
    have hfilt : (Finset.univ.filter fun j'' : Fin t =>
        (RefVar.R i j j'', true) ∈
          ((List.finRange t).map fun j'' => (RefVar.R i j j'', true)).filter
            fun l => decide (ρ l.1 = none)) = Finset.univ := by
      ext j''; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, List.mem_filter,
        decide_eq_true_eq]
      exact ⟨List.mem_map.2 ⟨j'', List.mem_finRange _, rfl⟩,
        ω.toPartialAssign_R_unset (hs := by omega) (M := M) (hM := hM) hR j''⟩
    have himp : isRImportant (((List.finRange t).map fun j'' => (RefVar.R i j j'', true)).filter
        fun l => decide (ρ l.1 = none)) i j := by
      right; rw [hfilt, Finset.card_univ, Fintype.card_fin]; linarith
    obtain ⟨j₀, hj₀⟩ := hinv.2.2.2.2.2 i j himp
    exact ⟨_, hj₀ j'⟩
  · obtain ⟨i, j, k, k', _, rfl⟩ := mem_refClauses12.1 h12
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl
    · exact hdom_of_negV i j k hl
    · exact hdom_of_negV i j k' hl
  · obtain ⟨j, m, m', _, rfl⟩ := mem_refClauses13.1 h13
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl
    · exact hdom_of_negI j m hl
    · exact hdom_of_negI j m' hl
  · obtain ⟨i, j, j', j'', _, rfl⟩ := mem_refClauses14.1 h14
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl
    · exact hdom_of_negL i j j' hl
    · exact hdom_of_negL i j j'' hl
  · obtain ⟨i, j, j', j'', _, rfl⟩ := mem_refClauses15.1 h15
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl
    · exact hdom_of_negR i j j' hl
    · exact hdom_of_negR i j j'' hl

/-! ### Main lower-bound theorems (Theorem 8, Theorem 1, and Theorem 2) -/

/-- Core lower bound for non-tautological unsatisfiable CNFs `F`. -/
private theorem theorem8_nonTaut {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ t₀ : ℕ, 4 ≤ t₀ ∧
      ∀ (n r s t : ℕ),
        s ≤ t → n + 1 ≤ s → 2 ≤ r → 2 ≤ n →
        ((max r n : ℕ) : ℝ) ^ (3 + ε) ≤ (t : ℝ) → t₀ ≤ t →
        ∀ (F : Fin r → Clause (Fin n)),
          ¬ (cnfOfFamily F).Satisfiable →
          (∀ m : Fin r, Clause.IsNonTaut (F m)) →
          ∀ ls : List (Clause (RefVar n r s t)),
            (refFormula F s t).IsProof ls → [] ∈ ls →
            (2 : ℝ) ^ ((t : ℝ) ^ δ) < (ls.length : ℝ) := by
  obtain ⟨δ, hδ, t₀, ht₀, hex⟩ := exists_good_restriction hε
  refine ⟨δ, hδ, t₀, ht₀, ?_⟩
  intro n r s t hst hns hr2 hn2 htr ht0 F hunsat hntF ls hproof hnil
  by_contra hle; push Not at hle
  obtain ⟨hM, h18, ω, h11, h13, h15⟩ := hex n r s t hst hns hr2 hn2 htr ht0 ls hle
  let p := paramP ε t
  let w := paramW t
  let M := Nat.floor (2 * p * (t : ℝ))
  let ρ := ω.toPartialAssign (by omega) M hM
  have hp0 : 0 ≤ p := (paramP_pos (by omega)).le
  have hM_le : (M : ℝ) ≤ 2 * p * (t : ℝ) := Nat.floor_le (by positivity)
  -- Restrict the proof `ls` by `ρ`:
  obtain ⟨ls', hproof', hsub_nil, ks, hks_sub, hks_nsat, hF2⟩ := hproof.restrictBy ρ
  -- Every line of `ls'` satisfies `GoodClauseLemma15 w`:
  have hall_good : ∀ c' ∈ ls', RestrictionSample.GoodClauseLemma15 w c' := by
    have hrec : ∀ {as bs : List (Clause (RefVar n r s t))},
        List.Forall₂ (fun c' c => ∀ l ∈ c', l ∈ c) as bs →
        bs.Sublist ls → (∀ c ∈ bs, ∀ l ∈ c, ρ l.1 ≠ some l.2) →
        ∀ c' ∈ as, RestrictionSample.GoodClauseLemma15 w c' := by
      intro as bs hF hsub hns
      induction hF with
      | nil => intro _ hc'; exact nomatch hc'
      | @cons a b as' bs' hab _ ih =>
        intro c' hc'
        rcases List.mem_cons.1 hc' with rfl | hmem
        · have hb_ls : b ∈ ls := hsub.subset List.mem_cons_self
          have hb_nsat : ¬ ClauseSatBy ρ b := by
            rintro ⟨l, hlb, hρl⟩
            exact hns b List.mem_cons_self l hlb hρl
          exact RestrictionSample.goodClauseLemma15_mono hab (h15 b hb_ls hb_nsat)
        · exact ih (List.Sublist.trans (List.sublist_cons_self b bs') hsub)
            (fun c hc => hns c (List.mem_cons_of_mem b hc)) c' hmem
    exact hrec hF2 hks_sub hks_nsat
  -- By induction on `hproof'`, no clause of `ls'` has an admissible `σ` with `AdversaryInvariant`:
  have hno_inv : ∀ c' ∈ ls', ¬ ∃ σ, IsAdmissible F (by omega) (by omega) ρ σ ∧
      AdversaryInvariant c' σ := by
    have hgen : ∀ {qs : List (Clause (RefVar n r s t))},
        ((refFormula F s t).restrictBy ρ).IsProof qs →
        (∀ c' ∈ qs, RestrictionSample.GoodClauseLemma15 w c') →
        ∀ c' ∈ qs, ¬ ∃ σ, IsAdmissible F (by omega) (by omega) ρ σ ∧
          AdversaryInvariant c' σ := by
      intro qs hq
      induction hq with
      | nil => intro _ _ hc'; exact nomatch hc'
      | @mem qs c' _ hc' ih =>
        intro hG d hd
        rcases List.mem_cons.1 hd with rfl | hmem
        · rintro ⟨σ, hadm, hinv⟩
          have hfals := axiom_invariant_implies_falsified (by omega) (by omega) hn2 hr2 F M hM
            ω σ hc' hinv
          exact lemma17_no_restricted_clause_falsified (by omega) (by omega) (by omega) (by omega)
            F ρ σ hadm hc' hfals
        · exact ih (fun e he => hG e (List.mem_cons_of_mem _ he)) d hmem
      | @resolvent qs c₁ c₂ v _ h₁ h₂ _ _ ih =>
        intro hG d hd
        rcases List.mem_cons.1 hd with rfl | hmem
        · rintro ⟨σ, hadm, hinv⟩
          have hG_res := hG (c₁.resolvent c₂ v) List.mem_cons_self
          obtain ⟨τ, hadmτ, hinv₁ | hinv₂⟩ :=
            lemma19_adversary_step hns (by omega) hn2 hr2 F hunsat hntF M hM hM_le h18 ω h11
              hG_res σ hadm hinv
          · exact ih (fun e he => hG e (List.mem_cons_of_mem _ he)) c₁ h₁ ⟨τ, hadmτ, hinv₁⟩
          · exact ih (fun e he => hG e (List.mem_cons_of_mem _ he)) c₂ h₂ ⟨τ, hadmτ, hinv₂⟩
        · exact ih (fun e he => hG e (List.mem_cons_of_mem _ he)) d hmem
    exact hgen hproof' hall_good
  -- Yet `[] ∈ ls'` and Lemma 18 gives `σ₀` admissible with `AdversaryInvariant [] σ₀`:
  have hnil' : [] ∈ ls' := by
    obtain ⟨c', hc', hsub⟩ := hsub_nil [] hnil (by simp)
    cases c' with
    | nil => exact hc'
    | cons l _ => exact nomatch hsub l List.mem_cons_self
  obtain ⟨σ₀, hadm₀⟩ := lemma18_exists_admissible (by omega) (by omega) hn2 F hunsat M hM ω h13
  have hinv₀ : AdversaryInvariant ([] : Clause (RefVar n r s t)) σ₀ := by
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j ⟨_, _, _, hm⟩; exact nomatch hm
    · intro j himp
      rcases himp with ⟨_, hm⟩ | hcard
      · exact nomatch hm
      · exfalso; simp only [List.not_mem_nil, Finset.filter_false, Finset.card_empty,
          Nat.cast_zero] at hcard
        have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
        linarith
    · intro i j himp
      rcases himp with ⟨_, hm⟩ | hcard
      · exact nomatch hm
      · exfalso; simp only [List.not_mem_nil, Finset.filter_false, Finset.card_empty,
          Nat.cast_zero] at hcard
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
        linarith
    · intro i j himp
      rcases himp with ⟨_, hm⟩ | hcard
      · exact nomatch hm
      · exfalso; simp only [List.not_mem_nil, Finset.filter_false, Finset.card_empty,
          Nat.cast_zero] at hcard
        have : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
        linarith
    · intro i j himp
      rcases himp with ⟨_, hm⟩ | hcard
      · exact nomatch hm
      · exfalso; simp only [List.not_mem_nil, Finset.filter_false, Finset.card_empty,
          Nat.cast_zero] at hcard
        have : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
        linarith
  exact hno_inv [] hnil' ⟨σ₀, hadm₀, hinv₀⟩

/-- Reduction for the degenerate case where `F` has a single non-tautological clause (which must
be `[]` since `F` is unsatisfiable): setting `I(j, m₀) = true` and `I(j, m) = false` (`m ≠ m₀`)
reduces any refutation of `REF_{s, t}^F` to a refutation of `REF_{s, t}^{F_pad}` with `r' = 2`
empty clauses. -/
private theorem refutableInSize_ref_of_empty_clause {n r s t L : ℕ} {F : Fin r → Clause (Fin n)}
    (m₀ : Fin r) (hm₀ : F m₀ = []) (h : (refFormula F s t).RefutableInSize L) :
    (refFormula (fun _ : Fin 2 => ([] : Clause (Fin n))) s t).RefutableInSize L := by
  classical
  let τ : LitSubst (RefVar n r s t) (RefVar n 2 s t) := fun v =>
    match v with
    | .D i j k b => .inr (.D i j k b, true)
    | .L i j j' => .inr (.L i j j', true)
    | .R i j j' => .inr (.R i j j', true)
    | .V i j k => .inr (.V i j k, true)
    | .I _ m => .inl (decide (m = m₀))
  have hsub := refutableInSize_substNonTaut τ h
  apply refutableInSize_of_forall_weakening _ hsub
  intro d hd
  obtain ⟨⟨c, hc, hsat, rfl⟩, _⟩ := CNF.mem_substNonTaut.1 hd
  have hkeepLit : ∀ (w : RefVar n r s t) (v : RefVar n 2 s t) (b : Bool),
      τ w = .inr (v, true) → Literal.subst τ (w, b) = .inr (v, b) := by
    intro w v b hw; rw [Literal.subst_of_eq_inr hw]; cases b <;> rfl
  rcases mem_refFormula_iff.1 hc with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 |
      h11 | h12 | h13 | h14 | h15
  · obtain ⟨hs, j, m, k, b, hkb, rfl⟩ := mem_refClauses1.1 h1
    by_cases hm : m = m₀
    · subst hm; rw [hm₀] at hkb; exact nomatch hkb
    · exfalso
      have hτm : Literal.subst τ (RefVar.I j m, false) = .inl true := by
        have h0 : τ (RefVar.I j m) = .inl false := by simp [τ, hm]
        rw [Literal.subst_of_eq_inl h0]; rfl
      have : Clause.isSatBySubst τ [(RefVar.I j m, false), (RefVar.D ⟨0, hs⟩ j k b, true)] = true :=
        Clause.isSatBySubst_eq_true_iff.2 ⟨_, List.mem_cons_self, hτm⟩
      simp [hsat] at this
  · obtain ⟨i, j, k, rfl⟩ := mem_refClauses2.1 h2
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inl (mem_refClauses2.2 ⟨i, j, k, rfl⟩))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨(RefVar.D i j k true, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.D i j k false, false), by simp, hkeepLit _ _ false rfl⟩
  · obtain ⟨i, j, j', k, rfl⟩ := mem_refClauses3.1 h3
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inl
      (mem_refClauses3.2 ⟨i, j, j', k, rfl⟩)))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨(RefVar.L i j j', false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.V i j k, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.D (finLevelPred i) j' k true, true), by simp, hkeepLit _ _ true rfl⟩
  · obtain ⟨i, j, j', k, rfl⟩ := mem_refClauses4.1 h4
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl
      (mem_refClauses4.2 ⟨i, j, j', k, rfl⟩))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨(RefVar.R i j j', false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.V i j k, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.D (finLevelPred i) j' k false, true), by simp, hkeepLit _ _ true rfl⟩
  · obtain ⟨i, j, j', k, k', b, hne, rfl⟩ := mem_refClauses5.1 h5
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (mem_refClauses5.2 ⟨i, j, j', k, k', b, hne, rfl⟩)))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨(RefVar.L i j j', false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.V i j k, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.D (finLevelPred i) j' k' b, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.D (finLevelSucc i) j k' b, true), by simp, hkeepLit _ _ true rfl⟩
  · obtain ⟨i, j, j', k, k', b, hne, rfl⟩ := mem_refClauses6.1 h6
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (mem_refClauses6.2 ⟨i, j, j', k, k', b, hne, rfl⟩))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨(RefVar.R i j j', false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.V i j k, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.D (finLevelPred i) j' k' b, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.D (finLevelSucc i) j k' b, true), by simp, hkeepLit _ _ true rfl⟩
  · obtain ⟨hs, ht, k, b, rfl⟩ := mem_refClauses7.1 h7
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (mem_refClauses7.2 ⟨hs, ht, k, b, rfl⟩)))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    exact ⟨(RefVar.D ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ k b, false), by simp,
      hkeepLit _ _ false rfl⟩
  · obtain ⟨i, j, rfl⟩ := mem_refClauses8.1 h8
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (mem_refClauses8.2 ⟨i, j, rfl⟩))))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hl
    exact ⟨(RefVar.V i j k, true), List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩,
      hkeepLit _ _ true rfl⟩
  · obtain ⟨j, rfl⟩ := mem_refClauses9.1 h9
    exfalso
    have hτm : Literal.subst τ (RefVar.I j m₀, true) = .inl true := by
      have h0 : τ (RefVar.I j m₀) = .inl true := by simp [τ]
      rw [Literal.subst_of_eq_inl h0]; rfl
    have : Clause.isSatBySubst τ ((List.finRange r).map fun m => (RefVar.I j m, true)) = true :=
      Clause.isSatBySubst_eq_true_iff.2 ⟨_, List.mem_map.2 ⟨m₀, List.mem_finRange _, rfl⟩, hτm⟩
    simp [hsat] at this
  · obtain ⟨i, j, rfl⟩ := mem_refClauses10.1 h10
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl (mem_refClauses10.2 ⟨i, j, rfl⟩))))))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    obtain ⟨j', _, rfl⟩ := List.mem_map.1 hl
    exact ⟨(RefVar.L i j j', true), List.mem_map.2 ⟨j', List.mem_finRange j', rfl⟩,
      hkeepLit _ _ true rfl⟩
  · obtain ⟨i, j, rfl⟩ := mem_refClauses11.1 h11
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl (mem_refClauses11.2 ⟨i, j, rfl⟩)))))))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    obtain ⟨j', _, rfl⟩ := List.mem_map.1 hl
    exact ⟨(RefVar.R i j j', true), List.mem_map.2 ⟨j', List.mem_finRange j', rfl⟩,
      hkeepLit _ _ true rfl⟩
  · obtain ⟨i, j, k, k', hne, rfl⟩ := mem_refClauses12.1 h12
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (mem_refClauses12.2 ⟨i, j, k, k', hne, rfl⟩))))))))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨(RefVar.V i j k, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.V i j k', false), by simp, hkeepLit _ _ false rfl⟩
  · obtain ⟨j, m, m', hne, rfl⟩ := mem_refClauses13.1 h13
    exfalso
    by_cases hm : m = m₀
    · have hm' : m' ≠ m₀ := fun h => hne (hm.trans h.symm)
      have hτm : Literal.subst τ (RefVar.I j m', false) = .inl true := by
        have h0 : τ (RefVar.I j m') = .inl false := by simp [τ, hm']
        rw [Literal.subst_of_eq_inl h0]; rfl
      have : Clause.isSatBySubst τ [(RefVar.I j m, false), (RefVar.I j m', false)] = true :=
        Clause.isSatBySubst_eq_true_iff.2 ⟨_, by simp, hτm⟩
      simp [hsat] at this
    · have hτm : Literal.subst τ (RefVar.I j m, false) = .inl true := by
        have h0 : τ (RefVar.I j m) = .inl false := by simp [τ, hm]
        rw [Literal.subst_of_eq_inl h0]; rfl
      have : Clause.isSatBySubst τ [(RefVar.I j m, false), (RefVar.I j m', false)] = true :=
        Clause.isSatBySubst_eq_true_iff.2 ⟨_, List.mem_cons_self, hτm⟩
      simp [hsat] at this
  · obtain ⟨i, j, j', j'', hne, rfl⟩ := mem_refClauses14.1 h14
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (mem_refClauses14.2 ⟨i, j, j', j'', hne, rfl⟩))))))))))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨(RefVar.L i j j', false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.L i j j'', false), by simp, hkeepLit _ _ false rfl⟩
  · obtain ⟨i, j, j', j'', hne, rfl⟩ := mem_refClauses15.1 h15
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (mem_refClauses15.2 ⟨i, j, j', j'', hne, rfl⟩))))))))))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨(RefVar.R i j j', false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.R i j j'', false), by simp, hkeepLit _ _ false rfl⟩

/-- **Generalized Theorem 8** (handling any unsatisfiable CNF `F` with `r ≥ 2`, `n ≥ 2`,
`t ≥ s ≥ n + 1`, `t ≥ (max r n)^(3 + ε)`, `t ≥ t₀`, including tautological or empty clauses):
every resolution refutation of `REF_{s, t}^F` has length strictly greater than `2 ^ (t ^ δ)`. -/
theorem theorem8_general {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ t₀ : ℕ, 4 ≤ t₀ ∧
      ∀ (n r s t : ℕ),
        s ≤ t → n + 1 ≤ s → 2 ≤ r → 2 ≤ n →
        ((max r n : ℕ) : ℝ) ^ (3 + ε) ≤ (t : ℝ) → t₀ ≤ t →
        ∀ (F : Fin r → Clause (Fin n)),
          ¬ (cnfOfFamily F).Satisfiable →
          ∀ ls : List (Clause (RefVar n r s t)),
            (refFormula F s t).IsProof ls → [] ∈ ls →
            (2 : ℝ) ^ ((t : ℝ) ^ δ) < (ls.length : ℝ) := by
  classical
  obtain ⟨δ, hδ, t₀, ht₀, hnt⟩ := theorem8_nonTaut hε
  refine ⟨δ, hδ, t₀, ht₀, ?_⟩
  intro n r s t hst hns hr2 hn2 htr ht0 F hunsat ls hproof hnil
  by_cases hnilF : ∃ m₀ : Fin r, F m₀ = []
  · obtain ⟨m₀, hm₀⟩ := hnilF
    have href : (refFormula F s t).RefutableInSize ls.length := ⟨ls, hproof, hnil, le_rfl⟩
    obtain ⟨ls', hproof', hnil', hlen'⟩ := refutableInSize_ref_of_empty_clause m₀ hm₀ href
    have hunsat2 : ¬ (cnfOfFamily (fun _ : Fin 2 => ([] : Clause (Fin n)))).Satisfiable := by
      rintro ⟨α, hα⟩
      have h := (CNF.eval_eq_true_iff α _).1 hα [] (mem_cnfOfFamily.2 ⟨0, rfl⟩)
      simp at h
    have htr2 : ((max 2 n : ℕ) : ℝ) ^ (3 + ε) ≤ (t : ℝ) := by
      have hle : ((max 2 n : ℕ) : ℝ) ≤ ((max r n : ℕ) : ℝ) := by
        exact_mod_cast max_le_max_right n hr2
      exact le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by linarith)) htr
    have hgt := hnt n 2 s t hst hns le_rfl hn2 htr2 ht0 _ hunsat2
      (fun _ => Clause.isNonTaut_nil) ls' hproof' hnil'
    have hle_r : (ls'.length : ℝ) ≤ (ls.length : ℝ) := by exact_mod_cast hlen'
    linarith
  · -- No clause of `F` is empty; filter to non-tautological clauses `NT` (`|NT| ≥ 2`).
    let NT : Finset (Fin r) := Finset.univ.filter fun m => Clause.IsNonTaut (F m)
    have hNT_ge2 : 2 ≤ NT.card := by
      by_contra hlt
      have hle1 : NT.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle1 with h0 | h1
      · -- No non-tautological clauses at all → `F` is satisfied by any assignment!
        apply hunsat
        refine ⟨fun _ => false, (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_⟩
        obtain ⟨m, rfl⟩ := mem_cnfOfFamily.1 hc
        have hnotNT : ¬ Clause.IsNonTaut (F m) := fun hm => by
          have : m ∈ NT := Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩
          rw [Finset.card_eq_zero.1 h0] at this; exact nomatch this
        exact Clause.eval_eq_true_of_not_isNonTaut hnotNT _
      · -- Exactly one non-tautological clause `F m₀` (nonempty) → `F` is satisfiable!
        obtain ⟨m₀, hNT_eq⟩ := Finset.card_eq_one.1 h1
        have hne : F m₀ ≠ [] := fun heq => hnilF ⟨m₀, heq⟩
        obtain ⟨⟨k₀, b₀⟩, hkb⟩ := List.exists_mem_of_ne_nil (F m₀) hne
        apply hunsat
        refine ⟨fun _ => b₀, (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_⟩
        obtain ⟨m, rfl⟩ := mem_cnfOfFamily.1 hc
        by_cases hm : m = m₀
        · subst hm; exact (Clause.eval_eq_true_iff _ _).2 ⟨(k₀, b₀), hkb, rfl⟩
        · have hnotNT : ¬ Clause.IsNonTaut (F m) := fun hntm => by
            have : m ∈ NT := Finset.mem_filter.2 ⟨Finset.mem_univ _, hntm⟩
            rw [hNT_eq, Finset.mem_singleton] at this; exact hm this
          exact Clause.eval_eq_true_of_not_isNonTaut hnotNT _
    let e := NT.equivFin
    let ι : Fin NT.card → Fin r := fun a => (e.symm a).1
    have hι_inj : Function.Injective ι := fun a b h => e.symm.injective (Subtype.ext h)
    have href : (refFormula F s t).RefutableInSize ls.length := ⟨ls, hproof, hnil, le_rfl⟩
    obtain ⟨ls', hproof', hnil', hlen'⟩ := refutableInSize_ref_of_subfamily ι hι_inj href
    have hunsat' : ¬ (cnfOfFamily (F ∘ ι)).Satisfiable := by
      rintro ⟨α, hα⟩
      apply hunsat
      refine ⟨α, (CNF.eval_eq_true_iff α _).2 fun c hc => ?_⟩
      obtain ⟨m, rfl⟩ := mem_cnfOfFamily.1 hc
      by_cases hntm : Clause.IsNonTaut (F m)
      · have hmNT : m ∈ NT := Finset.mem_filter.2 ⟨Finset.mem_univ _, hntm⟩
        have hmem' : F m ∈ cnfOfFamily (F ∘ ι) := mem_cnfOfFamily.2
          ⟨e ⟨m, hmNT⟩, by simp [Function.comp, ι, e]⟩
        exact (CNF.eval_eq_true_iff α _).1 hα (F m) hmem'
      · exact Clause.eval_eq_true_of_not_isNonTaut hntm α
    have hntF' : ∀ a : Fin NT.card, Clause.IsNonTaut ((F ∘ ι) a) :=
      fun a => (Finset.mem_filter.1 (e.symm a).2).2
    have hNT_le_r : NT.card ≤ r := by
      have := Finset.card_le_univ NT; simpa using this
    have htr' : ((max NT.card n : ℕ) : ℝ) ^ (3 + ε) ≤ (t : ℝ) := by
      have hle : ((max NT.card n : ℕ) : ℝ) ≤ ((max r n : ℕ) : ℝ) := by
        exact_mod_cast max_le_max_right n hNT_le_r
      exact le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by linarith)) htr
    have hgt := hnt n NT.card s t hst hns hNT_ge2 hn2 htr' ht0
      (F ∘ ι) hunsat' hntF' ls' hproof' hnil'
    have hle_r : (ls'.length : ℝ) ≤ (ls.length : ℝ) := by exact_mod_cast hlen'
    linarith

/-- **Theorem 1 / Theorem 8** (*Resolution Lower Bounds for Refutation Statements*, Garlík 2019):
For each `ε > 0`, there exist `δ > 0` and `t₀` such that whenever `t ≥ s ≥ n + 1`, `r ≥ n ≥ 2`,
`t ≥ r^(3 + ε)`, `t ≥ t₀`, and `F` is an unsatisfiable CNF of `r` clauses in `n` variables, any
resolution refutation of `REF_{s, t}^F` (with or without weakening) has length strictly greater than
`2 ^ (t ^ δ)`. -/
theorem theorem1_ref_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ t₀ : ℕ, 4 ≤ t₀ ∧
      ∀ (n r s t : ℕ),
        s ≤ t → n + 1 ≤ s → n ≤ r → 2 ≤ n →
        (r : ℝ) ^ (3 + ε) ≤ (t : ℝ) → t₀ ≤ t →
        ∀ (F : Fin r → Clause (Fin n)),
          ¬ (cnfOfFamily F).Satisfiable →
          ∀ ls : List (Clause (RefVar n r s t)),
            (refFormula F s t).IsProof ls → [] ∈ ls →
            (2 : ℝ) ^ ((t : ℝ) ^ δ) < (ls.length : ℝ) := by
  obtain ⟨δ, hδ, t₀, ht₀, hgen⟩ := theorem8_general hε
  refine ⟨δ, hδ, t₀, ht₀, ?_⟩
  intro n r s t hst hns hnr hn2 htr ht0 F hunsat ls hproof hnil
  have hmax : max r n = r := max_eq_left hnr
  exact hgen n r s t hst hns (by omega) hn2 (by rwa [hmax]) ht0 F hunsat ls hproof hnil

/-- Resolution-with-weakening form of Theorem 1 / Theorem 8 (`ResWeakProof.IsRefutation`). -/
theorem theorem8_resWeak_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ t₀ : ℕ, 4 ≤ t₀ ∧
      ∀ (n r s t : ℕ),
        s ≤ t → n + 1 ≤ s → n ≤ r → 2 ≤ n →
        (r : ℝ) ^ (3 + ε) ≤ (t : ℝ) → t₀ ≤ t →
        ∀ (F : Fin r → Clause (Fin n)),
          ¬ (cnfOfFamily F).Satisfiable →
          ∀ π : ResWeakProof (refFormula F s t),
            π.IsRefutation → (2 : ℝ) ^ ((t : ℝ) ^ δ) < (π.clauses.length : ℝ) := by
  obtain ⟨δ, hδ, t₀, ht₀, h1⟩ := theorem1_ref_lower_bound hε
  refine ⟨δ, hδ, t₀, ht₀, ?_⟩
  intro n r s t hst hns hnr hn2 htr ht0 F hunsat π hπ
  obtain ⟨ls, hproof, hnil, hlen⟩ :=
    exists_resWeakRefutation_length_le_iff_refutableInSize.1 ⟨π, hπ, le_rfl⟩
  have hgt := h1 n r s t hst hns hnr hn2 htr ht0 F hunsat ls hproof hnil
  have hle : (ls.length : ℝ) ≤ (π.clauses.length : ℝ) := by exact_mod_cast hlen
  linarith

/-- **Theorem 2** (Atserias–Müller `REF(F, s̃)` lower bound): for each `ε > 0`, there exist `δ > 0`
and `t₀` such that whenever `r ≥ n ≥ 2`, `⌊s̃ / (n + 1)⌋ ≥ r^(3 + ε)`, `⌊s̃ / (n + 1)⌋ ≥ t₀`, and
`F` is an unsatisfiable CNF of `r` clauses in `n` variables, every resolution refutation of
`amRefFormula F s̃` has length strictly greater than `2 ^ (⌊s̃ / (n + 1)⌋ ^ δ)`. -/
theorem theorem2_amRef_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ t₀ : ℕ, 4 ≤ t₀ ∧
      ∀ (n r sTilde : ℕ),
        n ≤ r → 2 ≤ n →
        (r : ℝ) ^ (3 + ε) ≤ ((sTilde / (n + 1) : ℕ) : ℝ) → t₀ ≤ sTilde / (n + 1) →
        ∀ (F : Fin r → Clause (Fin n)),
          ¬ (cnfOfFamily F).Satisfiable →
          ∀ ls : List (Clause (AMRefVar n r sTilde)),
            (amRefFormula F sTilde).IsProof ls → [] ∈ ls →
            (2 : ℝ) ^ (((sTilde / (n + 1) : ℕ) : ℝ) ^ δ) < (ls.length : ℝ) := by
  obtain ⟨δ, hδ, t₀, ht₀, h1⟩ := theorem1_ref_lower_bound hε
  refine ⟨δ, hδ, t₀, ht₀, ?_⟩
  intro n r sTilde hnr hn2 htr ht0 F hunsat ls hproof hnil
  -- Any unsatisfiable CNF `F` has at least one non-tautological clause:
  have hnt_ex : ∃ m₀ : Fin r, Clause.IsNonTaut (F m₀) := by
    by_contra hno; push Not at hno
    apply hunsat
    refine ⟨fun _ => false, (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_⟩
    obtain ⟨m, rfl⟩ := mem_cnfOfFamily.1 hc
    exact Clause.eval_eq_true_of_not_isNonTaut (hno m) _
  have href_am : (amRefFormula F sTilde).RefutableInSize ls.length := ⟨ls, hproof, hnil, le_rfl⟩
  obtain ⟨ls', hproof', hnil', hlen'⟩ :=
    refutableInSize_ref_of_amRef (by omega) hnt_ex href_am
  have hst : n + 1 ≤ sTilde / (n + 1) := by
    have hr_le : (n : ℝ) ≤ (r : ℝ) := by exact_mod_cast hnr
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
    have hpow2 : (r : ℝ) ^ (2 : ℝ) ≤ (r : ℝ) ^ (3 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_two] at hpow2
    have hsq : (r : ℝ) + 1 ≤ (r : ℝ) ^ 2 := by nlinarith
    have hreal : (n : ℝ) + 1 ≤ ((sTilde / (n + 1) : ℕ) : ℝ) := by linarith
    exact_mod_cast hreal
  have hgt := h1 n r (n + 1) (sTilde / (n + 1)) hst le_rfl hnr hn2 htr ht0 F hunsat
    ls' hproof' hnil'
  have hle : (ls'.length : ℝ) ≤ (ls.length : ℝ) := by exact_mod_cast hlen'
  linarith

end Papers.lipics_mfcs_2019_37
