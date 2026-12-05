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

public import Papers.lipics_mfcs_2019_37.Lemma15
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Adversary foundation: Definition 16, Lemmas 17–18, and Case-1 counterexamples

Formalizes Definition 16 (admissible partial assignments extending `ρ`), proves Lemma 17 (no clause
of `REF_{s, t}^F ↾ ρ` is falsified by any admissible assignment), exhibits two concrete
counterexamples to literal Lemma 18 under the original Definition 10 and Lemma 13 (an all-negative
level-1 `A_D` child and a level-1 `B₁ ∩ (A_I \ A_D)` child pointing to an all-negative clause of
`F`), and proves the sharp repaired Lemma 18 under `GoodLemma13Repaired` and `NonConstSign`.
-/

public section

namespace Papers.lipics_mfcs_2019_37

open Cslib.Logic.PL

/-! ### Non-tautological literal-set helpers -/

/-- A non-tautological set of `n` literals over `Fin n` contains exactly one literal for every
variable `k : Fin n`. -/
theorem exists_bool_mem_of_litSetNonTaut_card {n : ℕ} {C : Finset (Literal (Fin n))}
    (hnt : LitSetNonTaut C) (hcard : C.card = n) (k : Fin n) :
    (k, true) ∈ C ∨ (k, false) ∈ C := by
  let f : {l : Literal (Fin n) // l ∈ C} → Fin n := fun l => l.1.1
  have hinj : Function.Injective f := by
    rintro ⟨⟨k₁, b₁⟩, h₁⟩ ⟨⟨k₂, b₂⟩, h₂⟩ heq
    dsimp only [f] at heq
    subst heq
    apply Subtype.ext
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd ⟨h₂, h₁⟩ (hnt k₁)
    · exact absurd ⟨h₁, h₂⟩ (hnt k₁)
    · rfl
  have hcard_eq : Fintype.card {l : Literal (Fin n) // l ∈ C} = Fintype.card (Fin n) := by
    rw [Fintype.card_coe, Fintype.card_fin, hcard]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard_eq⟩
  obtain ⟨⟨⟨k', b⟩, hm⟩, hk⟩ := hbij.2 k
  dsimp only [f] at hk
  subst hk
  cases b
  · exact Or.inr hm
  · exact Or.inl hm

/-- For an unsatisfiable family `F` of non-tautological clauses in `n` variables, every
non-tautological literal set `C` of size `n` contains all literals of some clause `F m`. -/
theorem exists_clause_subset_of_unsat {n r : ℕ} (F : Fin r → Clause (Fin n))
    (hunsat : ¬ (cnfOfFamily F).Satisfiable)
    {C : Finset (Literal (Fin n))} (hnt : LitSetNonTaut C) (hcard : C.card = n) :
    ∃ m : Fin r, ∀ l ∈ F m, l ∈ C := by
  let α : Fin n → Bool := fun k => decide ((k, false) ∈ C)
  have hfalse : (cnfOfFamily F).eval α = false := by
    cases he : (cnfOfFamily F).eval α with
    | false => rfl
    | true => exact absurd ⟨α, he⟩ hunsat
  have hnotall : ¬ ∀ c ∈ cnfOfFamily F, c.eval α = true := by
    intro hall
    have : (cnfOfFamily F).eval α = true := (CNF.eval_eq_true_iff α (cnfOfFamily F)).2 hall
    rw [this] at hfalse
    exact Bool.noConfusion hfalse
  push Not at hnotall
  obtain ⟨c, hc, hce⟩ := hnotall
  obtain ⟨m, rfl⟩ := mem_cnfOfFamily.1 hc
  refine ⟨m, ?_⟩
  intro ⟨k, b⟩ hl
  have hlit : Literal.eval α (k, b) = false := by
    cases hle : Literal.eval α (k, b) with
    | false => rfl
    | true =>
      have : (F m).eval α = true :=
        (Clause.eval_eq_true_iff α (F m)).2 ⟨(k, b), hl, by simpa [Literal.eval] using hle⟩
      exact absurd this hce
  simp only [Literal.eval, α] at hlit
  cases b with
  | false =>
    simp only [beq_false, Bool.not_eq_false', decide_eq_true_eq] at hlit
    exact hlit
  | true =>
    simp only [beq_true, decide_eq_false_iff_not] at hlit
    rcases exists_bool_mem_of_litSetNonTaut_card hnt hcard k with ht | hf
    · exact ht
    · exact absurd hf hlit

/-- Any non-tautological literal set `C` of size `< n` leaves at least one variable `k : Fin n`
unused. -/
theorem exists_unused_var {n : ℕ} {C : Finset (Literal (Fin n))}
    (hlt : C.card < n) : ∃ k : Fin n, (k, true) ∉ C ∧ (k, false) ∉ C := by
  have hcard : (C.image Prod.fst).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_image_le hlt
  have hne : C.image Prod.fst ≠ Finset.univ := fun heq => by
    rw [heq] at hcard; exact lt_irrefl _ hcard
  have hss : C.image Prod.fst ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, hne⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_of_ssubset hss
  refine ⟨k, fun ht => hk (Finset.mem_image.2 ⟨(k, true), ht, rfl⟩),
    fun hf => hk (Finset.mem_image.2 ⟨(k, false), hf, rfl⟩)⟩

/-- Extending any non-tautological literal set `C` to a non-tautological set of cardinality `n`. -/
def extendNonTaut {n : ℕ} (C : Finset (Literal (Fin n))) : Finset (Literal (Fin n)) :=
  C ∪ ((Finset.univ.filter fun k : Fin n => (k, true) ∉ C ∧ (k, false) ∉ C).image
    fun k => (k, true))

theorem subset_extendNonTaut {n : ℕ} (C : Finset (Literal (Fin n))) :
    C ⊆ extendNonTaut C := Finset.subset_union_left

theorem litSetNonTaut_extendNonTaut {n : ℕ} {C : Finset (Literal (Fin n))} (hnt : LitSetNonTaut C) :
    LitSetNonTaut (extendNonTaut C) := by
  intro k ⟨ht, hf⟩
  simp only [extendNonTaut, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.mk.injEq, Bool.true_eq_false, and_false,
    exists_false, or_false] at ht hf
  rcases ht with htC | ⟨k', ⟨_, hnf⟩, hk', _⟩
  · exact hnt k ⟨htC, hf⟩
  · subst hk'; exact hnf hf

theorem card_extendNonTaut {n : ℕ} {C : Finset (Literal (Fin n))} (hnt : LitSetNonTaut C) :
    (extendNonTaut C).card = n := by
  let U := Finset.univ.filter fun k : Fin n => (k, true) ∉ C ∧ (k, false) ∉ C
  have hdisj : Disjoint C (U.image fun k => (k, true)) := by
    rw [Finset.disjoint_left]
    intro ⟨k, b⟩ hC hI
    simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq] at hI
    obtain ⟨k', ⟨hnt', _⟩, rfl, rfl⟩ := hI
    exact hnt' hC
  have hcard_img : (U.image fun k : Fin n => (k, true)).card = U.card :=
    Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  have hcard_C : C.card = (C.image Prod.fst).card := by
    symm
    refine Finset.card_image_of_injOn ?_
    rintro ⟨k₁, b₁⟩ h₁ ⟨k₂, b₂⟩ h₂ heq
    dsimp only at heq
    subst heq
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd ⟨h₂, h₁⟩ (hnt k₁)
    · exact absurd ⟨h₁, h₂⟩ (hnt k₁)
    · rfl
  have hdisj2 : Disjoint (C.image Prod.fst) U := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    obtain ⟨⟨k', b⟩, hm, rfl⟩ := Finset.mem_image.1 h1
    have ⟨ht, hf⟩ := (Finset.mem_filter.1 h2).2
    cases b
    · exact hf hm
    · exact ht hm
  have hunion2 : C.image Prod.fst ∪ U = Finset.univ := by
    ext k
    simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    by_cases ht : (k, true) ∈ C
    · exact Or.inl ⟨(k, true), ht, rfl⟩
    · by_cases hf : (k, false) ∈ C
      · exact Or.inl ⟨(k, false), hf, rfl⟩
      · exact Or.inr ⟨ht, hf⟩
  calc (extendNonTaut C).card = C.card + (U.image fun k => (k, true)).card :=
        Finset.card_union_of_disjoint hdisj
    _ = (C.image Prod.fst).card + U.card := by rw [hcard_C, hcard_img]
    _ = (C.image Prod.fst ∪ U).card := (Finset.card_union_of_disjoint hdisj2).symm
    _ = n := by rw [hunion2, Finset.card_univ, Fintype.card_fin]

/-- Flipping coordinate `k` of a sign vector `f : Fin n → Bool` to `b`. -/
@[expose] def flipAt {n : ℕ} (f : Fin n → Bool) (k : Fin n) (b : Bool) : Fin n → Bool :=
  fun k' => if k' = k then b else f k'

theorem mem_signToLitSet_flipAt_self {n : ℕ} (f : Fin n → Bool) (k : Fin n) (b : Bool) :
    (k, b) ∈ signToLitSet (flipAt f k b) := by
  simp [flipAt]

theorem mem_signToLitSet_of_flipAt {n : ℕ} (f : Fin n → Bool) {k k' : Fin n} {b b' : Bool}
    (hne : (k', b') ≠ (k, b)) (h : (k', b') ∈ signToLitSet (flipAt f k b)) :
    (k', b') ∈ signToLitSet f := by
  rw [mem_signToLitSet] at h ⊢
  dsimp only [flipAt] at h
  by_cases hk : k' = k
  · subst hk
    simp only [↓reduceIte] at h
    cases h
    exact False.elim (hne rfl)
  · simpa [hk] using h

/-! ### Definition 16: admissible partial assignments -/

/-- **Definition 16**: A partial assignment `σ` to the variables of `REF_{s, t}^F` is *admissible*
with respect to `ρ` if it extends `ρ` and satisfies conditions (C1)–(C9). -/
@[expose] def IsAdmissible {n r s t : ℕ} (F : Fin r → Clause (Fin n))
    (hs : 1 ≤ s) (ht : 1 ≤ t) (ρ σ : RefPartialAssign n r s t) : Prop :=
  -- Extends `ρ`:
  Extends σ ρ ∧
  -- (C1) Every block is either completely set to a valid object or completely unset:
  (∀ (i : Fin s) (j : Fin t), isSetD σ i j ∨ isUnsetD σ i j) ∧
  (∀ (i : Fin (s - 1)) (j : Fin t), isSetV σ i j ∨ isUnsetV σ i j) ∧
  (∀ j : Fin t, isSetI σ j ∨ isUnsetI σ j) ∧
  (∀ (i : Fin (s - 1)) (j : Fin t), isSetL σ i j ∨ isUnsetL σ i j) ∧
  (∀ (i : Fin (s - 1)) (j : Fin t), isSetR σ i j ∨ isUnsetR σ i j) ∧
  -- (C2) If `L(i, j, ·)` or `R(i, j, ·)` is set to `j'`, then parent & child `D`-blocks are set:
  (∀ (i : Fin (s - 1)) (j j' : Fin t), isSetLTo σ i j j' →
    isSetD σ (finLevelSucc i) j ∧ isSetD σ (finLevelPred i) j') ∧
  (∀ (i : Fin (s - 1)) (j j' : Fin t), isSetRTo σ i j j' →
    isSetD σ (finLevelSucc i) j ∧ isSetD σ (finLevelPred i) j') ∧
  -- (C3) If `D(i, j)` is set, then `V(i, j)` (`i ≥ 1`) or `I(j)` (`i = 0`) is set:
  (∀ (i : Fin (s - 1)) (j : Fin t), isSetD σ (finLevelSucc i) j → isSetV σ i j) ∧
  (∀ j : Fin t, isSetD σ ⟨0, hs⟩ j → isSetI σ j) ∧
  -- (C4) Set `D`-clauses are non-tautological, have size `≥ min (s - 1 - i) n`, and if size `< n`
  -- then the pivot variable `V(i, j, ·)` does not occur in the clause:
  (∀ (i : Fin s) (j : Fin t) (C : Finset (Literal (Fin n))),
    isSetDTo σ i j C → LitSetNonTaut C ∧ min (s - 1 - i.val) n ≤ C.card) ∧
  (∀ (i : Fin (s - 1)) (j : Fin t) (C : Finset (Literal (Fin n))) (k : Fin n),
    isSetDTo σ (finLevelSucc i) j C → C.card < n → isSetVTo σ i j k →
      (k, true) ∉ C ∧ (k, false) ∉ C) ∧
  -- (C5) If `D(s - 1, t - 1, ·, ·)` is set, it is set to the empty clause:
  (∀ C : Finset (Literal (Fin n)),
    isSetDTo σ ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ C → C = ∅) ∧
  -- (C6) Clauses (1) satisfied when `D(0, j)` and `I(j)` are set:
  (∀ (j : Fin t) (C : Finset (Literal (Fin n))) (m : Fin r),
    isSetDTo σ ⟨0, hs⟩ j C → isSetITo σ j m → ∀ l ∈ F m, l ∈ C) ∧
  -- (C7) Clauses (3) and (4) satisfied:
  (∀ (i : Fin (s - 1)) (j j' : Fin t) (k : Fin n) (C' : Finset (Literal (Fin n))),
    isSetLTo σ i j j' → isSetVTo σ i j k → isSetDTo σ (finLevelPred i) j' C' → (k, true) ∈ C') ∧
  (∀ (i : Fin (s - 1)) (j j' : Fin t) (k : Fin n) (C' : Finset (Literal (Fin n))),
    isSetRTo σ i j j' → isSetVTo σ i j k → isSetDTo σ (finLevelPred i) j' C' → (k, false) ∈ C') ∧
  -- (C8) Clauses (5) and (6) satisfied:
  (∀ (i : Fin (s - 1)) (j j' : Fin t) (k : Fin n) (C C' : Finset (Literal (Fin n))),
    isSetLTo σ i j j' → isSetVTo σ i j k →
    isSetDTo σ (finLevelSucc i) j C → isSetDTo σ (finLevelPred i) j' C' →
    ∀ (k' : Fin n) (b : Bool), (k', b) ≠ (k, true) → (k', b) ∈ C' → (k', b) ∈ C) ∧
  (∀ (i : Fin (s - 1)) (j j' : Fin t) (k : Fin n) (C C' : Finset (Literal (Fin n))),
    isSetRTo σ i j j' → isSetVTo σ i j k →
    isSetDTo σ (finLevelSucc i) j C → isSetDTo σ (finLevelPred i) j' C' →
    ∀ (k' : Fin n) (b : Bool), (k', b) ≠ (k, false) → (k', b) ∈ C' → (k', b) ∈ C) ∧
  -- (C9) Partial injectivity of `h_{σ, i}`:
  (∀ (i : Fin (s - 1)) (j₁ j₂ j' : Fin t),
    (isSetLTo σ i j₁ j' → isSetLTo σ i j₂ j' → j₁ = j₂) ∧
    (isSetRTo σ i j₁ j' → isSetRTo σ i j₂ j' → j₁ = j₂) ∧
    ¬ (isSetLTo σ i j₁ j' ∧ isSetRTo σ i j₂ j'))

/-! ### Lemma 17: no clause in `REF_{s, t}^F ↾ ρ` is falsified by any admissible assignment -/

/-- No clause of `refFormula F s t` is falsified by any admissible partial assignment `σ`. -/
theorem lemma17_no_ref_clause_falsified {n r s t : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (F : Fin r → Clause (Fin n)) (ρ σ : RefPartialAssign n r s t)
    (hadm : IsAdmissible F hs ht ρ σ)
    {c : Clause (RefVar n r s t)} (hc : c ∈ refFormula F s t) :
    ¬ ClauseFalsifiedBy σ c := by
  intro hfals
  obtain ⟨_, hC1D, hC1V, hC1I, hC1L, hC1R, _, _, _, _, hC4a, _, hC5, hC6,
    hC7L, hC7R, hC8L, hC8R, _⟩ := hadm
  have h15 := mem_refFormula_iff.1 hc
  rcases h15 with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · -- (1) `[¬I(j, m), D(0, j, k, b)]` with `(k, b) ∈ F m`
    obtain ⟨hs', j, m, k, b, hmemF, rfl⟩ := mem_refClauses1.1 h1
    have hI := hfals (RefVar.I j m, false) (by simp)
    have hD := hfals (RefVar.D ⟨0, hs'⟩ j k b, true) (by simp)
    simp only [Bool.not_false, Bool.not_true] at hI hD
    rcases hC1I j with ⟨m', hm'⟩ | hunI
    · have hmeq : m = m' := by
        have := (hm' m).symm.trans hI
        simpa using this
      subst hmeq
      rcases hC1D ⟨0, hs⟩ j with ⟨C, hC⟩ | hunD
      · have hkb : (k, b) ∈ C := hC6 j C m hC hm' (k, b) hmemF
        have := (hC k b).symm.trans hD
        simp [hkb] at this
      · rw [hunD k b] at hD; exact nomatch hD
    · rw [hunI m] at hI; exact nomatch hI
  · -- (2) `[¬D(i, j, k, true), ¬D(i, j, k, false)]`
    obtain ⟨i, j, k, rfl⟩ := mem_refClauses2.1 h2
    have hDt := hfals (RefVar.D i j k true, false) (by simp)
    have hDf := hfals (RefVar.D i j k false, false) (by simp)
    simp only [Bool.not_false] at hDt hDf
    rcases hC1D i j with ⟨C, hC⟩ | hunD
    · have htC : (k, true) ∈ C := by
        have := (hC k true).symm.trans hDt; simpa using this
      have hfC : (k, false) ∈ C := by
        have := (hC k false).symm.trans hDf; simpa using this
      exact (hC4a i j C hC).1 k ⟨htC, hfC⟩
    · rw [hunD k true] at hDt; exact nomatch hDt
  · -- (3) `[¬L(i, j, j'), ¬V(i, j, k), D(i - 1, j', k, true)]`
    obtain ⟨i, j, j', k, rfl⟩ := mem_refClauses3.1 h3
    have hL := hfals (RefVar.L i j j', false) (by simp)
    have hV := hfals (RefVar.V i j k, false) (by simp)
    have hD := hfals (RefVar.D (finLevelPred i) j' k true, true) (by simp)
    simp only [Bool.not_false, Bool.not_true] at hL hV hD
    rcases hC1L i j with ⟨j₀, hj₀⟩ | hunL
    · have hj'eq : j' = j₀ := by have := (hj₀ j').symm.trans hL; simpa using this
      subst hj'eq
      rcases hC1V i j with ⟨k₀, hk₀⟩ | hunV
      · have hkeq : k = k₀ := by have := (hk₀ k).symm.trans hV; simpa using this
        subst hkeq
        rcases hC1D (finLevelPred i) j' with ⟨C', hC'⟩ | hunD
        · have hkC' := hC7L i j j' k C' hj₀ hk₀ hC'
          have := (hC' k true).symm.trans hD; simp [hkC'] at this
        · rw [hunD k true] at hD; exact nomatch hD
      · rw [hunV k] at hV; exact nomatch hV
    · rw [hunL j'] at hL; exact nomatch hL
  · -- (4) `[¬R(i, j, j'), ¬V(i, j, k), D(i - 1, j', k, false)]`
    obtain ⟨i, j, j', k, rfl⟩ := mem_refClauses4.1 h4
    have hR := hfals (RefVar.R i j j', false) (by simp)
    have hV := hfals (RefVar.V i j k, false) (by simp)
    have hD := hfals (RefVar.D (finLevelPred i) j' k false, true) (by simp)
    simp only [Bool.not_false, Bool.not_true] at hR hV hD
    rcases hC1R i j with ⟨j₀, hj₀⟩ | hunR
    · have hj'eq : j' = j₀ := by have := (hj₀ j').symm.trans hR; simpa using this
      subst hj'eq
      rcases hC1V i j with ⟨k₀, hk₀⟩ | hunV
      · have hkeq : k = k₀ := by have := (hk₀ k).symm.trans hV; simpa using this
        subst hkeq
        rcases hC1D (finLevelPred i) j' with ⟨C', hC'⟩ | hunD
        · have hkC' := hC7R i j j' k C' hj₀ hk₀ hC'
          have := (hC' k false).symm.trans hD; simp [hkC'] at this
        · rw [hunD k false] at hD; exact nomatch hD
      · rw [hunV k] at hV; exact nomatch hV
    · rw [hunR j'] at hR; exact nomatch hR
  · -- (5) `[¬L(i, j, j'), ¬V(i, j, k), ¬D(i - 1, j', k', b), D(i, j, k', b)]`
    obtain ⟨i, j, j', k, k', b, hne, rfl⟩ := mem_refClauses5.1 h5
    have hL := hfals (RefVar.L i j j', false) (by simp)
    have hV := hfals (RefVar.V i j k, false) (by simp)
    have hDc := hfals (RefVar.D (finLevelPred i) j' k' b, false) (by simp)
    have hDp := hfals (RefVar.D (finLevelSucc i) j k' b, true) (by simp)
    simp only [Bool.not_false, Bool.not_true] at hL hV hDc hDp
    rcases hC1L i j with ⟨j₀, hj₀⟩ | hunL
    · have hj'eq : j' = j₀ := by have := (hj₀ j').symm.trans hL; simpa using this
      subst hj'eq
      rcases hC1V i j with ⟨k₀, hk₀⟩ | hunV
      · have hkeq : k = k₀ := by have := (hk₀ k).symm.trans hV; simpa using this
        subst hkeq
        rcases hC1D (finLevelSucc i) j with ⟨C, hC⟩ | hunDp
        · rcases hC1D (finLevelPred i) j' with ⟨C', hC'⟩ | hunDc
          · have hmC' : (k', b) ∈ C' := by have := (hC' k' b).symm.trans hDc; simpa using this
            have hmC := hC8L i j j' k C C' hj₀ hk₀ hC hC' k' b hne hmC'
            have := (hC k' b).symm.trans hDp; simp [hmC] at this
          · rw [hunDc k' b] at hDc; exact nomatch hDc
        · rw [hunDp k' b] at hDp; exact nomatch hDp
      · rw [hunV k] at hV; exact nomatch hV
    · rw [hunL j'] at hL; exact nomatch hL
  · -- (6) `[¬R(i, j, j'), ¬V(i, j, k), ¬D(i - 1, j', k', b), D(i, j, k', b)]`
    obtain ⟨i, j, j', k, k', b, hne, rfl⟩ := mem_refClauses6.1 h6
    have hR := hfals (RefVar.R i j j', false) (by simp)
    have hV := hfals (RefVar.V i j k, false) (by simp)
    have hDc := hfals (RefVar.D (finLevelPred i) j' k' b, false) (by simp)
    have hDp := hfals (RefVar.D (finLevelSucc i) j k' b, true) (by simp)
    simp only [Bool.not_false, Bool.not_true] at hR hV hDc hDp
    rcases hC1R i j with ⟨j₀, hj₀⟩ | hunR
    · have hj'eq : j' = j₀ := by have := (hj₀ j').symm.trans hR; simpa using this
      subst hj'eq
      rcases hC1V i j with ⟨k₀, hk₀⟩ | hunV
      · have hkeq : k = k₀ := by have := (hk₀ k).symm.trans hV; simpa using this
        subst hkeq
        rcases hC1D (finLevelSucc i) j with ⟨C, hC⟩ | hunDp
        · rcases hC1D (finLevelPred i) j' with ⟨C', hC'⟩ | hunDc
          · have hmC' : (k', b) ∈ C' := by have := (hC' k' b).symm.trans hDc; simpa using this
            have hmC := hC8R i j j' k C C' hj₀ hk₀ hC hC' k' b hne hmC'
            have := (hC k' b).symm.trans hDp; simp [hmC] at this
          · rw [hunDc k' b] at hDc; exact nomatch hDc
        · rw [hunDp k' b] at hDp; exact nomatch hDp
      · rw [hunV k] at hV; exact nomatch hV
    · rw [hunR j'] at hR; exact nomatch hR
  · -- (7) `[¬D(s - 1, t - 1, k, b)]`
    obtain ⟨hs', ht', k, b, rfl⟩ := mem_refClauses7.1 h7
    have hD := hfals (RefVar.D ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ k b, false) (by simp)
    simp only [Bool.not_false] at hD
    rcases hC1D ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ with ⟨C, hC⟩ | hunD
    · have hCe := hC5 C hC
      subst hCe
      have := (hC k b).symm.trans hD; simp at this
    · rw [hunD k b] at hD; exact nomatch hD
  · -- (8) `⋁_k V(i, j, k)`
    obtain ⟨i, j, rfl⟩ := mem_refClauses8.1 h8
    have h0 := hfals (RefVar.V i j ⟨0, hn⟩, true)
      (List.mem_map.2 ⟨⟨0, hn⟩, List.mem_finRange _, rfl⟩)
    rcases hC1V i j with ⟨k₀, hk₀⟩ | hunV
    · have h1 := hfals (RefVar.V i j k₀, true) (List.mem_map.2 ⟨k₀, List.mem_finRange _, rfl⟩)
      rw [hk₀ k₀] at h1; simp at h1
    · rw [hunV ⟨0, hn⟩] at h0; exact nomatch h0
  · -- (9) `⋁_m I(j, m)`
    obtain ⟨j, rfl⟩ := mem_refClauses9.1 h9
    have h0 := hfals (RefVar.I j ⟨0, hr⟩, true)
      (List.mem_map.2 ⟨⟨0, hr⟩, List.mem_finRange _, rfl⟩)
    rcases hC1I j with ⟨m₀, hm₀⟩ | hunI
    · have h1 := hfals (RefVar.I j m₀, true) (List.mem_map.2 ⟨m₀, List.mem_finRange _, rfl⟩)
      rw [hm₀ m₀] at h1; simp at h1
    · rw [hunI ⟨0, hr⟩] at h0; exact nomatch h0
  · -- (10) `⋁_{j'} L(i, j, j')`
    obtain ⟨i, j, rfl⟩ := mem_refClauses10.1 h10
    have h0 := hfals (RefVar.L i j ⟨0, ht⟩, true)
      (List.mem_map.2 ⟨⟨0, ht⟩, List.mem_finRange _, rfl⟩)
    rcases hC1L i j with ⟨j₀, hj₀⟩ | hunL
    · have h1 := hfals (RefVar.L i j j₀, true) (List.mem_map.2 ⟨j₀, List.mem_finRange _, rfl⟩)
      rw [hj₀ j₀] at h1; simp at h1
    · rw [hunL ⟨0, ht⟩] at h0; exact nomatch h0
  · -- (11) `⋁_{j'} R(i, j, j')`
    obtain ⟨i, j, rfl⟩ := mem_refClauses11.1 h11
    have h0 := hfals (RefVar.R i j ⟨0, ht⟩, true)
      (List.mem_map.2 ⟨⟨0, ht⟩, List.mem_finRange _, rfl⟩)
    rcases hC1R i j with ⟨j₀, hj₀⟩ | hunR
    · have h1 := hfals (RefVar.R i j j₀, true) (List.mem_map.2 ⟨j₀, List.mem_finRange _, rfl⟩)
      rw [hj₀ j₀] at h1; simp at h1
    · rw [hunR ⟨0, ht⟩] at h0; exact nomatch h0
  · -- (12) `[¬V(i, j, k), ¬V(i, j, k')]`
    obtain ⟨i, j, k, k', hne, rfl⟩ := mem_refClauses12.1 h12
    have h1 := hfals (RefVar.V i j k, false) (by simp)
    have h2 := hfals (RefVar.V i j k', false) (by simp)
    simp only [Bool.not_false] at h1 h2
    rcases hC1V i j with ⟨k₀, hk₀⟩ | hunV
    · have e1 : k = k₀ := by have := (hk₀ k).symm.trans h1; simpa using this
      have e2 : k' = k₀ := by have := (hk₀ k').symm.trans h2; simpa using this
      exact hne (e1.trans e2.symm)
    · rw [hunV k] at h1; exact nomatch h1
  · -- (13) `[¬I(j, m), ¬I(j, m')]`
    obtain ⟨j, m, m', hne, rfl⟩ := mem_refClauses13.1 h13
    have h1 := hfals (RefVar.I j m, false) (by simp)
    have h2 := hfals (RefVar.I j m', false) (by simp)
    simp only [Bool.not_false] at h1 h2
    rcases hC1I j with ⟨m₀, hm₀⟩ | hunI
    · have e1 : m = m₀ := by have := (hm₀ m).symm.trans h1; simpa using this
      have e2 : m' = m₀ := by have := (hm₀ m').symm.trans h2; simpa using this
      exact hne (e1.trans e2.symm)
    · rw [hunI m] at h1; exact nomatch h1
  · -- (14) `[¬L(i, j, j'), ¬L(i, j, j'')]`
    obtain ⟨i, j, j', j'', hne, rfl⟩ := mem_refClauses14.1 h14
    have h1 := hfals (RefVar.L i j j', false) (by simp)
    have h2 := hfals (RefVar.L i j j'', false) (by simp)
    simp only [Bool.not_false] at h1 h2
    rcases hC1L i j with ⟨j₀, hj₀⟩ | hunL
    · have e1 : j' = j₀ := by have := (hj₀ j').symm.trans h1; simpa using this
      have e2 : j'' = j₀ := by have := (hj₀ j'').symm.trans h2; simpa using this
      exact hne (e1.trans e2.symm)
    · rw [hunL j'] at h1; exact nomatch h1
  · -- (15) `[¬R(i, j, j'), ¬R(i, j, j'')]`
    obtain ⟨i, j, j', j'', hne, rfl⟩ := mem_refClauses15.1 h15
    have h1 := hfals (RefVar.R i j j', false) (by simp)
    have h2 := hfals (RefVar.R i j j'', false) (by simp)
    simp only [Bool.not_false] at h1 h2
    rcases hC1R i j with ⟨j₀, hj₀⟩ | hunR
    · have e1 : j' = j₀ := by have := (hj₀ j').symm.trans h1; simpa using this
      have e2 : j'' = j₀ := by have := (hj₀ j'').symm.trans h2; simpa using this
      exact hne (e1.trans e2.symm)
    · rw [hunR j'] at h1; exact nomatch h1

/-- **Lemma 17**: No clause in `REF_{s, t}^F ↾ ρ` is falsified by any admissible assignment `σ`. -/
theorem lemma17_no_restricted_clause_falsified {n r s t : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (F : Fin r → Clause (Fin n)) (ρ σ : RefPartialAssign n r s t)
    (hadm : IsAdmissible F hs ht ρ σ)
    {c' : Clause (RefVar n r s t)} (hc' : c' ∈ (refFormula F s t).restrictBy ρ) :
    ¬ ClauseFalsifiedBy σ c' := by
  intro hfals
  obtain ⟨c, hc, hnsat, rfl⟩ := CNF.mem_restrictBy.1 hc'
  refine lemma17_no_ref_clause_falsified hn hr hs ht F ρ σ hadm hc ?_
  intro l hl
  cases hρ : ρ l.1 with
  | none =>
    exact hfals l (List.mem_filter.2 ⟨hl, by simp [hρ]⟩)
  | some b =>
    have hb : b = !l.2 := by
      cases hl2 : l.2 <;> cases b
      · exfalso; exact hnsat l hl (by simpa [hl2] using hρ)
      · rfl
      · rfl
      · exfalso; exact hnsat l hl (by simpa [hl2] using hρ)
    rw [← hb]
    exact hadm.1 l.1 b hρ

/-! ### Case-1 counterexamples to literal Lemma 18 under original Definition 10 and Lemma 13 -/

/-- Complete 2-variable unsatisfiable 2-CNF `F = {{x₀, x₁}, {x₀, ¬x₁}, {¬x₀, x₁}, {¬x₀, ¬x₁}}`
used to exhibit both Case-1 counterexamples to literal Lemma 18. -/
@[expose] def counterexampleF : Fin 4 → Clause (Fin 2)
  | ⟨0, _⟩ => [(0, true), (1, true)]
  | ⟨1, _⟩ => [(0, true), (1, false)]
  | ⟨2, _⟩ => [(0, false), (1, true)]
  | ⟨3, _⟩ => [(0, false), (1, false)]

/-- `counterexampleF` is genuinely unsatisfiable and every clause is non-tautological. -/
theorem counterexampleF_unsat_and_nonTaut :
    ¬ (cnfOfFamily counterexampleF).Satisfiable ∧
    ∀ m : Fin 4, Clause.IsNonTaut (counterexampleF m) := by
  constructor
  · rintro ⟨α, hα⟩
    have hall := (CNF.eval_eq_true_iff α (cnfOfFamily counterexampleF)).1 hα
    have h0 := hall (counterexampleF 0) (mem_cnfOfFamily.2 ⟨0, rfl⟩)
    have h1 := hall (counterexampleF 1) (mem_cnfOfFamily.2 ⟨1, rfl⟩)
    have h2 := hall (counterexampleF 2) (mem_cnfOfFamily.2 ⟨2, rfl⟩)
    have h3 := hall (counterexampleF 3) (mem_cnfOfFamily.2 ⟨3, rfl⟩)
    cases hα0 : α 0 <;> cases hα1 : α 1 <;>
      simp [counterexampleF, Clause.eval, Literal.eval, hα0, hα1] at h0 h1 h2 h3
  · intro m k
    fin_cases m <;> fin_cases k <;> simp [counterexampleF]

/-- Original-Definition-10 restriction with only two memberships: `(1, 0) ∈ A_{RL}` (with left
child `(0, 0)` and right child `(0, 1)`) and `(0, 0) ∈ A_D` set to the all-negative clause
`{¬x₀, ¬x₁}`. Satisfies literal Lemma 11 and Lemma 13 (top vertex unset, every component has `≤ 2`
memberships), yet admits no admissible extension. -/
@[expose] def counterexampleRhoAllNeg : RefPartialAssign 2 4 3 4
  | RefVar.L ⟨0, _⟩ ⟨0, _⟩ j' => some (decide (j' = 0))
  | RefVar.R ⟨0, _⟩ ⟨0, _⟩ j' => some (decide (j' = 1))
  | RefVar.D ⟨0, _⟩ ⟨0, _⟩ _ b => some (decide (b = false))
  | _ => none

/-- **Case-1 counterexample 1 to literal Lemma 18**: if step 1 of Definition 10 allows the
all-negative clause `{¬x₀, ¬x₁}` at a left child `(0, 0) ∈ A_D ∩ B₁` of `(1, 0) ∈ A_{RL}`, no
admissible assignment extending `ρ` exists (conditions (C2), (C3), and (C7) force `(k, true) ∈ C`
for some `k`). -/
theorem lemma18_counterexample_all_neg :
    ¬ ∃ σ : RefPartialAssign 2 4 3 4,
      IsAdmissible counterexampleF (by omega) (by omega) counterexampleRhoAllNeg σ := by
  rintro ⟨σ, hadm⟩
  obtain ⟨hext, _, _, _, _, _, hC2L, _, hC3V, _, _, _, _, _, hC7L, _, _, _, _⟩ := hadm
  have hL : isSetLTo σ ⟨0, by omega⟩ 0 0 := fun j' =>
    hext (RefVar.L ⟨0, by omega⟩ 0 j') (decide (j' = 0)) rfl
  have hD0 : isSetDTo σ ⟨0, by omega⟩ 0 {(0, false), (1, false)} := by
    intro k b
    have h := hext (RefVar.D ⟨0, by omega⟩ 0 k b) (decide (b = false)) rfl
    rw [h]
    fin_cases k <;> cases b <;> rfl
  have hD1 : isSetD σ (finLevelSucc ⟨0, by omega⟩) 0 := (hC2L ⟨0, by omega⟩ 0 0 hL).1
  obtain ⟨k, hk⟩ := hC3V ⟨0, by omega⟩ 0 hD1
  have hmem := hC7L ⟨0, by omega⟩ 0 0 k {(0, false), (1, false)} hL hk hD0
  fin_cases k <;> simp at hmem

/-- Original-Definition-10 restriction with only two memberships: `(1, 0) ∈ A_{RL}` (with left
child `(0, 0)` and right child `(0, 1)`) and `(0, 0) ∈ A_I \ A_D` set to `I(0) = 3` (pointing to
the all-negative clause `counterexampleF 3 = {¬x₀, ¬x₁}`). Satisfies literal Lemma 11 and Lemma 13
(only two memberships, top vertex unset), yet admits no admissible extension. -/
@[expose] def counterexampleRhoLevel1I : RefPartialAssign 2 4 3 4
  | RefVar.L ⟨0, _⟩ ⟨0, _⟩ j' => some (decide (j' = 0))
  | RefVar.R ⟨0, _⟩ ⟨0, _⟩ j' => some (decide (j' = 1))
  | RefVar.I ⟨0, _⟩ m => some (decide (m = 3))
  | _ => none

/-- **Case-1 counterexample 2 to literal Lemma 18**: without excluding `B₁ ∩ A_I`, a left child
`(0, 0) ∈ B₁ ∩ (A_I \ A_D)` with `I(0)` pointing to `{¬x₀, ¬x₁} ∈ F` satisfies literal Lemmas 11
and 13 (only two memberships) yet admits no admissible extension ((C2), (C3), (C4), (C6), and (C7)
force both `(k, false)` and `(k, true)` into the non-tautological clause `C_{0, 0}`). -/
theorem lemma18_counterexample_level1_I :
    ¬ ∃ σ : RefPartialAssign 2 4 3 4,
      IsAdmissible counterexampleF (by omega) (by omega) counterexampleRhoLevel1I σ := by
  rintro ⟨σ, hadm⟩
  obtain ⟨hext, _, _, _, _, _, hC2L, _, hC3V, _, hC4a, _, _, hC6, hC7L, _, _, _, _⟩ := hadm
  have hL : isSetLTo σ ⟨0, by omega⟩ 0 0 := fun j' =>
    hext (RefVar.L ⟨0, by omega⟩ 0 j') (decide (j' = 0)) rfl
  have hI0 : isSetITo σ 0 3 := fun m => hext (RefVar.I 0 m) (decide (m = 3)) rfl
  obtain ⟨hD1, ⟨C, hD0⟩⟩ := hC2L ⟨0, by omega⟩ 0 0 hL
  obtain ⟨k, hk⟩ := hC3V ⟨0, by omega⟩ 0 hD1
  have ht : (k, true) ∈ C := hC7L ⟨0, by omega⟩ 0 0 k C hL hk hD0
  have hf : (k, false) ∈ C := by
    have hsub := hC6 0 C 3 hD0 hI0
    fin_cases k
    · exact hsub (0, false) (by simp [counterexampleF])
    · exact hsub (1, false) (by simp [counterexampleF])
  exact (hC4a ⟨0, by omega⟩ 0 C hD0).1 k ⟨ht, hf⟩

/-! ### Repaired Lemma 18: existence of an admissible assignment under `GoodLemma13Repaired` -/

private theorem finLevelSucc_inj {s : ℕ} {i₁ i₂ : Fin (s - 1)}
    (h : finLevelSucc i₁ = finLevelSucc i₂) : i₁ = i₂ := by
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [val_finLevelSucc] at this
  omega

private theorem finLevelPred_inj {s : ℕ} {i₁ i₂ : Fin (s - 1)}
    (h : finLevelPred i₁ = finLevelPred i₂) : i₁ = i₂ := by
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [val_finLevelPred] at this
  omega

private theorem leftChild_unique_of_finLevelSucc {n r s t : ℕ} (ω : RestrictionSample n r s t)
    (M : ℕ) (hM : 2 * M ≤ t) {i i' : Fin (s - 1)} {jp jL jL' : Fin t}
    (hi : finLevelSucc i = finLevelSucc i') (h1 : ω.leftChild M hM i jp = some jL)
    (h2 : ω.leftChild M hM i' jp = some jL') : i' = i ∧ jL' = jL := by
  have heq : i' = i := (finLevelSucc_inj hi).symm
  subst heq
  exact ⟨rfl, Option.some.inj (h2.symm.trans h1)⟩

private theorem rightChild_unique_of_finLevelSucc {n r s t : ℕ} (ω : RestrictionSample n r s t)
    (M : ℕ) (hM : 2 * M ≤ t) {i i' : Fin (s - 1)} {jp jR jR' : Fin t}
    (hi : finLevelSucc i = finLevelSucc i') (h1 : ω.rightChild M hM i jp = some jR)
    (h2 : ω.rightChild M hM i' jp = some jR') : i' = i ∧ jR' = jR := by
  have heq : i' = i := (finLevelSucc_inj hi).symm
  subst heq
  exact ⟨rfl, Option.some.inj (h2.symm.trans h1)⟩

private theorem leftChild_unique_of_finLevelPred {n r s t : ℕ} (ω : RestrictionSample n r s t)
    (M : ℕ) (hM : 2 * M ≤ t) {i i' : Fin (s - 1)} {jp jp' jL : Fin t}
    (hi : finLevelPred i = finLevelPred i') (h1 : ω.leftChild M hM i jp = some jL)
    (h2 : ω.leftChild M hM i' jp' = some jL) : i' = i ∧ jp' = jp := by
  have heq : i' = i := (finLevelPred_inj hi).symm
  subst heq
  exact ⟨rfl, (ω.levelInj_injective M hM i' h2 h1).1⟩

private theorem rightChild_unique_of_finLevelPred {n r s t : ℕ} (ω : RestrictionSample n r s t)
    (M : ℕ) (hM : 2 * M ≤ t) {i i' : Fin (s - 1)} {jp jp' jR : Fin t}
    (hi : finLevelPred i = finLevelPred i') (h1 : ω.rightChild M hM i jp = some jR)
    (h2 : ω.rightChild M hM i' jp' = some jR) : i' = i ∧ jp' = jp := by
  have heq : i' = i := (finLevelPred_inj hi).symm
  subst heq
  exact ⟨rfl, (ω.levelInj_injective M hM i' h2 h1).1⟩

private noncomputable def lemma18PivV {n r s t : ℕ} (hn : 2 ≤ n) (M : ℕ) (hM : 2 * M ≤ t)
    (ω : RestrictionSample n r s t) (i : Fin (s - 1)) (j : Fin t) : Fin n := by
  classical
  exact if ω.aV i j = true then ω.valV i j
    else if hL : ∃ jL : Fin t, ω.leftChild M hM i j = some jL ∧
        ω.aD (finLevelPred i) jL = true then
      (ω.cD (finLevelPred i) hL.choose).2.1.choose
    else if hR : ∃ jR : Fin t, ω.rightChild M hM i j = some jR ∧
        ω.aD (finLevelPred i) jR = true then
      (ω.cD (finLevelPred i) hR.choose).2.2.choose
    else ⟨0, by omega⟩

private noncomputable def lemma18SignDGo {n r s t : ℕ} (hn : 2 ≤ n) (M : ℕ) (hM : 2 * M ≤ t)
    (ω : RestrictionSample n r s t) : ℕ → Fin s → Fin t → (Fin n → Bool)
  | 0, i, j => by
    classical
    exact if ω.aD i j = true then (ω.cD i j).1
      else if hL : ∃ (i' : Fin (s - 1)) (jL : Fin t), i = finLevelSucc i' ∧
          ω.leftChild M hM i' j = some jL ∧ ω.aD (finLevelPred i') jL = true then
        (ω.cD (finLevelPred hL.choose) hL.choose_spec.choose).1
      else if hR : ∃ (i' : Fin (s - 1)) (jR : Fin t), i = finLevelSucc i' ∧
          ω.rightChild M hM i' j = some jR ∧ ω.aD (finLevelPred i') jR = true then
        (ω.cD (finLevelPred hR.choose) hR.choose_spec.choose).1
      else fun _ => false
  | d + 1, i, j => by
    classical
    exact if ω.aD i j = true then (ω.cD i j).1
      else if hL : ∃ (i' : Fin (s - 1)) (jL : Fin t), i = finLevelSucc i' ∧
          ω.leftChild M hM i' j = some jL ∧ ω.aD (finLevelPred i') jL = true then
        (ω.cD (finLevelPred hL.choose) hL.choose_spec.choose).1
      else if hR : ∃ (i' : Fin (s - 1)) (jR : Fin t), i = finLevelSucc i' ∧
          ω.rightChild M hM i' j = some jR ∧ ω.aD (finLevelPred i') jR = true then
        (ω.cD (finLevelPred hR.choose) hR.choose_spec.choose).1
      else if hpL : ∃ (i' : Fin (s - 1)) (jp : Fin t), i = finLevelPred i' ∧
          ω.leftChild M hM i' jp = some j then
        flipAt (lemma18SignDGo hn M hM ω d (finLevelSucc hpL.choose) hpL.choose_spec.choose)
          (lemma18PivV hn M hM ω hpL.choose hpL.choose_spec.choose) true
      else if hpR : ∃ (i' : Fin (s - 1)) (jp : Fin t), i = finLevelPred i' ∧
          ω.rightChild M hM i' jp = some j then
        flipAt (lemma18SignDGo hn M hM ω d (finLevelSucc hpR.choose) hpR.choose_spec.choose)
          (lemma18PivV hn M hM ω hpR.choose hpR.choose_spec.choose) false
      else fun _ => false

private noncomputable def lemma18SignD {n r s t : ℕ} (hn : 2 ≤ n) (M : ℕ) (hM : 2 * M ≤ t)
    (ω : RestrictionSample n r s t) (i : Fin s) (j : Fin t) : Fin n → Bool :=
  lemma18SignDGo hn M hM ω (s - 1 - i.val) i j

private def lemma18ActiveD {n r s t : ℕ} (M : ℕ) (hM : 2 * M ≤ t)
    (ω : RestrictionSample n r s t) (i : Fin s) (j : Fin t) : Prop :=
  ω.aD i j = true ∨
  (∃ i' : Fin (s - 1), i = finLevelSucc i' ∧ (ω.leftChild M hM i' j).isSome) ∨
  (∃ i' : Fin (s - 1), i = finLevelPred i' ∧ ω.inBSet M hM i' j)

private noncomputable def lemma18Sigma0 {n r s t : ℕ}
    (hs : 2 ≤ s) (hn : 2 ≤ n)
    (F : Fin r → Clause (Fin n)) (hunsat : ¬ (cnfOfFamily F).Satisfiable)
    (M : ℕ) (hM : 2 * M ≤ t) (ω : RestrictionSample n r s t) : RefPartialAssign n r s t := by
  classical
  exact fun v =>
    match v with
    | RefVar.D i j k b =>
        if lemma18ActiveD M hM ω i j then
          some (decide (lemma18SignD hn M hM ω i j k = b))
        else none
    | RefVar.V i j k =>
        if ω.aV i j = true ∨ lemma18ActiveD M hM ω (finLevelSucc i) j then
          some (decide (k = lemma18PivV hn M hM ω i j))
        else none
    | RefVar.I j m =>
        if ω.aI j = true ∧ ω.aD ⟨0, by omega⟩ j = false then
          some (decide (m = ω.valI j))
        else if lemma18ActiveD M hM ω ⟨0, by omega⟩ j then
          some (decide (m = (exists_clause_subset_of_unsat F hunsat
            (nonTaut_signToLitSet (lemma18SignD hn M hM ω ⟨0, by omega⟩ j))
            (card_signToLitSet _)).choose))
        else none
    | RefVar.L i j j' => ω.toPartialAssign (by omega) M hM (RefVar.L i j j')
    | RefVar.R i j j' => ω.toPartialAssign (by omega) M hM (RefVar.R i j j')

/-- **Repaired Lemma 18**: Under `GoodLemma13Repaired` (which excludes `(s - 1, t - 1)`, forbids
connected triples with `≥ 3` memberships, and ensures `B₁ ∩ A_I = ∅`) and non-constant `A_D`
clauses (`NonConstSign n`), for any unsatisfiable CNF `F`, there exists an admissible assignment
`σ₀` extending `ω.toPartialAssign`. -/
theorem lemma18_exists_admissible {n r s t : ℕ}
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hn : 2 ≤ n)
    (F : Fin r → Clause (Fin n)) (hunsat : ¬ (cnfOfFamily F).Satisfiable)
    (M : ℕ) (hM : 2 * M ≤ t)
    (ω : RestrictionSample n r s t)
    (h13 : ω.GoodLemma13Repaired hs (by omega) M hM) :
    ∃ σ₀ : RefPartialAssign n r s t,
      IsAdmissible F (by omega) (by omega) (ω.toPartialAssign (by omega) M hM) σ₀ := by
  classical
  obtain ⟨htopD, htopRL, htopV, ⟨hNB1, hNB2a, hNB2b, hNB3a, hNB3b⟩, hB1I⟩ := h13
  let k₀ : Fin n := ⟨0, by omega⟩
  let pivV := lemma18PivV hn M hM ω
  let signD := lemma18SignD hn M hM ω
  let activeD := lemma18ActiveD M hM ω
  let clauseIdxOf (f : Fin n → Bool) : Fin r :=
    (exists_clause_subset_of_unsat F hunsat (nonTaut_signToLitSet f) (card_signToLitSet f)).choose
  have hclauseIdxOf : ∀ (f : Fin n → Bool), ∀ l ∈ F (clauseIdxOf f), l ∈ signToLitSet f :=
    fun f => (exists_clause_subset_of_unsat F hunsat
      (nonTaut_signToLitSet f) (card_signToLitSet f)).choose_spec
  let σ₀ := lemma18Sigma0 hs hn F hunsat M hM ω
  -- Key property 1: `signD i j` equals `(ω.cD i j).1` whenever `ω.aD i j = true`:
  have hsignD_aD : ∀ (i : Fin s) (j : Fin t), ω.aD i j = true → signD i j = (ω.cD i j).1 := by
    intro i j haD
    dsimp only [signD, lemma18SignD]
    cases h : s - 1 - i.val <;> simp [lemma18SignDGo, haD]
  -- Key property 2: `(s - 1, t - 1)` is NOT `activeD`:
  have hnot_active_top : ¬ activeD ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ := by
    rintro (h1 | ⟨i', hi', hL⟩ | ⟨i', hi', _⟩)
    · rw [htopD] at h1; exact Bool.noConfusion h1
    · have hi'eq : i' = ⟨s - 2, by omega⟩ := by
        apply Fin.ext
        have hval := congrArg Fin.val hi'
        simp only [val_finLevelSucc] at hval
        change i'.val = s - 2
        omega
      rw [hi'eq, ω.leftChild_eq_none_of_aRL_false M hM htopRL] at hL
      simp at hL
    · have hval := congrArg Fin.val hi'
      simp only [val_finLevelPred] at hval
      omega
  -- Key property 3: if `ω.aI j = true ∧ ω.aD 0 j = false`, then `¬ activeD 0 j`:
  have hnot_active_I : ∀ j : Fin t, ω.aI j = true → ω.aD ⟨0, by omega⟩ j = false →
      ¬ activeD ⟨0, by omega⟩ j := by
    intro j haI haD hact
    rcases hact with h1 | ⟨i', hi', _⟩ | ⟨i', hi', hB⟩
    · rw [haD] at h1; exact Bool.noConfusion h1
    · have hval := congrArg Fin.val hi'
      simp only [val_finLevelSucc] at hval
      omega
    · have hi'0 : i' = ⟨0, by omega⟩ := by
        apply Fin.ext
        have hval := congrArg Fin.val hi'
        simp only [val_finLevelPred] at hval
        change i'.val = 0
        omega
      rw [hi'0] at hB
      have hfalse := hB1I j hB
      rw [haI] at hfalse
      exact Bool.noConfusion hfalse
  -- Key property 4: edge compatibility (`(C7)` and `(C8)`) for `leftChild` and `rightChild`:
  have hedge_L : ∀ (i : Fin (s - 1)) (jp jL : Fin t),
      ω.leftChild M hM i jp = some jL →
      (pivV i jp, true) ∈ signToLitSet (signD (finLevelPred i) jL) ∧
      ∀ (k' : Fin n) (b : Bool), (k', b) ≠ (pivV i jp, true) →
        (k', b) ∈ signToLitSet (signD (finLevelPred i) jL) →
        (k', b) ∈ signToLitSet (signD (finLevelSucc i) jp) := by
    intro i jp jL hL
    by_cases haDL : ω.aD (finLevelPred i) jL = true
    · have hpaD : ω.aD (finLevelSucc i) jp = false := by
        cases h : ω.aD (finLevelSucc i) jp
        · rfl
        · exfalso; exact hNB2b i jL jp (Or.inl hL) (Or.inl h) .D haDL
      have hpaV : ω.aV i jp = false := by
        cases h : ω.aV i jp
        · rfl
        · exfalso; exact hNB2b i jL jp (Or.inl hL) (Or.inr h) .D haDL
      have hexL : ∃ jL' : Fin t, ω.leftChild M hM i jp = some jL' ∧
          ω.aD (finLevelPred i) jL' = true := ⟨jL, hL, haDL⟩
      have hch_L : hexL.choose = jL := Option.some.inj (hexL.choose_spec.1.symm.trans hL)
      have hpiv : (ω.cD (finLevelPred i) jL).1 (pivV i jp) = true := by
        dsimp only [pivV, lemma18PivV]
        simp only [hpaV, Bool.false_eq_true, ↓reduceIte, hexL, ↓reduceDIte]
        have hspec := (ω.cD (finLevelPred i) hexL.choose).2.1.choose_spec
        simpa [hch_L] using hspec
      have hsignL : signD (finLevelPred i) jL = (ω.cD (finLevelPred i) jL).1 :=
        hsignD_aD _ _ haDL
      have hsignP : signD (finLevelSucc i) jp = (ω.cD (finLevelPred i) jL).1 := by
        have hexP : ∃ (i' : Fin (s - 1)) (jL' : Fin t), finLevelSucc i = finLevelSucc i' ∧
            ω.leftChild M hM i' jp = some jL' ∧ ω.aD (finLevelPred i') jL' = true :=
          ⟨i, jL, rfl, hL, haDL⟩
        obtain ⟨hi'_eq, hj'_eq⟩ := leftChild_unique_of_finLevelSucc ω M hM
          hexP.choose_spec.choose_spec.1 hL hexP.choose_spec.choose_spec.2.1
        dsimp only [signD, lemma18SignD]
        cases h : s - 1 - (finLevelSucc i).val <;>
          simp only [lemma18SignDGo, hpaD, Bool.false_eq_true, ↓reduceIte, hexP, ↓reduceDIte]
        · exact congrArg Subtype.val
            (congr (congrArg (fun a => ω.cD (finLevelPred a)) hi'_eq) hj'_eq)
        · exact congrArg Subtype.val
            (congr (congrArg (fun a => ω.cD (finLevelPred a)) hi'_eq) hj'_eq)
      rw [hsignL, hsignP]
      exact ⟨by simpa [mem_signToLitSet] using hpiv, fun _ _ _ hm => hm⟩
    · have hhaDL : ω.aD (finLevelPred i) jL = false := by
        cases h : ω.aD (finLevelPred i) jL
        · rfl
        · exact absurd h haDL
      have hd_eq : s - 1 - (finLevelPred i).val = (s - 1 - (finLevelSucc i).val) + 1 := by
        simp only [val_finLevelPred, val_finLevelSucc]; omega
      have hnoGrandL : ¬ ∃ (i' : Fin (s - 1)) (jLL : Fin t), finLevelPred i = finLevelSucc i' ∧
          ω.leftChild M hM i' jL = some jLL ∧ ω.aD (finLevelPred i') jLL = true := by
        rintro ⟨i', jLL, hieq, hLL, haDLL⟩
        have hval : i.val = i'.val + 1 := by
          have := congrArg Fin.val hieq
          simp only [val_finLevelPred, val_finLevelSucc] at this
          exact this
        exact hNB3a i i' hval jp jL jLL (Or.inl hL) (Or.inl hLL) .D haDLL
      have hnoGrandR : ¬ ∃ (i' : Fin (s - 1)) (jLR : Fin t), finLevelPred i = finLevelSucc i' ∧
          ω.rightChild M hM i' jL = some jLR ∧ ω.aD (finLevelPred i') jLR = true := by
        rintro ⟨i', jLR, hieq, hLR, haDLR⟩
        have hval : i.val = i'.val + 1 := by
          have := congrArg Fin.val hieq
          simp only [val_finLevelPred, val_finLevelSucc] at this
          exact this
        exact hNB3a i i' hval jp jL jLR (Or.inl hL) (Or.inr hLR) .D haDLR
      have hexParL : ∃ (i' : Fin (s - 1)) (jp' : Fin t), finLevelPred i = finLevelPred i' ∧
          ω.leftChild M hM i' jp' = some jL := ⟨i, jp, rfl, hL⟩
      obtain ⟨hi'_eq, hjp'_eq⟩ := leftChild_unique_of_finLevelPred ω M hM
        hexParL.choose_spec.choose_spec.1 hL hexParL.choose_spec.choose_spec.2
      have hsignL : signD (finLevelPred i) jL =
          flipAt (signD (finLevelSucc i) jp) (pivV i jp) true := by
        dsimp only [signD, lemma18SignD]
        rw [hd_eq]
        simp only [lemma18SignDGo, hhaDL, Bool.false_eq_true, ↓reduceIte, hnoGrandL, hnoGrandR,
          hexParL, ↓reduceDIte]
        have hf1 : lemma18SignDGo hn M hM ω (s - 1 - (finLevelSucc i).val)
            (finLevelSucc hexParL.choose) hexParL.choose_spec.choose =
            lemma18SignDGo hn M hM ω (s - 1 - (finLevelSucc i).val) (finLevelSucc i) jp :=
          congr (congrArg (fun a => lemma18SignDGo hn M hM ω (s - 1 - (finLevelSucc i).val)
            (finLevelSucc a)) hi'_eq) hjp'_eq
        have hf2 : lemma18PivV hn M hM ω hexParL.choose hexParL.choose_spec.choose = pivV i jp :=
          congr (congrArg (lemma18PivV hn M hM ω) hi'_eq) hjp'_eq
        rw [hf1, hf2]
      rw [hsignL]
      exact ⟨mem_signToLitSet_flipAt_self _ _ _,
        fun k' b hne hm => mem_signToLitSet_of_flipAt _ hne hm⟩
  have hedge_R : ∀ (i : Fin (s - 1)) (jp jR : Fin t),
      ω.rightChild M hM i jp = some jR →
      (pivV i jp, false) ∈ signToLitSet (signD (finLevelPred i) jR) ∧
      ∀ (k' : Fin n) (b : Bool), (k', b) ≠ (pivV i jp, false) →
        (k', b) ∈ signToLitSet (signD (finLevelPred i) jR) →
        (k', b) ∈ signToLitSet (signD (finLevelSucc i) jp) := by
    intro i jp jR hR
    by_cases haDR : ω.aD (finLevelPred i) jR = true
    · have hpaD : ω.aD (finLevelSucc i) jp = false := by
        cases h : ω.aD (finLevelSucc i) jp
        · rfl
        · exfalso; exact hNB2b i jR jp (Or.inr hR) (Or.inl h) .D haDR
      have hpaV : ω.aV i jp = false := by
        cases h : ω.aV i jp
        · rfl
        · exfalso; exact hNB2b i jR jp (Or.inr hR) (Or.inr h) .D haDR
      have hnoL : ¬ ∃ jL : Fin t, ω.leftChild M hM i jp = some jL ∧
          ω.aD (finLevelPred i) jL = true := by
        rintro ⟨jL, hL, haDL⟩
        have hne : jL ≠ jR := fun heq => by
          subst heq
          have h := (ω.levelInj_injective M hM i hL hR).2
          exact Bool.noConfusion h
        exact hNB3b i jp jL jR hne (Or.inl ⟨hL, hR⟩) .D .D ⟨haDL, haDR⟩
      have hexR : ∃ jR' : Fin t, ω.rightChild M hM i jp = some jR' ∧
          ω.aD (finLevelPred i) jR' = true := ⟨jR, hR, haDR⟩
      have hch_R : hexR.choose = jR := Option.some.inj (hexR.choose_spec.1.symm.trans hR)
      have hpiv : (ω.cD (finLevelPred i) jR).1 (pivV i jp) = false := by
        dsimp only [pivV, lemma18PivV]
        simp only [hpaV, Bool.false_eq_true, ↓reduceIte, hnoL, hexR, ↓reduceDIte]
        have hspec := (ω.cD (finLevelPred i) hexR.choose).2.2.choose_spec
        simpa [hch_R] using hspec
      have hsignR : signD (finLevelPred i) jR = (ω.cD (finLevelPred i) jR).1 :=
        hsignD_aD _ _ haDR
      have hnoPL : ¬ ∃ (i' : Fin (s - 1)) (jL' : Fin t), finLevelSucc i = finLevelSucc i' ∧
          ω.leftChild M hM i' jp = some jL' ∧ ω.aD (finLevelPred i') jL' = true := by
        rintro ⟨i', jL', hieq, hL', haDL'⟩
        have hi'eq : i' = i := (finLevelSucc_inj hieq).symm
        rw [hi'eq] at hL' haDL'
        exact hnoL ⟨jL', hL', haDL'⟩
      have hsignP : signD (finLevelSucc i) jp = (ω.cD (finLevelPred i) jR).1 := by
        have hexP : ∃ (i' : Fin (s - 1)) (jR' : Fin t), finLevelSucc i = finLevelSucc i' ∧
            ω.rightChild M hM i' jp = some jR' ∧ ω.aD (finLevelPred i') jR' = true :=
          ⟨i, jR, rfl, hR, haDR⟩
        obtain ⟨hi'_eq, hj'_eq⟩ := rightChild_unique_of_finLevelSucc ω M hM
          hexP.choose_spec.choose_spec.1 hR hexP.choose_spec.choose_spec.2.1
        dsimp only [signD, lemma18SignD]
        cases h : s - 1 - (finLevelSucc i).val <;>
          simp only [lemma18SignDGo, hpaD, Bool.false_eq_true, ↓reduceIte, hnoPL, hexP, ↓reduceDIte]
        · exact congrArg Subtype.val
            (congr (congrArg (fun a => ω.cD (finLevelPred a)) hi'_eq) hj'_eq)
        · exact congrArg Subtype.val
            (congr (congrArg (fun a => ω.cD (finLevelPred a)) hi'_eq) hj'_eq)
      rw [hsignR, hsignP]
      exact ⟨by simpa [mem_signToLitSet] using hpiv, fun _ _ _ hm => hm⟩
    · have hhaDR : ω.aD (finLevelPred i) jR = false := by
        cases h : ω.aD (finLevelPred i) jR
        · rfl
        · exact absurd h haDR
      have hd_eq : s - 1 - (finLevelPred i).val = (s - 1 - (finLevelSucc i).val) + 1 := by
        simp only [val_finLevelPred, val_finLevelSucc]; omega
      have hnoGrandL : ¬ ∃ (i' : Fin (s - 1)) (jRL : Fin t), finLevelPred i = finLevelSucc i' ∧
          ω.leftChild M hM i' jR = some jRL ∧ ω.aD (finLevelPred i') jRL = true := by
        rintro ⟨i', jRL, hieq, hRL, haDRL⟩
        have hval : i.val = i'.val + 1 := by
          have := congrArg Fin.val hieq
          simp only [val_finLevelPred, val_finLevelSucc] at this
          exact this
        exact hNB3a i i' hval jp jR jRL (Or.inr hR) (Or.inl hRL) .D haDRL
      have hnoGrandR : ¬ ∃ (i' : Fin (s - 1)) (jRR : Fin t), finLevelPred i = finLevelSucc i' ∧
          ω.rightChild M hM i' jR = some jRR ∧ ω.aD (finLevelPred i') jRR = true := by
        rintro ⟨i', jRR, hieq, hRR, haDRR⟩
        have hval : i.val = i'.val + 1 := by
          have := congrArg Fin.val hieq
          simp only [val_finLevelPred, val_finLevelSucc] at this
          exact this
        exact hNB3a i i' hval jp jR jRR (Or.inr hR) (Or.inr hRR) .D haDRR
      have hnoParL : ¬ ∃ (i' : Fin (s - 1)) (jp' : Fin t), finLevelPred i = finLevelPred i' ∧
          ω.leftChild M hM i' jp' = some jR := by
        rintro ⟨i', jp', hieq, hL'⟩
        have hi'eq : i' = i := (finLevelPred_inj hieq).symm
        rw [hi'eq] at hL'
        exact Bool.noConfusion (ω.levelInj_injective M hM i hL' hR).2
      have hexParR : ∃ (i' : Fin (s - 1)) (jp' : Fin t), finLevelPred i = finLevelPred i' ∧
          ω.rightChild M hM i' jp' = some jR := ⟨i, jp, rfl, hR⟩
      obtain ⟨hi'_eq, hjp'_eq⟩ := rightChild_unique_of_finLevelPred ω M hM
        hexParR.choose_spec.choose_spec.1 hR hexParR.choose_spec.choose_spec.2
      have hsignR : signD (finLevelPred i) jR =
          flipAt (signD (finLevelSucc i) jp) (pivV i jp) false := by
        dsimp only [signD, lemma18SignD]
        rw [hd_eq]
        simp only [lemma18SignDGo, hhaDR, Bool.false_eq_true, ↓reduceIte, hnoGrandL, hnoGrandR,
          hnoParL, hexParR, ↓reduceDIte]
        have hf1 : lemma18SignDGo hn M hM ω (s - 1 - (finLevelSucc i).val)
            (finLevelSucc hexParR.choose) hexParR.choose_spec.choose =
            lemma18SignDGo hn M hM ω (s - 1 - (finLevelSucc i).val) (finLevelSucc i) jp :=
          congr (congrArg (fun a => lemma18SignDGo hn M hM ω (s - 1 - (finLevelSucc i).val)
            (finLevelSucc a)) hi'_eq) hjp'_eq
        have hf2 : lemma18PivV hn M hM ω hexParR.choose hexParR.choose_spec.choose = pivV i jp :=
          congr (congrArg (lemma18PivV hn M hM ω) hi'_eq) hjp'_eq
        rw [hf1, hf2]
      rw [hsignR]
      exact ⟨mem_signToLitSet_flipAt_self _ _ _,
        fun k' b hne hm => mem_signToLitSet_of_flipAt _ hne hm⟩
  -- Helper characterizations of `isSet*` on `σ₀`:
  have hisD : ∀ i j C, isSetDTo σ₀ i j C → activeD i j ∧ C = signToLitSet (signD i j) := by
    intro i j C hC
    by_cases hact : activeD i j
    · refine ⟨hact, ?_⟩
      have hC' : isSetDTo σ₀ i j (signToLitSet (signD i j)) := fun k b => by
        simp only [σ₀, lemma18Sigma0, activeD, signD] at *
        simp [hact, mem_signToLitSet]
      exact isSetDTo_unique hC hC'
    · exfalso
      have h0 := hC k₀ false
      simp only [σ₀, lemma18Sigma0] at h0
      rw [ite_eq_right hact] at h0
      exact nomatch h0
  have hisV : ∀ i j k, isSetVTo σ₀ i j k → k = pivV i j := by
    intro i j k hk
    by_cases h : ω.aV i j = true ∨ activeD (finLevelSucc i) j
    · have hk' : isSetVTo σ₀ i j (pivV i j) := fun k' => by
        simp only [σ₀, lemma18Sigma0, pivV]
        exact ite_eq_left h
      exact isSetVTo_unique hk hk'
    · exfalso
      have h0 := hk k₀
      simp only [σ₀, lemma18Sigma0] at h0
      rw [ite_eq_right h] at h0
      exact nomatch h0
  have hisL : ∀ i j j', isSetLTo σ₀ i j j' → ω.leftChild M hM i j = some j' := by
    intro i j j' hL
    cases h : ω.leftChild M hM i j with
    | none =>
      have h0 := hL j'
      have hun := ω.toPartialAssign_L_unset (hs := by omega) (M := M) (hM := hM) h j'
      change ω.toPartialAssign (by omega) M hM (RefVar.L i j j') = some (decide (j' = j')) at h0
      rw [hun] at h0; exact nomatch h0
    | some j₀ =>
      have hset := ω.toPartialAssign_L_set (hs := by omega) (M := M) (hM := hM) h
      have heq : j' = j₀ := isSetLTo_unique hL hset
      rw [heq]
  have hisR : ∀ i j j', isSetRTo σ₀ i j j' → ω.rightChild M hM i j = some j' := by
    intro i j j' hR
    cases h : ω.rightChild M hM i j with
    | none =>
      have h0 := hR j'
      have hun := ω.toPartialAssign_R_unset (hs := by omega) (M := M) (hM := hM) h j'
      change ω.toPartialAssign (by omega) M hM (RefVar.R i j j') = some (decide (j' = j')) at h0
      rw [hun] at h0; exact nomatch h0
    | some j₀ =>
      have hset := ω.toPartialAssign_R_set (hs := by omega) (M := M) (hM := hM) h
      have heq : j' = j₀ := isSetRTo_unique hR hset
      rw [heq]
  -- Now verify all conditions of `IsAdmissible F _ _ ρ σ₀`:
  refine ⟨σ₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Extends `ρ`
    intro v b hv
    cases v with
    | D i j k b' =>
      cases haD : ω.aD i j with
      | false =>
        rw [ω.toPartialAssign_D_unset (hs := by omega) (M := M) (hM := hM) haD k b'] at hv
        exact nomatch hv
      | true =>
        have hact : activeD i j := Or.inl haD
        have hρ := ω.toPartialAssign_D_set (hs := by omega) (M := M) (hM := hM) haD k b'
        rw [hρ] at hv
        simp only [σ₀, lemma18Sigma0]
        rw [ite_eq_left hact]
        have hs' : lemma18SignD hn M hM ω i j = (ω.cD i j).1 := hsignD_aD i j haD
        rw [hs']
        simpa [mem_signToLitSet] using hv
    | V i j k =>
      cases haV : ω.aV i j with
      | false =>
        rw [ω.toPartialAssign_V_unset (hs := by omega) (M := M) (hM := hM) haV k] at hv
        exact nomatch hv
      | true =>
        have hρ := ω.toPartialAssign_V_set (hs := by omega) (M := M) (hM := hM) haV k
        rw [hρ] at hv
        simp only [σ₀, lemma18Sigma0]
        rw [ite_eq_left (Or.inl haV)]
        have hpv : lemma18PivV hn M hM ω i j = ω.valV i j := by
          dsimp only [lemma18PivV]; exact ite_eq_left haV
        rw [hpv]; exact hv
    | I j m =>
      by_cases hI : ω.aI j = true ∧ ω.aD ⟨0, by omega⟩ j = false
      · have hρ := ω.toPartialAssign_I_set (hs := by omega) (M := M) (hM := hM) hI.1 hI.2 m
        rw [hρ] at hv
        simp only [σ₀, lemma18Sigma0]
        rw [ite_eq_left hI]
        exact hv
      · have hun : ω.aI j = false ∨ ω.aD ⟨0, by omega⟩ j = true := by
          cases h1 : ω.aI j
          · exact Or.inl rfl
          · cases h2 : ω.aD ⟨0, by omega⟩ j
            · exact absurd ⟨h1, h2⟩ hI
            · exact Or.inr rfl
        rw [ω.toPartialAssign_I_unset (hs := by omega) (M := M) (hM := hM) hun m] at hv
        exact nomatch hv
    | L i j j' => exact hv
    | R i j j' => exact hv
  · -- (C1) D
    intro i j
    by_cases hact : activeD i j
    · refine Or.inl ⟨signToLitSet (signD i j), fun k b => ?_⟩
      simp only [σ₀, lemma18Sigma0, mem_signToLitSet]
      exact ite_eq_left hact
    · refine Or.inr fun k b => ?_
      simp only [σ₀, lemma18Sigma0]
      exact ite_eq_right hact
  · -- (C1) V
    intro i j
    by_cases h : ω.aV i j = true ∨ activeD (finLevelSucc i) j
    · refine Or.inl ⟨pivV i j, fun k => ?_⟩
      simp only [σ₀, lemma18Sigma0, pivV]
      exact ite_eq_left h
    · refine Or.inr fun k => ?_
      simp only [σ₀, lemma18Sigma0]
      exact ite_eq_right h
  · -- (C1) I
    intro j
    by_cases hI : ω.aI j = true ∧ ω.aD ⟨0, by omega⟩ j = false
    · refine Or.inl ⟨ω.valI j, fun m => ?_⟩
      simp only [σ₀, lemma18Sigma0]
      exact ite_eq_left hI
    · by_cases hact : activeD ⟨0, by omega⟩ j
      · refine Or.inl ⟨clauseIdxOf (signD ⟨0, by omega⟩ j), fun m => ?_⟩
        simp only [σ₀, lemma18Sigma0, clauseIdxOf, signD]
        rw [ite_eq_right hI, ite_eq_left hact]
      · refine Or.inr fun m => ?_
        simp only [σ₀, lemma18Sigma0]
        rw [ite_eq_right hI, ite_eq_right hact]
  · -- (C1) L
    intro i j
    cases h : ω.leftChild M hM i j with
    | none =>
      exact Or.inr (ω.toPartialAssign_L_unset (hs := by omega) (M := M) (hM := hM) h)
    | some j₀ =>
      exact Or.inl ⟨j₀, ω.toPartialAssign_L_set (hs := by omega) (M := M) (hM := hM) h⟩
  · -- (C1) R
    intro i j
    cases h : ω.rightChild M hM i j with
    | none =>
      exact Or.inr (ω.toPartialAssign_R_unset (hs := by omega) (M := M) (hM := hM) h)
    | some j₀ =>
      exact Or.inl ⟨j₀, ω.toPartialAssign_R_set (hs := by omega) (M := M) (hM := hM) h⟩
  · -- (C2) L
    intro i j j' hL
    have hLc := hisL i j j' hL
    have hp : activeD (finLevelSucc i) j := Or.inr (Or.inl ⟨i, rfl, by simp [hLc]⟩)
    have hc : activeD (finLevelPred i) j' := Or.inr (Or.inr ⟨i, rfl, ⟨j, Or.inl hLc⟩⟩)
    exact ⟨⟨signToLitSet (signD (finLevelSucc i) j), fun k b => by
        simp only [σ₀, lemma18Sigma0, mem_signToLitSet]; exact ite_eq_left hp⟩,
      ⟨signToLitSet (signD (finLevelPred i) j'), fun k b => by
        simp only [σ₀, lemma18Sigma0, mem_signToLitSet]; exact ite_eq_left hc⟩⟩
  · -- (C2) R
    intro i j j' hR
    have hRc := hisR i j j' hR
    have hLsome : (ω.leftChild M hM i j).isSome :=
      (ω.leftChild_isSome_iff_rightChild_isSome M hM i j).2 (by simp [hRc])
    have hp : activeD (finLevelSucc i) j := Or.inr (Or.inl ⟨i, rfl, hLsome⟩)
    have hc : activeD (finLevelPred i) j' := Or.inr (Or.inr ⟨i, rfl, ⟨j, Or.inr hRc⟩⟩)
    exact ⟨⟨signToLitSet (signD (finLevelSucc i) j), fun k b => by
        simp only [σ₀, lemma18Sigma0, mem_signToLitSet]; exact ite_eq_left hp⟩,
      ⟨signToLitSet (signD (finLevelPred i) j'), fun k b => by
        simp only [σ₀, lemma18Sigma0, mem_signToLitSet]; exact ite_eq_left hc⟩⟩
  · -- (C3) V
    intro i j ⟨C, hC⟩
    have hact := (hisD _ _ _ hC).1
    refine ⟨pivV i j, fun k => ?_⟩
    simp only [σ₀, lemma18Sigma0, pivV]
    exact ite_eq_left (Or.inr hact)
  · -- (C3) I
    intro j ⟨C, hC⟩
    have hact := (hisD _ _ _ hC).1
    have hnotI : ¬ (ω.aI j = true ∧ ω.aD ⟨0, by omega⟩ j = false) :=
      fun ⟨h1, h2⟩ => hnot_active_I j h1 h2 hact
    refine ⟨clauseIdxOf (signD ⟨0, by omega⟩ j), fun m => ?_⟩
    simp only [σ₀, lemma18Sigma0, clauseIdxOf, signD]
    rw [ite_eq_right hnotI, ite_eq_left hact]
  · -- (C4) size & non-tautological
    intro i j C hC
    obtain ⟨_, rfl⟩ := hisD i j C hC
    refine ⟨nonTaut_signToLitSet _, ?_⟩
    rw [card_signToLitSet]
    exact min_le_right _ _
  · -- (C4) `< n` pivot disjointness (vacuous since all set `D`-clauses have size `n`)
    intro i j C _ hC hlt _
    obtain ⟨_, rfl⟩ := hisD _ _ _ hC
    rw [card_signToLitSet] at hlt
    exact absurd hlt (lt_irrefl _)
  · -- (C5) top clause empty (vacuous since top vertex is not `activeD`)
    intro C hC
    exact absurd (hisD _ _ _ hC).1 hnot_active_top
  · -- (C6) clauses (1)
    intro j C m hC hm
    obtain ⟨hact, rfl⟩ := hisD ⟨0, by omega⟩ j C hC
    have hnotI : ¬ (ω.aI j = true ∧ ω.aD ⟨0, by omega⟩ j = false) :=
      fun ⟨h1, h2⟩ => hnot_active_I j h1 h2 hact
    have hm' : isSetITo σ₀ j (clauseIdxOf (signD ⟨0, by omega⟩ j)) := fun m' => by
      simp only [σ₀, lemma18Sigma0, clauseIdxOf, signD]
      rw [ite_eq_right hnotI, ite_eq_left hact]
    have hmeq : m = clauseIdxOf (signD ⟨0, by omega⟩ j) := isSetITo_unique hm hm'
    rw [hmeq]
    exact hclauseIdxOf _
  · -- (C7) L
    intro i j j' k C' hL hk hC'
    have hLc := hisL i j j' hL
    have hkeq := hisV i j k hk
    obtain ⟨_, rfl⟩ := hisD _ _ _ hC'
    rw [hkeq]
    exact (hedge_L i j j' hLc).1
  · -- (C7) R
    intro i j j' k C' hR hk hC'
    have hRc := hisR i j j' hR
    have hkeq := hisV i j k hk
    obtain ⟨_, rfl⟩ := hisD _ _ _ hC'
    rw [hkeq]
    exact (hedge_R i j j' hRc).1
  · -- (C8) L
    intro i j j' k C C' hL hk hC hC' k' b hne hm
    have hLc := hisL i j j' hL
    have hkeq := hisV i j k hk
    obtain ⟨_, rfl⟩ := hisD _ _ _ hC
    obtain ⟨_, rfl⟩ := hisD _ _ _ hC'
    rw [hkeq] at hne
    exact (hedge_L i j j' hLc).2 k' b hne hm
  · -- (C8) R
    intro i j j' k C C' hR hk hC hC' k' b hne hm
    have hRc := hisR i j j' hR
    have hkeq := hisV i j k hk
    obtain ⟨_, rfl⟩ := hisD _ _ _ hC
    obtain ⟨_, rfl⟩ := hisD _ _ _ hC'
    rw [hkeq] at hne
    exact (hedge_R i j j' hRc).2 k' b hne hm
  · -- (C9) partial injectivity of `h_{σ₀, i}`
    intro i j₁ j₂ j'
    refine ⟨fun h1 h2 => (ω.levelInj_injective M hM i (hisL i j₁ j' h1) (hisL i j₂ j' h2)).1,
      fun h1 h2 => (ω.levelInj_injective M hM i (hisR i j₁ j' h1) (hisR i j₂ j' h2)).1,
      fun ⟨h1, h2⟩ => Bool.noConfusion
        (ω.levelInj_injective M hM i (hisL i j₁ j' h1) (hisR i j₂ j' h2)).2⟩

end Papers.lipics_mfcs_2019_37
