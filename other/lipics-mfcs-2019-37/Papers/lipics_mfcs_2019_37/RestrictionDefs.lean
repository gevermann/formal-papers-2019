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

public import Papers.lipics_mfcs_2019_37.LevelledRef
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Section 4 definitions: home pairs, partial assignments, sample space, graph `G_ρ`, importance

Formalizes Definitions 9, 10 (repaired with non-constant size-`n` clauses on `A_D`), 12, and 14
of Garlík (MFCS 2019), together with the deterministic properties of the graph `G_ρ` and the
events of Lemmas 11, 13 (both literal and repaired with `B₁ ∩ A_I = ∅`), and 15.
-/

public section

namespace Papers.lipics_mfcs_2019_37

open Cslib.Logic.PL

/-! ### Definition 9: home pairs and variable blocks set by a partial assignment -/

/-- A partial assignment to the variables of `REF_{s, t}^F`. -/
abbrev RefPartialAssign (n r s t : ℕ) := RefVar n r s t → Option Bool

/-- The home pair `(i, j) ∈ Fin s × Fin t` of a variable of `REF_{s, t}^F` (Definition 9).
Level `0` corresponds to level `1` in the paper; `i : Fin (s - 1)` corresponds to level `i + 1`. -/
@[expose] def homePair {n r s t : ℕ} (hs : 0 < s) : RefVar n r s t → Fin s × Fin t
  | RefVar.D i j _ _ => (i, j)
  | RefVar.V i j _ => (finLevelSucc i, j)
  | RefVar.I j _ => (⟨0, hs⟩, j)
  | RefVar.L i j _ => (finLevelSucc i, j)
  | RefVar.R i j _ => (finLevelSucc i, j)

/-- A finite set of literals over `Fin n` is non-tautological if no variable occurs with both
polarities. -/
@[expose] def LitSetNonTaut {n : ℕ} (C : Finset (Literal (Fin n))) : Prop :=
  ∀ k : Fin n, ¬ ((k, true) ∈ C ∧ (k, false) ∈ C)

/-- `D(i, j, ·, ·)` is set to the clause `C` (represented as a `Finset` of literals) by `σ`. -/
@[expose] def isSetDTo {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin s) (j : Fin t) (C : Finset (Literal (Fin n))) : Prop :=
  ∀ (k : Fin n) (b : Bool), σ (RefVar.D i j k b) = some (decide ((k, b) ∈ C))

/-- `D(i, j, ·, ·)` is set to some clause by `σ`. -/
@[expose] def isSetD {n r s t : ℕ} (σ : RefPartialAssign n r s t) (i : Fin s) (j : Fin t) : Prop :=
  ∃ C : Finset (Literal (Fin n)), isSetDTo σ i j C

/-- No variable in `D(i, j, ·, ·)` is in `dom(σ)`. -/
@[expose] def isUnsetD {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin s) (j : Fin t) : Prop :=
  ∀ (k : Fin n) (b : Bool), σ (RefVar.D i j k b) = none

/-- `V(i, j, ·)` is set to `k` by `σ` (for `i : Fin (s - 1)` representing level `i + 1`). -/
@[expose] def isSetVTo {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin (s - 1)) (j : Fin t) (k : Fin n) : Prop :=
  ∀ k' : Fin n, σ (RefVar.V i j k') = some (decide (k' = k))

/-- `V(i, j, ·)` is set to some `k` by `σ`. -/
@[expose] def isSetV {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin (s - 1)) (j : Fin t) : Prop :=
  ∃ k : Fin n, isSetVTo σ i j k

/-- No variable in `V(i, j, ·)` is in `dom(σ)`. -/
@[expose] def isUnsetV {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin (s - 1)) (j : Fin t) : Prop :=
  ∀ k : Fin n, σ (RefVar.V i j k) = none

/-- `I(j, ·)` is set to `m` by `σ`. -/
@[expose] def isSetITo {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (j : Fin t) (m : Fin r) : Prop :=
  ∀ m' : Fin r, σ (RefVar.I j m') = some (decide (m' = m))

/-- `I(j, ·)` is set to some `m` by `σ`. -/
@[expose] def isSetI {n r s t : ℕ} (σ : RefPartialAssign n r s t) (j : Fin t) : Prop :=
  ∃ m : Fin r, isSetITo σ j m

/-- No variable in `I(j, ·)` is in `dom(σ)`. -/
@[expose] def isUnsetI {n r s t : ℕ} (σ : RefPartialAssign n r s t) (j : Fin t) : Prop :=
  ∀ m : Fin r, σ (RefVar.I j m) = none

/-- `L(i, j, ·)` is set to `j'` by `σ`. -/
@[expose] def isSetLTo {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin (s - 1)) (j j' : Fin t) : Prop :=
  ∀ j'' : Fin t, σ (RefVar.L i j j'') = some (decide (j'' = j'))

/-- `L(i, j, ·)` is set to some `j'` by `σ`. -/
@[expose] def isSetL {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin (s - 1)) (j : Fin t) : Prop :=
  ∃ j' : Fin t, isSetLTo σ i j j'

/-- No variable in `L(i, j, ·)` is in `dom(σ)`. -/
@[expose] def isUnsetL {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin (s - 1)) (j : Fin t) : Prop :=
  ∀ j' : Fin t, σ (RefVar.L i j j') = none

/-- `R(i, j, ·)` is set to `j'` by `σ`. -/
@[expose] def isSetRTo {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin (s - 1)) (j j' : Fin t) : Prop :=
  ∀ j'' : Fin t, σ (RefVar.R i j j'') = some (decide (j'' = j'))

/-- `R(i, j, ·)` is set to some `j'` by `σ`. -/
@[expose] def isSetR {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin (s - 1)) (j : Fin t) : Prop :=
  ∃ j' : Fin t, isSetRTo σ i j j'

/-- No variable in `R(i, j, ·)` is in `dom(σ)`. -/
@[expose] def isUnsetR {n r s t : ℕ} (σ : RefPartialAssign n r s t)
    (i : Fin (s - 1)) (j : Fin t) : Prop :=
  ∀ j' : Fin t, σ (RefVar.R i j j') = none

/-- Partial assignment `σ` extends `ρ`. -/
@[expose] def Extends {V : Type*} (σ ρ : V → Option Bool) : Prop :=
  ∀ v b, ρ v = some b → σ v = some b

theorem isSetDTo_unique {n r s t : ℕ} {σ : RefPartialAssign n r s t}
    {i : Fin s} {j : Fin t} {C₁ C₂ : Finset (Literal (Fin n))}
    (h1 : isSetDTo σ i j C₁) (h2 : isSetDTo σ i j C₂) : C₁ = C₂ := by
  ext ⟨k, b⟩
  have h := (h1 k b).symm.trans (h2 k b)
  simpa using h

theorem isSetVTo_unique {n r s t : ℕ} {σ : RefPartialAssign n r s t}
    {i : Fin (s - 1)} {j : Fin t} {k₁ k₂ : Fin n}
    (h1 : isSetVTo σ i j k₁) (h2 : isSetVTo σ i j k₂) : k₁ = k₂ := by
  have h := (h1 k₁).symm.trans (h2 k₁)
  simpa using h

theorem isSetITo_unique {n r s t : ℕ} {σ : RefPartialAssign n r s t}
    {j : Fin t} {m₁ m₂ : Fin r}
    (h1 : isSetITo σ j m₁) (h2 : isSetITo σ j m₂) : m₁ = m₂ := by
  have h := (h1 m₁).symm.trans (h2 m₁)
  simpa using h

theorem isSetLTo_unique {n r s t : ℕ} {σ : RefPartialAssign n r s t}
    {i : Fin (s - 1)} {j j₁ j₂ : Fin t}
    (h1 : isSetLTo σ i j j₁) (h2 : isSetLTo σ i j j₂) : j₁ = j₂ := by
  have h := (h1 j₁).symm.trans (h2 j₁)
  simpa using h

theorem isSetRTo_unique {n r s t : ℕ} {σ : RefPartialAssign n r s t}
    {i : Fin (s - 1)} {j j₁ j₂ : Fin t}
    (h1 : isSetRTo σ i j j₁) (h2 : isSetRTo σ i j j₂) : j₁ = j₂ := by
  have h := (h1 j₁).symm.trans (h2 j₁)
  simpa using h

theorem isSetDTo_of_extends {n r s t : ℕ} {σ ρ : RefPartialAssign n r s t}
    (hext : Extends σ ρ) {i : Fin s} {j : Fin t} {C : Finset (Literal (Fin n))}
    (h : isSetDTo ρ i j C) : isSetDTo σ i j C :=
  fun k b => hext _ _ (h k b)

theorem isSetVTo_of_extends {n r s t : ℕ} {σ ρ : RefPartialAssign n r s t}
    (hext : Extends σ ρ) {i : Fin (s - 1)} {j : Fin t} {k : Fin n}
    (h : isSetVTo ρ i j k) : isSetVTo σ i j k :=
  fun k' => hext _ _ (h k')

theorem isSetITo_of_extends {n r s t : ℕ} {σ ρ : RefPartialAssign n r s t}
    (hext : Extends σ ρ) {j : Fin t} {m : Fin r}
    (h : isSetITo ρ j m) : isSetITo σ j m :=
  fun m' => hext _ _ (h m')

theorem isSetLTo_of_extends {n r s t : ℕ} {σ ρ : RefPartialAssign n r s t}
    (hext : Extends σ ρ) {i : Fin (s - 1)} {j j' : Fin t}
    (h : isSetLTo ρ i j j') : isSetLTo σ i j j' :=
  fun j'' => hext _ _ (h j'')

theorem isSetRTo_of_extends {n r s t : ℕ} {σ ρ : RefPartialAssign n r s t}
    (hext : Extends σ ρ) {i : Fin (s - 1)} {j j' : Fin t}
    (h : isSetRTo ρ i j j') : isSetRTo σ i j j' :=
  fun j'' => hext _ _ (h j'')

/-- A clause `c` is satisfied by partial assignment `ρ` if some literal `(v, b) ∈ c` has
`ρ v = some b`. -/
@[expose] def ClauseSatBy {V : Type*} (ρ : V → Option Bool) (c : Clause V) : Prop :=
  ∃ l ∈ c, ρ l.1 = some l.2

/-- A clause `c` is falsified by partial assignment `σ` if every literal `(v, b) ∈ c` has
`σ v = some (!b)`. -/
@[expose] def ClauseFalsifiedBy {V : Type*} (σ : V → Option Bool) (c : Clause V) : Prop :=
  ∀ l ∈ c, σ l.1 = some (!l.2)

/-! ### Definition 14: mentioned and important pairs in a clause -/

/-- `(i, j)` is `D`-mentioned in `E` if some literal of `D(i, j, k, b)` occurs in `E`. -/
@[expose] def isDMentioned {n r s t : ℕ} (E : Clause (RefVar n r s t))
    (i : Fin s) (j : Fin t) : Prop :=
  ∃ (k : Fin n) (b pol : Bool), (RefVar.D i j k b, pol) ∈ E

/-- `(1, j)` is `I`-mentioned in `E` if some literal of `I(j, m)` occurs in `E`. -/
@[expose] def isIMentioned {n r s t : ℕ} (E : Clause (RefVar n r s t)) (j : Fin t) : Prop :=
  ∃ (m : Fin r) (pol : Bool), (RefVar.I j m, pol) ∈ E

/-- `(i + 1, j)` is `V`-mentioned in `E` if some literal of `V(i, j, k)` occurs in `E`. -/
@[expose] def isVMentioned {n r s t : ℕ} (E : Clause (RefVar n r s t))
    (i : Fin (s - 1)) (j : Fin t) : Prop :=
  ∃ (k : Fin n) (pol : Bool), (RefVar.V i j k, pol) ∈ E

/-- `(i + 1, j)` is `L`-mentioned in `E` if some literal of `L(i, j, j')` occurs in `E`. -/
@[expose] def isLMentioned {n r s t : ℕ} (E : Clause (RefVar n r s t))
    (i : Fin (s - 1)) (j : Fin t) : Prop :=
  ∃ (j' : Fin t) (pol : Bool), (RefVar.L i j j', pol) ∈ E

/-- `(i + 1, j)` is `R`-mentioned in `E` if some literal of `R(i, j, j')` occurs in `E`. -/
@[expose] def isRMentioned {n r s t : ℕ} (E : Clause (RefVar n r s t))
    (i : Fin (s - 1)) (j : Fin t) : Prop :=
  ∃ (j' : Fin t) (pol : Bool), (RefVar.R i j j', pol) ∈ E

/-- `(i, j)` is `D`-important in `E` iff it is `D`-mentioned in `E` (Definition 14). -/
@[expose] def isDImportant {n r s t : ℕ} (E : Clause (RefVar n r s t))
    (i : Fin s) (j : Fin t) : Prop :=
  isDMentioned E i j

/-- `(1, j)` is `I`-important in `E` if `E` contains `¬I(j, m)` for some `m`, or at least `r / 2`
positive literals `I(j, m)` (Definition 14). -/
@[expose] def isIImportant {n r s t : ℕ} (E : Clause (RefVar n r s t)) (j : Fin t) : Prop :=
  (∃ m : Fin r, (RefVar.I j m, false) ∈ E) ∨
    (r : ℝ) / 2 ≤ ((Finset.univ.filter fun m : Fin r => (RefVar.I j m, true) ∈ E).card : ℝ)

/-- `(i + 1, j)` is `V`-important in `E` if `E` contains `¬V(i, j, k)` for some `k`, or at least
`n / 2` positive literals `V(i, j, k)` (Definition 14). -/
@[expose] def isVImportant {n r s t : ℕ} (E : Clause (RefVar n r s t))
    (i : Fin (s - 1)) (j : Fin t) : Prop :=
  (∃ k : Fin n, (RefVar.V i j k, false) ∈ E) ∨
    (n : ℝ) / 2 ≤ ((Finset.univ.filter fun k : Fin n => (RefVar.V i j k, true) ∈ E).card : ℝ)

/-- `(i + 1, j)` is `L`-important in `E` if `E` contains `¬L(i, j, j')` for some `j'`, or at least
`t / 2` positive literals `L(i, j, j')` (Definition 14). -/
@[expose] def isLImportant {n r s t : ℕ} (E : Clause (RefVar n r s t))
    (i : Fin (s - 1)) (j : Fin t) : Prop :=
  (∃ j' : Fin t, (RefVar.L i j j', false) ∈ E) ∨
    (t : ℝ) / 2 ≤ ((Finset.univ.filter fun j' : Fin t => (RefVar.L i j j', true) ∈ E).card : ℝ)

/-- `(i + 1, j)` is `R`-important in `E` if `E` contains `¬R(i, j, j')` for some `j'`, or at least
`t / 2` positive literals `R(i, j, j')` (Definition 14). -/
@[expose] def isRImportant {n r s t : ℕ} (E : Clause (RefVar n r s t))
    (i : Fin (s - 1)) (j : Fin t) : Prop :=
  (∃ j' : Fin t, (RefVar.R i j j', false) ∈ E) ∨
    (t : ℝ) / 2 ≤ ((Finset.univ.filter fun j' : Fin t => (RefVar.R i j j', true) ∈ E).card : ℝ)

theorem isDMentioned_mono {n r s t : ℕ} {E E' : Clause (RefVar n r s t)}
    (hsub : ∀ l ∈ E, l ∈ E') {i : Fin s} {j : Fin t}
    (h : isDMentioned E i j) : isDMentioned E' i j := by
  obtain ⟨k, b, pol, hm⟩ := h
  exact ⟨k, b, pol, hsub _ hm⟩

theorem isIImportant_mono {n r s t : ℕ} {E E' : Clause (RefVar n r s t)}
    (hsub : ∀ l ∈ E, l ∈ E') {j : Fin t}
    (h : isIImportant E j) : isIImportant E' j := by
  rcases h with ⟨m, hm⟩ | hcard
  · exact Or.inl ⟨m, hsub _ hm⟩
  · refine Or.inr (hcard.trans ?_)
    exact_mod_cast Finset.card_le_card fun m hm => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact hsub _ hm

theorem isVImportant_mono {n r s t : ℕ} {E E' : Clause (RefVar n r s t)}
    (hsub : ∀ l ∈ E, l ∈ E') {i : Fin (s - 1)} {j : Fin t}
    (h : isVImportant E i j) : isVImportant E' i j := by
  rcases h with ⟨k, hk⟩ | hcard
  · exact Or.inl ⟨k, hsub _ hk⟩
  · refine Or.inr (hcard.trans ?_)
    exact_mod_cast Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hsub _ hk

theorem isLImportant_mono {n r s t : ℕ} {E E' : Clause (RefVar n r s t)}
    (hsub : ∀ l ∈ E, l ∈ E') {i : Fin (s - 1)} {j : Fin t}
    (h : isLImportant E i j) : isLImportant E' i j := by
  rcases h with ⟨j', hj'⟩ | hcard
  · exact Or.inl ⟨j', hsub _ hj'⟩
  · refine Or.inr (hcard.trans ?_)
    exact_mod_cast Finset.card_le_card fun j' hj' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
      exact hsub _ hj'

theorem isRImportant_mono {n r s t : ℕ} {E E' : Clause (RefVar n r s t)}
    (hsub : ∀ l ∈ E, l ∈ E') {i : Fin (s - 1)} {j : Fin t}
    (h : isRImportant E i j) : isRImportant E' i j := by
  rcases h with ⟨j', hj'⟩ | hcard
  · exact Or.inl ⟨j', hsub _ hj'⟩
  · refine Or.inr (hcard.trans ?_)
    exact_mod_cast Finset.card_le_card fun j' hj' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
      exact hsub _ hj'

/-- If `(i + 1, j)` is `L`-important in `E` and `E` contains no negative `L(i, j, j')` literal,
then `E` contains at least `t / 2` positive `L(i, j, j')` literals. -/
theorem card_pos_L_ge_of_isLImportant {n r s t : ℕ} {E : Clause (RefVar n r s t)}
    {i : Fin (s - 1)} {j : Fin t} (h : isLImportant E i j)
    (hneg : ¬ ∃ j' : Fin t, (RefVar.L i j j', false) ∈ E) :
    (t : ℝ) / 2 ≤ ((Finset.univ.filter fun j' : Fin t => (RefVar.L i j j', true) ∈ E).card : ℝ) :=
  h.resolve_left hneg

/-- If `(i + 1, j)` is `R`-important in `E` and `E` contains no negative `R(i, j, j')` literal,
then `E` contains at least `t / 2` positive `R(i, j, j')` literals. -/
theorem card_pos_R_ge_of_isRImportant {n r s t : ℕ} {E : Clause (RefVar n r s t)}
    {i : Fin (s - 1)} {j : Fin t} (h : isRImportant E i j)
    (hneg : ¬ ∃ j' : Fin t, (RefVar.R i j j', false) ∈ E) :
    (t : ℝ) / 2 ≤ ((Finset.univ.filter fun j' : Fin t => (RefVar.R i j j', true) ∈ E).card : ℝ) :=
  h.resolve_left hneg

/-! ### Definition 10 (repaired): finite sample space and induced partial assignment -/

/-- A non-constant sign vector `f : Fin n → Bool`, encoding a non-tautological clause of size `n`
that contains at least one positive literal and at least one negative literal. Used in the
repaired Definition 10 (preventing all-positive/all-negative `A_D` clauses from contradicting
clauses (3)/(4) in Lemma 18). -/
abbrev NonConstSign (n : ℕ) :=
  { f : Fin n → Bool // (∃ k : Fin n, f k = true) ∧ (∃ k : Fin n, f k = false) }

/-- The clause (as a `Finset` of literals) encoded by a sign vector `f : Fin n → Bool`. -/
def signToLitSet {n : ℕ} (f : Fin n → Bool) : Finset (Literal (Fin n)) :=
  Finset.univ.image fun k : Fin n => (k, f k)

@[simp] theorem mem_signToLitSet {n : ℕ} (f : Fin n → Bool) (k : Fin n) (b : Bool) :
    (k, b) ∈ signToLitSet f ↔ f k = b := by
  simp [signToLitSet]

theorem card_signToLitSet {n : ℕ} (f : Fin n → Bool) : (signToLitSet f).card = n := by
  rw [signToLitSet, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
    Finset.card_fin]

theorem nonTaut_signToLitSet {n : ℕ} (f : Fin n → Bool) : LitSetNonTaut (signToLitSet f) := by
  intro k ⟨h1, h2⟩
  rw [mem_signToLitSet] at h1 h2
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem nonempty_nonConstSign {n : ℕ} (hn : 2 ≤ n) : Nonempty (NonConstSign n) := by
  refine ⟨⟨fun k => decide (k.val = 0), ⟨⟨0, by omega⟩, by simp⟩, ⟨⟨1, by omega⟩, by simp⟩⟩⟩

/-- Negation involution on `NonConstSign n`. -/
def negNonConstSign {n : ℕ} : NonConstSign n ≃ NonConstSign n where
  toFun s := ⟨fun k => !(s.1 k),
    let ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩ := s.2
    ⟨⟨k2, by simp [h2]⟩, ⟨k1, by simp [h1]⟩⟩⟩
  invFun s := ⟨fun k => !(s.1 k),
    let ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩ := s.2
    ⟨⟨k2, by simp [h2]⟩, ⟨k1, by simp [h1]⟩⟩⟩
  left_inv s := by ext k; simp
  right_inv s := by ext k; simp

@[simp] theorem negNonConstSign_apply {n : ℕ} (s : NonConstSign n) (k : Fin n) :
    (negNonConstSign s).1 k = !(s.1 k) := by
  simp [negNonConstSign]

@[simp] theorem negNonConstSign_negNonConstSign {n : ℕ} (s : NonConstSign n) :
    negNonConstSign (negNonConstSign s) = s := by
  ext k; simp

/-- Deterministic canonical index `0, 1, ..., 2 * |A| - 1` for `(j, side) ∈ A × Bool` when
`2 * |A| ≤ t`. Composing with a uniform permutation `π : Equiv.Perm (Fin t)` produces a uniform
random injection `A × Bool ↪ Fin t` without dependent sample-space types. -/
def slotOfMem {t : ℕ} (A : Finset (Fin t)) (hA : 2 * A.card ≤ t)
    (j : Fin t) (hj : j ∈ A) (side : Bool) : Fin t :=
  let idx := (A.filter (· < j)).card
  have hidx : idx < A.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have : j ∈ A.filter (· < j) := heq.symm ▸ hj
    exact lt_irrefl j (Finset.mem_filter.1 this).2
  ⟨2 * idx + if side then 1 else 0, by split_ifs <;> omega⟩

theorem slotOfMem_injective {t : ℕ} (A : Finset (Fin t)) (hA : 2 * A.card ≤ t)
    {j₁ j₂ : Fin t} (hj₁ : j₁ ∈ A) (hj₂ : j₂ ∈ A) {s₁ s₂ : Bool}
    (heq : slotOfMem A hA j₁ hj₁ s₁ = slotOfMem A hA j₂ hj₂ s₂) :
    j₁ = j₂ ∧ s₁ = s₂ := by
  have hval := congrArg Fin.val heq
  dsimp only [slotOfMem] at hval
  have hs : s₁ = s₂ := by
    cases s₁ <;> cases s₂ <;> simp at hval ⊢ <;> omega
  subst hs
  have hcard : (A.filter (· < j₁)).card = (A.filter (· < j₂)).card := by
    cases s₁ <;> simp at hval <;> omega
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hss : A.filter (· < j₁) ⊂ A.filter (· < j₂) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun heq' => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 hlt⟩
      · have hj₁m : j₁ ∈ A.filter (· < j₂) := Finset.mem_filter.2 ⟨hj₁, hlt⟩
        rw [← heq'] at hj₁m
        exact lt_irrefl j₁ (Finset.mem_filter.1 hj₁m).2
    exact absurd (Finset.card_lt_card hss) (by omega)
  · rfl
  · have hss : A.filter (· < j₂) ⊂ A.filter (· < j₁) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun heq' => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 hgt⟩
      · have hj₂m : j₂ ∈ A.filter (· < j₁) := Finset.mem_filter.2 ⟨hj₂, hgt⟩
        rw [← heq'] at hj₂m
        exact lt_irrefl j₂ (Finset.mem_filter.1 hj₂m).2
    exact absurd (Finset.card_lt_card hss) (by omega)

/-- Product sample space for the repaired random restriction `ρ` (Definition 10).
All 5 coordinates are mutually independent under `restrictionPMF`. -/
structure RestrictionSample (n r s t : ℕ) where
  /-- Step 1 sample: membership in `A_D` and non-constant sign pattern for each `(i, j)`. -/
  dSamp : Fin s × Fin t → Bool × NonConstSign n
  /-- Step 2 sample: membership in `A_I` and clause index in `Fin r` for each `j`. -/
  iSamp : Fin t → Bool × Fin r
  /-- Step 3 sample: membership in `A_V` and pivot variable in `Fin n` for each `(i, j)`. -/
  vSamp : Fin (s - 1) × Fin t → Bool × Fin n
  /-- Step 4 sample: membership in `A_{RL}` for each `(i, j)`. -/
  aRL : Fin (s - 1) → Fin t → Bool
  /-- Step 4 sample: random permutation `π_i` of `Fin t` mapping `A_{RL}` to `B_L`/`B_R`. -/
  perm : Fin (s - 1) → Equiv.Perm (Fin t)

namespace RestrictionSample

variable {n r s t : ℕ}

/-- The set `A_D` of `(i, j)` chosen in step 1. -/
@[expose] def aD (ω : RestrictionSample n r s t) (i : Fin s) (j : Fin t) : Bool :=
  (ω.dSamp (i, j)).1

/-- The non-constant size-`n` clause `C_{i, j}` chosen for `(i, j)`. -/
@[expose] def cD (ω : RestrictionSample n r s t) (i : Fin s) (j : Fin t) : NonConstSign n :=
  (ω.dSamp (i, j)).2

/-- The indicator for `(0, j) ∈ A_I` in step 2. -/
@[expose] def aI (ω : RestrictionSample n r s t) (j : Fin t) : Bool :=
  (ω.iSamp j).1

/-- The clause index `m ∈ Fin r` chosen for `I(j, ·)` when `(0, j) ∈ A_I \ A_D`. -/
@[expose] def valI (ω : RestrictionSample n r s t) (j : Fin t) : Fin r :=
  (ω.iSamp j).2

/-- The indicator for `(i + 1, j) ∈ A_V` in step 3. -/
@[expose] def aV (ω : RestrictionSample n r s t) (i : Fin (s - 1)) (j : Fin t) : Bool :=
  (ω.vSamp (i, j)).1

/-- The variable index `k ∈ Fin n` chosen for `V(i, j, ·)`. -/
@[expose] def valV (ω : RestrictionSample n r s t) (i : Fin (s - 1)) (j : Fin t) : Fin n :=
  (ω.vSamp (i, j)).2

/-- The set `A_i = {j | (i + 1, j) ∈ A_{RL}}` on level `i + 1`. -/
@[expose] def levelA (ω : RestrictionSample n r s t) (i : Fin (s - 1)) : Finset (Fin t) :=
  Finset.univ.filter fun j => ω.aRL i j = true

/-- Cutoff threshold `M = ⌊2 * p * t⌋` for `|A_i| ≤ 2 * p * t`. -/
@[expose] def levelInj (ω : RestrictionSample n r s t) (M : ℕ) (hM : 2 * M ≤ t)
    (i : Fin (s - 1)) (j : Fin t) (side : Bool) : Option (Fin t) :=
  if hcard : (ω.levelA i).card ≤ M then
    if hj : j ∈ ω.levelA i then
      some (ω.perm i (slotOfMem (ω.levelA i) (by omega) j hj side))
    else none
  else none

/-- The left child index `h_i(L(i, j, ·))` if defined. -/
@[expose] def leftChild (ω : RestrictionSample n r s t) (M : ℕ) (hM : 2 * M ≤ t)
    (i : Fin (s - 1)) (j : Fin t) : Option (Fin t) :=
  ω.levelInj M hM i j false

/-- The right child index `h_i(R(i, j, ·))` if defined. -/
@[expose] def rightChild (ω : RestrictionSample n r s t) (M : ℕ) (hM : 2 * M ≤ t)
    (i : Fin (s - 1)) (j : Fin t) : Option (Fin t) :=
  ω.levelInj M hM i j true

theorem levelInj_injective (ω : RestrictionSample n r s t) (M : ℕ) (hM : 2 * M ≤ t)
    (i : Fin (s - 1)) {j₁ j₂ : Fin t} {s₁ s₂ : Bool} {y : Fin t}
    (h1 : ω.levelInj M hM i j₁ s₁ = some y) (h2 : ω.levelInj M hM i j₂ s₂ = some y) :
    j₁ = j₂ ∧ s₁ = s₂ := by
  unfold levelInj at h1 h2
  split_ifs at h1 h2 with hc hj1 hj2
  · simp only [Option.some.injEq] at h1 h2
    have hslot : slotOfMem (ω.levelA i) (by omega) j₁ hj1 s₁ =
        slotOfMem (ω.levelA i) (by omega) j₂ hj2 s₂ :=
      (ω.perm i).injective (h1.trans h2.symm)
    exact slotOfMem_injective _ _ hj1 hj2 hslot

/-- Partial assignment `ρ` induced by sample `ω` and threshold `M = ⌊2 p t⌋` (Definition 10). -/
noncomputable def toPartialAssign (ω : RestrictionSample n r s t)
    (hs : 0 < s) (M : ℕ) (hM : 2 * M ≤ t) : RefPartialAssign n r s t
  | RefVar.D i j k b =>
      if ω.aD i j = true then some (decide ((ω.cD i j).1 k = b)) else none
  | RefVar.I j m =>
      if ω.aI j = true ∧ ω.aD ⟨0, hs⟩ j = false then some (decide (m = ω.valI j)) else none
  | RefVar.V i j k =>
      if ω.aV i j = true then some (decide (k = ω.valV i j)) else none
  | RefVar.L i j j' =>
      match ω.leftChild M hM i j with
      | some j₀ => some (decide (j' = j₀))
      | none => none
  | RefVar.R i j j' =>
      match ω.rightChild M hM i j with
      | some j₀ => some (decide (j' = j₀))
      | none => none

/-- Four membership types `X ∈ {D, V, I, RL}` used in Lemma 13. -/
inductive MemKind where
  | D | V | I | RL
  deriving DecidableEq

/-- Predicate `(i, j) ∈ A_X` for `X ∈ {D, V, I, RL}`. -/
@[expose] def inAX (ω : RestrictionSample n r s t) (i : Fin s) (j : Fin t) : MemKind → Prop
  | .D => ω.aD i j = true
  | .V => ∃ (hi : 0 < i.val), ω.aV ⟨i.val - 1, by omega⟩ j = true
  | .I => i.val = 0 ∧ ω.aI j = true
  | .RL => ∃ (hi : 0 < i.val), ω.aRL ⟨i.val - 1, by omega⟩ j = true

/-- `(i', j')` is a child of `(i, j)` in `G_ρ` (Definition 12). -/
@[expose] def IsChild (ω : RestrictionSample n r s t) (M : ℕ) (hM : 2 * M ≤ t)
    (u v : Fin s × Fin t) : Prop :=
  ∃ (i : Fin (s - 1)), u.1 = finLevelSucc i ∧ v.1 = finLevelPred i ∧
    (ω.leftChild M hM i u.2 = some v.2 ∨ ω.rightChild M hM i u.2 = some v.2)

/-- `v` is in `B_i` if `v` is a child of some node on level `i + 1`. -/
@[expose] def inBSet (ω : RestrictionSample n r s t) (M : ℕ) (hM : 2 * M ≤ t)
    (i : Fin (s - 1)) (j' : Fin t) : Prop :=
  ∃ j : Fin t, ω.leftChild M hM i j = some j' ∨ ω.rightChild M hM i j = some j'

/-- Lemma 11 event: all level slices of `A_D`, `A_{RL}`, `A_V`, and `A_I` have size `≤ M`. -/
@[expose] def GoodLemma11 (ω : RestrictionSample n r s t) (M : ℕ) : Prop :=
  (∀ i : Fin s, (Finset.univ.filter fun j => ω.aD i j = true).card ≤ M) ∧
  (∀ i : Fin (s - 1), (ω.levelA i).card ≤ M) ∧
  (∀ i : Fin (s - 1), (Finset.univ.filter fun j => ω.aV i j = true).card ≤ M) ∧
  (Finset.univ.filter fun j => ω.aI j = true).card ≤ M

/-- All 5 forbidden connected-triple configurations from Lemma 13(ii) (equivalently, no connected
triple with `≥ 3` memberships in `G_ρ`). -/
@[expose] def NoBadTriple (ω : RestrictionSample n r s t) (M : ℕ) (hM : 2 * M ≤ t) : Prop :=
  -- (1) Single vertex in all 3 of `A_D, A_V, A_{RL}`:
  (∀ (i : Fin (s - 1)) (j : Fin t),
    ¬ (ω.aD (finLevelSucc i) j = true ∧ ω.aV i j = true ∧ ω.aRL i j = true)) ∧
  -- (2a) Parent `u₁` with child `u₂` where `u₂` is in at least 2 distinct `A_X`:
  (∀ (i : Fin (s - 1)) (j₁ j₂ : Fin t),
    (ω.leftChild M hM i j₁ = some j₂ ∨ ω.rightChild M hM i j₁ = some j₂) →
    ∀ X₁ X₂ : MemKind, X₁ ≠ X₂ →
      ¬ (ω.inAX (finLevelPred i) j₂ X₁ ∧ ω.inAX (finLevelPred i) j₂ X₂)) ∧
  -- (2b) Parent `u₂` in `A_D ∪ A_V` with child `u₁` in some `A_X`:
  (∀ (i : Fin (s - 1)) (j₁ j₂ : Fin t),
    (ω.leftChild M hM i j₂ = some j₁ ∨ ω.rightChild M hM i j₂ = some j₁) →
    (ω.aD (finLevelSucc i) j₂ = true ∨ ω.aV i j₂ = true) →
    ∀ X : MemKind, ¬ ω.inAX (finLevelPred i) j₁ X) ∧
  -- (3a) Length-2 downward path `u₁ → u₂ → u₃` with `u₃` in some `A_X`:
  (∀ (i₁ i₂ : Fin (s - 1)), i₁.val = i₂.val + 1 →
    ∀ (j₁ j₂ j₃ : Fin t),
      (ω.leftChild M hM i₁ j₁ = some j₂ ∨ ω.rightChild M hM i₁ j₁ = some j₂) →
      (ω.leftChild M hM i₂ j₂ = some j₃ ∨ ω.rightChild M hM i₂ j₂ = some j₃) →
      ∀ X : MemKind, ¬ ω.inAX (finLevelPred i₂) j₃ X) ∧
  -- (3b) Parent `u₁` with both children `j₂, j₃` each in some `A_X`:
  (∀ (i : Fin (s - 1)) (j₁ j₂ j₃ : Fin t),
    j₂ ≠ j₃ →
    ((ω.leftChild M hM i j₁ = some j₂ ∧ ω.rightChild M hM i j₁ = some j₃) ∨
     (ω.leftChild M hM i j₁ = some j₃ ∧ ω.rightChild M hM i j₁ = some j₂)) →
    ∀ X₂ X₃ : MemKind, ¬ (ω.inAX (finLevelPred i) j₂ X₂ ∧ ω.inAX (finLevelPred i) j₃ X₃))

/-- Repaired Lemma 13 event:
(i) `(s - 1, t - 1) ∉ A_D ∪ A_{RL} ∪ A_V`,
(ii) `NoBadTriple`,
(iii) `B_1 ∩ A_I = ∅` (no level-1 child of level 2 belongs to `A_I`; prevents the Case-1
level-1 `I`-clause counterexample to literal Lemma 18). -/
@[expose] def GoodLemma13Repaired (ω : RestrictionSample n r s t) (hs : 2 ≤ s) (ht : 1 ≤ t)
    (M : ℕ) (hM : 2 * M ≤ t) : Prop :=
  ω.aD ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ = false ∧
  ω.aRL ⟨s - 2, by omega⟩ ⟨t - 1, by omega⟩ = false ∧
  ω.aV ⟨s - 2, by omega⟩ ⟨t - 1, by omega⟩ = false ∧
  ω.NoBadTriple M hM ∧
  (∀ j : Fin t, ω.inBSet M hM ⟨0, by omega⟩ j → ω.aI j = false)

/-- Lemma 15 event for a single clause `E : Clause (RefVar n r s t)` with threshold `w : ℝ`. -/
@[expose] noncomputable def GoodClauseLemma15 (w : ℝ) (E : Clause (RefVar n r s t)) : Prop := by
  classical
  exact ((Finset.univ.filter fun p : Fin s × Fin t => isDMentioned E p.1 p.2).card : ℝ) ≤ w ∧
    ((Finset.univ.filter fun j : Fin t => isIImportant E j).card : ℝ) ≤ w ∧
    ((Finset.univ.filter fun p : Fin (s - 1) × Fin t => isVImportant E p.1 p.2).card : ℝ) ≤ w ∧
    ((Finset.univ.filter fun p : Fin (s - 1) × Fin t => isLImportant E p.1 p.2).card : ℝ) ≤ w ∧
    ((Finset.univ.filter fun p : Fin (s - 1) × Fin t => isRImportant E p.1 p.2).card : ℝ) ≤ w ∧
    (∀ m : Fin r,
      ((Finset.univ.filter fun j : Fin t => (RefVar.I j m, true) ∈ E).card : ℝ) ≤ (t : ℝ) / 4) ∧
    (∀ (i : Fin (s - 1)) (k : Fin n), s - n ≤ i.val + 1 → i.val + 1 ≤ s - 2 →
      ((Finset.univ.filter fun j : Fin t => (RefVar.V i j k, true) ∈ E).card : ℝ) ≤ (t : ℝ) / 4)

/-- Lemma 15 event for a proof `ls` under restriction `ρ`: every unsatisfied clause in `ls`
(and hence every clause in `Π ↾ ρ`) satisfies `GoodClauseLemma15 w`. -/
@[expose] def GoodProofLemma15 (w : ℝ) (ρ : RefPartialAssign n r s t)
    (ls : List (Clause (RefVar n r s t))) : Prop :=
  ∀ E ∈ ls, ¬ ClauseSatBy ρ E → GoodClauseLemma15 w E

theorem goodClauseLemma15_mono {w : ℝ} {E E' : Clause (RefVar n r s t)}
    (hsub : ∀ l ∈ E, l ∈ E') (h : GoodClauseLemma15 w E') : GoodClauseLemma15 w E := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun p hp => ?_)) h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact isDMentioned_mono hsub hp
  · refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_)) h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact isIImportant_mono hsub hj
  · refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun p hp => ?_)) h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact isVImportant_mono hsub hp
  · refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun p hp => ?_)) h4
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact isLImportant_mono hsub hp
  · refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun p hp => ?_)) h5
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact isRImportant_mono hsub hp
  · intro m
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_)) (h6 m)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hsub _ hj
  · intro i k hi1 hi2
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_)) (h7 i k hi1 hi2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hsub _ hj

/-- Useful characterization of `toPartialAssign` on `D`, `I`, `V`, `L`, `R` blocks. -/
theorem toPartialAssign_D_set {hs : 0 < s} {M : ℕ} {hM : 2 * M ≤ t}
    (ω : RestrictionSample n r s t) {i : Fin s} {j : Fin t} (h : ω.aD i j = true) :
    isSetDTo (ω.toPartialAssign hs M hM) i j (signToLitSet (ω.cD i j).1) := by
  intro k b
  simp [toPartialAssign, h]

theorem toPartialAssign_D_unset {hs : 0 < s} {M : ℕ} {hM : 2 * M ≤ t}
    (ω : RestrictionSample n r s t) {i : Fin s} {j : Fin t} (h : ω.aD i j = false) :
    isUnsetD (ω.toPartialAssign hs M hM) i j := by
  intro k b
  simp [toPartialAssign, h]

theorem toPartialAssign_I_set {hs : 0 < s} {M : ℕ} {hM : 2 * M ≤ t}
    (ω : RestrictionSample n r s t) {j : Fin t}
    (h1 : ω.aI j = true) (h2 : ω.aD ⟨0, hs⟩ j = false) :
    isSetITo (ω.toPartialAssign hs M hM) j (ω.valI j) := by
  intro m
  simp [toPartialAssign, h1, h2]

theorem toPartialAssign_I_unset {hs : 0 < s} {M : ℕ} {hM : 2 * M ≤ t}
    (ω : RestrictionSample n r s t) {j : Fin t}
    (h : ω.aI j = false ∨ ω.aD ⟨0, hs⟩ j = true) :
    isUnsetI (ω.toPartialAssign hs M hM) j := by
  intro m
  rcases h with h | h <;> simp [toPartialAssign, h]

theorem toPartialAssign_V_set {hs : 0 < s} {M : ℕ} {hM : 2 * M ≤ t}
    (ω : RestrictionSample n r s t) {i : Fin (s - 1)} {j : Fin t} (h : ω.aV i j = true) :
    isSetVTo (ω.toPartialAssign hs M hM) i j (ω.valV i j) := by
  intro k
  simp [toPartialAssign, h]

theorem toPartialAssign_V_unset {hs : 0 < s} {M : ℕ} {hM : 2 * M ≤ t}
    (ω : RestrictionSample n r s t) {i : Fin (s - 1)} {j : Fin t} (h : ω.aV i j = false) :
    isUnsetV (ω.toPartialAssign hs M hM) i j := by
  intro k
  simp [toPartialAssign, h]

theorem toPartialAssign_L_set {hs : 0 < s} {M : ℕ} {hM : 2 * M ≤ t}
    (ω : RestrictionSample n r s t) {i : Fin (s - 1)} {j j₀ : Fin t}
    (h : ω.leftChild M hM i j = some j₀) :
    isSetLTo (ω.toPartialAssign hs M hM) i j j₀ := by
  intro j'
  simp [toPartialAssign, h]

theorem toPartialAssign_L_unset {hs : 0 < s} {M : ℕ} {hM : 2 * M ≤ t}
    (ω : RestrictionSample n r s t) {i : Fin (s - 1)} {j : Fin t}
    (h : ω.leftChild M hM i j = none) :
    isUnsetL (ω.toPartialAssign hs M hM) i j := by
  intro j'
  simp [toPartialAssign, h]

theorem toPartialAssign_R_set {hs : 0 < s} {M : ℕ} {hM : 2 * M ≤ t}
    (ω : RestrictionSample n r s t) {i : Fin (s - 1)} {j j₀ : Fin t}
    (h : ω.rightChild M hM i j = some j₀) :
    isSetRTo (ω.toPartialAssign hs M hM) i j j₀ := by
  intro j'
  simp [toPartialAssign, h]

theorem toPartialAssign_R_unset {hs : 0 < s} {M : ℕ} {hM : 2 * M ≤ t}
    (ω : RestrictionSample n r s t) {i : Fin (s - 1)} {j : Fin t}
    (h : ω.rightChild M hM i j = none) :
    isUnsetR (ω.toPartialAssign hs M hM) i j := by
  intro j'
  simp [toPartialAssign, h]

/-- Membership in `A_D` in terms of the first coordinate of `dSamp`. -/
theorem aD_eq_true_iff (ω : RestrictionSample n r s t) (i : Fin s) (j : Fin t) :
    ω.aD i j = true ↔ (ω.dSamp (i, j)).1 = true :=
  Iff.rfl

/-- Membership in `A_V` in terms of the first coordinate of `vSamp`. -/
theorem aV_eq_true_iff (ω : RestrictionSample n r s t) (i : Fin (s - 1)) (j : Fin t) :
    ω.aV i j = true ↔ (ω.vSamp (i, j)).1 = true :=
  Iff.rfl

/-- Membership in `A_I` in terms of the first coordinate of `iSamp`. -/
theorem aI_eq_true_iff (ω : RestrictionSample n r s t) (j : Fin t) :
    ω.aI j = true ↔ (ω.iSamp j).1 = true :=
  Iff.rfl

/-- Membership characterization for `levelA`. -/
@[simp] theorem mem_levelA_iff (ω : RestrictionSample n r s t) (i : Fin (s - 1)) (j : Fin t) :
    j ∈ ω.levelA i ↔ ω.aRL i j = true := by
  simp [levelA]

/-- Value of `levelInj` when the level slice has size `≤ M` and `j ∈ ω.levelA i`. -/
theorem levelInj_eq_some_of_mem (ω : RestrictionSample n r s t) (M : ℕ) (hM : 2 * M ≤ t)
    {i : Fin (s - 1)} {j : Fin t} (hc : (ω.levelA i).card ≤ M) (hj : j ∈ ω.levelA i)
    (side : Bool) :
    ω.levelInj M hM i j side =
      some (ω.perm i (slotOfMem (ω.levelA i) (by omega) j hj side)) := by
  simp only [levelInj, hc, hj, ↓reduceDIte]

/-- Characterization of `leftChild = some y` in terms of `aRL` and `perm`. -/
theorem leftChild_eq_some_iff (ω : RestrictionSample n r s t) (M : ℕ) (hM : 2 * M ≤ t)
    (i : Fin (s - 1)) (j y : Fin t) :
    ω.leftChild M hM i j = some y ↔
      ∃ (hc : (Finset.univ.filter fun j' => ω.aRL i j' = true).card ≤ M)
        (hj : j ∈ Finset.univ.filter fun j' => ω.aRL i j' = true),
        ω.perm i (slotOfMem (Finset.univ.filter fun j' => ω.aRL i j' = true)
          (by omega) j hj false) = y := by
  unfold leftChild levelInj levelA
  constructor
  · intro h
    split_ifs at h with hc hj
    simp only [Option.some.injEq] at h
    exact ⟨hc, hj, h⟩
  · rintro ⟨hc, hj, h⟩
    simp only [hc, hj, ↓reduceDIte, h]

/-- Characterization of `rightChild = some y` in terms of `aRL` and `perm`. -/
theorem rightChild_eq_some_iff (ω : RestrictionSample n r s t) (M : ℕ) (hM : 2 * M ≤ t)
    (i : Fin (s - 1)) (j y : Fin t) :
    ω.rightChild M hM i j = some y ↔
      ∃ (hc : (Finset.univ.filter fun j' => ω.aRL i j' = true).card ≤ M)
        (hj : j ∈ Finset.univ.filter fun j' => ω.aRL i j' = true),
        ω.perm i (slotOfMem (Finset.univ.filter fun j' => ω.aRL i j' = true)
          (by omega) j hj true) = y := by
  unfold rightChild levelInj levelA
  constructor
  · intro h
    split_ifs at h with hc hj
    simp only [Option.some.injEq] at h
    exact ⟨hc, hj, h⟩
  · rintro ⟨hc, hj, h⟩
    simp only [hc, hj, ↓reduceDIte, h]

/-- Left and right child pointers are defined for the exact same parent vertices. -/
theorem leftChild_isSome_iff_rightChild_isSome (ω : RestrictionSample n r s t) (M : ℕ)
    (hM : 2 * M ≤ t) (i : Fin (s - 1)) (j : Fin t) :
    (ω.leftChild M hM i j).isSome ↔ (ω.rightChild M hM i j).isSome := by
  simp only [leftChild, rightChild, levelInj]
  split_ifs <;> simp

/-- If `leftChild` is defined at `(i, j)`, then `j ∈ ω.levelA i`. -/
theorem mem_levelA_of_leftChild_eq_some (ω : RestrictionSample n r s t) (M : ℕ) (hM : 2 * M ≤ t)
    {i : Fin (s - 1)} {j y : Fin t} (h : ω.leftChild M hM i j = some y) :
    j ∈ ω.levelA i :=
  ((ω.leftChild_eq_some_iff M hM i j y).1 h).choose_spec.choose

/-- If `rightChild` is defined at `(i, j)`, then `j ∈ ω.levelA i`. -/
theorem mem_levelA_of_rightChild_eq_some (ω : RestrictionSample n r s t) (M : ℕ) (hM : 2 * M ≤ t)
    {i : Fin (s - 1)} {j y : Fin t} (h : ω.rightChild M hM i j = some y) :
    j ∈ ω.levelA i :=
  ((ω.rightChild_eq_some_iff M hM i j y).1 h).choose_spec.choose

/-- If `aRL i j = false`, then `leftChild` is `none`. -/
theorem leftChild_eq_none_of_aRL_false (ω : RestrictionSample n r s t) (M : ℕ) (hM : 2 * M ≤ t)
    {i : Fin (s - 1)} {j : Fin t} (h : ω.aRL i j = false) :
    ω.leftChild M hM i j = none := by
  unfold leftChild levelInj
  split_ifs with hc hj
  · rw [mem_levelA_iff, h] at hj
    exact Bool.noConfusion hj
  · rfl
  · rfl

/-- Membership `inAX` at level `finLevelPred i` when `i.val = 0`. -/
theorem inAX_finLevelPred_zero (ω : RestrictionSample n r s t) {i : Fin (s - 1)}
    (hi0 : i.val = 0) (j : Fin t) (X : MemKind) :
    ω.inAX (finLevelPred i) j X ↔
      (X = .D ∧ (ω.dSamp (finLevelPred i, j)).1 = true) ∨
      (X = .I ∧ (ω.iSamp j).1 = true) := by
  cases X with
  | D => simp [inAX, aD]
  | V => simp [inAX, val_finLevelPred, hi0]
  | I => simp [inAX, val_finLevelPred, hi0, aI]
  | RL => simp [inAX, val_finLevelPred, hi0]

/-- Membership `inAX` at level `finLevelPred i` when `i.val ≠ 0`. -/
theorem inAX_finLevelPred_pos (ω : RestrictionSample n r s t) {i : Fin (s - 1)}
    (hi0 : i.val ≠ 0) (j : Fin t) (X : MemKind) :
    ω.inAX (finLevelPred i) j X ↔
      (X = .D ∧ (ω.dSamp (finLevelPred i, j)).1 = true) ∨
      (X = .V ∧ (ω.vSamp (⟨i.val - 1, by omega⟩, j)).1 = true) ∨
      (X = .RL ∧ ω.aRL ⟨i.val - 1, by omega⟩ j = true) := by
  cases X with
  | D => simp [inAX, aD]
  | V =>
    simp only [inAX, aV, reduceCtorEq, false_and, true_and, false_or, or_false]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by simp [val_finLevelPred]; omega, h⟩⟩
  | I => simp [inAX, val_finLevelPred, hi0]
  | RL =>
    simp only [inAX, reduceCtorEq, false_and, true_and, false_or]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by simp [val_finLevelPred]; omega, h⟩⟩

/-- Constructor lemma for `GoodLemma11`. -/
theorem goodLemma11_of_bounds {ω : RestrictionSample n r s t} {M : ℕ}
    (h1 : ∀ i : Fin s, (Finset.univ.filter fun j => ω.aD i j = true).card ≤ M)
    (h2 : ∀ i : Fin (s - 1), (ω.levelA i).card ≤ M)
    (h3 : ∀ i : Fin (s - 1), (Finset.univ.filter fun j => ω.aV i j = true).card ≤ M)
    (h4 : (Finset.univ.filter fun j => ω.aI j = true).card ≤ M) :
    ω.GoodLemma11 M :=
  ⟨h1, h2, h3, h4⟩

/-- Constructor lemma for `GoodClauseLemma15`. -/
theorem goodClauseLemma15_of_bounds {w : ℝ} {E : Clause (RefVar n r s t)}
    (h1 : ((@Finset.filter (Fin s × Fin t) (fun p => isDMentioned E p.1 p.2)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤ w)
    (h2 : ((@Finset.filter (Fin t) (fun j => isIImportant E j)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤ w)
    (h3 : ((@Finset.filter (Fin (s - 1) × Fin t) (fun p => isVImportant E p.1 p.2)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤ w)
    (h4 : ((@Finset.filter (Fin (s - 1) × Fin t) (fun p => isLImportant E p.1 p.2)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤ w)
    (h5 : ((@Finset.filter (Fin (s - 1) × Fin t) (fun p => isRImportant E p.1 p.2)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤ w)
    (h6 : ∀ m : Fin r,
      ((Finset.univ.filter fun j : Fin t => (RefVar.I j m, true) ∈ E).card : ℝ) ≤ (t : ℝ) / 4)
    (h7 : ∀ (i : Fin (s - 1)) (k : Fin n), s - n ≤ i.val + 1 → i.val + 1 ≤ s - 2 →
      ((Finset.univ.filter fun j : Fin t => (RefVar.V i j k, true) ∈ E).card : ℝ) ≤
        (t : ℝ) / 4) :
    GoodClauseLemma15 w E :=
  ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Negation characterization of `GoodProofLemma15`: failure yields an unsatisfied bad clause. -/
theorem exists_unsat_not_good_of_not_goodProofLemma15 {w : ℝ} {ρ : RefPartialAssign n r s t}
    {ls : List (Clause (RefVar n r s t))} (h : ¬ GoodProofLemma15 w ρ ls) :
    ∃ E ∈ ls, ¬ ClauseSatBy ρ E ∧ ¬ GoodClauseLemma15 w E := by
  unfold GoodProofLemma15 at h
  push Not at h
  exact h

end RestrictionSample

end Papers.lipics_mfcs_2019_37
