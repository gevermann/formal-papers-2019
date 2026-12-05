module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Grabner, "Purity results for some
   arithmetically defined measures", arXiv:1908.09023 (v3), https://arxiv.org/abs/1908.09023.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Vector
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.Data.Matrix.Basic
import TauCeti.Data.Matrix.Mul

/-!
# Finite Automata, Regular Languages, and Transition Matrices

This module formalizes finite edge-labelled automata over finite integer alphabets, their
recognized finite-word languages, regular, irreducible, and primitive integer languages, letter and
total transition matrices, exact walk-counting identities, right-resolving and deterministic
automata, deterministic prefix-counting formulas, and irreducibility and primitivity criteria for
recognized languages in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_1908_09023.LabeledAutomaton`: finite edge-labelled automaton over an integer
  alphabet with initial and terminal state sets.
* `Papers.arxiv_1908_09023.IsEdgeChain`, `Papers.arxiv_1908_09023.walkWord`,
  `Papers.arxiv_1908_09023.IsAcceptingWalk`, `Papers.arxiv_1908_09023.recognizedWordsOfLen`,
  `Papers.arxiv_1908_09023.recognizedFinsetOfLen`,
  `Papers.arxiv_1908_09023.recognizedLanguage`: finite edge walks, traced digit words, and
  recognized finite-word languages.
* `Papers.arxiv_1908_09023.IsRegularIntLanguage`,
  `Papers.arxiv_1908_09023.IsIrreducibleLanguage`,
  `Papers.arxiv_1908_09023.IsPrimitiveLanguage`: regular, irreducible, and primitive integer
  languages.
* `Papers.arxiv_1908_09023.letterMatrix`, `Papers.arxiv_1908_09023.letterMatrixReal`,
  `Papers.arxiv_1908_09023.transitionMatrix`, `Papers.arxiv_1908_09023.transitionMatrixReal`,
  `Papers.arxiv_1908_09023.wordMatrix`, `Papers.arxiv_1908_09023.wordMatrixReal`,
  `Papers.arxiv_1908_09023.initialVec`, `Papers.arxiv_1908_09023.terminalVec`: letter, word,
  and total transition matrices together with initial and terminal indicator vectors and exact
  walk-counting identities.
* `Papers.arxiv_1908_09023.IsRightResolving`,
  `Papers.arxiv_1908_09023.IsDeterministicAutomaton`,
  `Papers.arxiv_1908_09023.isIrreducibleLanguage_recognizedLanguage_of_isIrreducible`,
  `Papers.arxiv_1908_09023.isPrimitiveLanguage_recognizedLanguage_of_isPrimitive`:
  right-resolving and deterministic prefix-counting formulas, and irreducibility and primitivity of
  recognized languages from transition matrices.

## Source correspondence

* Peter J. Grabner, *Purity results for some arithmetically defined measures*, `arXiv:1908.09023v3`,
  Section 2 (`Sofic.tex`, lines 172–218) and Section 3 (`Sofic.tex`, lines 270–291).

## Formalization Notes

* In Section 3 (`Sofic.tex`, lines 285–289), the matrix product
  $\mathbf{v}_I^{\mathsf{T}} M_{\varepsilon_1} \cdots M_{\varepsilon_k} M^{n-k} \mathbf{v}_T$
  counts accepting paths in the underlying graph whose traced word starts with
  $\varepsilon_1 \cdots \varepsilon_k$; this equals the cardinality of the recognized word set
  $[\varepsilon_1, \dots, \varepsilon_k] \cap \mathcal{L}_n$ when distinct accepting paths trace
  distinct words, such as under `IsDeterministicAutomaton`. Both the general path-counting identity
  and the deterministic recognized-word cardinality identity are proved explicitly.
-/

public section

open scoped Matrix
open Set

namespace Papers.arxiv_1908_09023

/-! ### 1. Finite automata, edge walks, words, and languages -/

/-- A finite edge-labelled automaton over an integer alphabet `𝒜 ⊂ ℤ` on vertex type `V`. -/
structure LabeledAutomaton (V : Type*) where
  /-- Finite alphabet `𝒜 ⊂ ℤ` of integer digits. -/
  alphabet : Finset ℤ
  /-- Finite set of directed edges `E ⊆ V × V`. -/
  edges : Finset (V × V)
  /-- Edge-labelling map `ℓ : E → 𝒜`. -/
  label : edges → alphabet
  /-- Subset `I ⊆ V` of initial states. -/
  initial : Finset V
  /-- Subset `T ⊆ V` of terminal states. -/
  terminal : Finset V

section WalksAndLanguages

variable {V : Type*} (A : LabeledAutomaton V)

/-- A finite list of directed edges `e₁, …, eₙ` in `A` forms a valid path if the terminal vertex
of each edge coincides with the initial vertex of the consecutive edge. -/
def IsEdgeChain : List A.edges → Prop
  | [] => True
  | [_] => True
  | e₁ :: e₂ :: es => e₁.1.2 = e₂.1.1 ∧ IsEdgeChain (e₂ :: es)

/-- Definitional characterization of `IsEdgeChain` via `List.IsChain`. -/
theorem isEdgeChain_iff_isChain {p : List A.edges} :
    IsEdgeChain A p ↔ p.IsChain (fun e₁ e₂ ↦ e₁.1.2 = e₂.1.1) := by
  induction p with
  | nil => simp [IsEdgeChain]
  | cons e₁ es ih =>
    cases es with
    | nil => simp [IsEdgeChain]
    | cons e₂ rest => simp [IsEdgeChain, ih]

/-- Definitional unfolding of `IsEdgeChain` on the empty walk. -/
@[simp]
theorem isEdgeChain_nil : IsEdgeChain A [] := by trivial

/-- Any single edge forms a valid edge walk. -/
@[simp]
theorem isEdgeChain_singleton (e : A.edges) : IsEdgeChain A [e] := by trivial

/-- Consing an edge onto a non-empty list of edges preserves `IsEdgeChain` if and only if its
terminal vertex equals the initial vertex of the head edge and the tail is an edge chain. -/
@[simp, grind =]
theorem isEdgeChain_cons_cons (e₁ e₂ : A.edges) (es : List A.edges) :
    IsEdgeChain A (e₁ :: e₂ :: es) ↔ e₁.1.2 = e₂.1.1 ∧ IsEdgeChain A (e₂ :: es) := by rfl

/-- Appending two edge lists forms an edge chain if and only if both lists are edge chains and,
whenever both are non-empty, the last edge of the first meets the first edge of the second. -/
@[simp, grind =]
theorem isEdgeChain_append {p₁ p₂ : List A.edges} :
    IsEdgeChain A (p₁ ++ p₂) ↔
      IsEdgeChain A p₁ ∧ IsEdgeChain A p₂ ∧
        ∀ (h₁ : p₁ ≠ []) (h₂ : p₂ ≠ []), (p₁.getLast h₁).1.2 = (p₂.head h₂).1.1 := by
  rw [isEdgeChain_iff_isChain, isEdgeChain_iff_isChain, isEdgeChain_iff_isChain,
    List.isChain_append]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  cases p₁ with
  | nil => simp
  | cons a as =>
    cases p₂ with
    | nil => simp
    | cons b bs => simp [List.getLast?_eq_some_getLast]

/-- Pairwise adjacent indexing characterization of `IsEdgeChain`. -/
theorem isEdgeChain_iff_getElem {p : List A.edges} :
    IsEdgeChain A p ↔
      ∀ (i : ℕ) (hi : i + 1 < p.length), p[i].1.2 = p[i + 1].1.1 := by
  rw [isEdgeChain_iff_isChain, List.isChain_iff_getElem]

/-- A tail of a valid edge walk is a valid edge walk. -/
theorem IsEdgeChain.tail {p : List A.edges} (hp : IsEdgeChain A p) : IsEdgeChain A p.tail := by
  cases p with
  | nil => simp
  | cons e es =>
    cases es with
    | nil => simp
    | cons e₂ rest => exact hp.2

/-- A prefix `p.take k` of a valid edge walk `p` is a valid edge walk. -/
theorem IsEdgeChain.take {p : List A.edges} (hp : IsEdgeChain A p) (k : ℕ) :
    IsEdgeChain A (p.take k) := by
  rw [isEdgeChain_iff_getElem] at hp ⊢
  intro i hi
  rw [List.length_take] at hi
  rw [List.getElem_take, List.getElem_take]
  exact hp i (by omega)

/-- A suffix `p.drop k` of a valid edge walk `p` is a valid edge walk. -/
theorem IsEdgeChain.drop {p : List A.edges} (hp : IsEdgeChain A p) (k : ℕ) :
    IsEdgeChain A (p.drop k) := by
  rw [isEdgeChain_iff_getElem] at hp ⊢
  intro i hi
  rw [List.length_drop] at hi
  rw [List.getElem_drop, List.getElem_drop]
  simpa [Nat.add_assoc] using hp (k + i) (by omega)

/-- The word of integer digits `ℓ(e₁) ⋯ ℓ(eₙ)` traced by an edge list `p`. -/
def walkWord (p : List A.edges) : List ℤ :=
  p.map fun e ↦ (A.label e : ℤ)

/-- Definitional expansion of `walkWord`. -/
theorem walkWord_def (p : List A.edges) :
    walkWord A p = p.map fun e ↦ (A.label e : ℤ) := by rfl

/-- The word traced by an edge walk has the same length as the walk. -/
@[simp, grind =]
theorem length_walkWord (p : List A.edges) : (walkWord A p).length = p.length := by simp [walkWord]

/-- Indexing into `walkWord A p` reads the integer label of the corresponding edge. -/
@[simp, grind =]
theorem getElem_walkWord (p : List A.edges) (i : ℕ) (hi : i < (walkWord A p).length) :
    (walkWord A p)[i] = (A.label (p[i]'(by simpa using hi)) : ℤ) := by simp [walkWord]

/-- The empty edge walk traces the empty word. -/
@[simp, grind =]
theorem walkWord_nil : walkWord A [] = [] := by rfl

/-- Consing an edge prepends its integer label to `walkWord`. -/
@[simp, grind =]
theorem walkWord_cons (e : A.edges) (p : List A.edges) :
    walkWord A (e :: p) = (A.label e : ℤ) :: walkWord A p := by rfl

/-- A single edge traces a singleton word consisting of its integer label. -/
@[grind =]
theorem walkWord_singleton (e : A.edges) : walkWord A [e] = [(A.label e : ℤ)] := by rfl

/-- Concatenating two edge lists concatenates their traced words. -/
@[simp, grind =]
theorem walkWord_append (p₁ p₂ : List A.edges) :
    walkWord A (p₁ ++ p₂) = walkWord A p₁ ++ walkWord A p₂ := by simp [walkWord]

/-- Taking a prefix of an edge walk corresponds to taking the prefix of its traced word. -/
@[simp, grind =]
theorem walkWord_take (p : List A.edges) (k : ℕ) :
    walkWord A (p.take k) = (walkWord A p).take k := by simp [walkWord, List.map_take]

/-- Dropping a prefix of an edge walk corresponds to dropping the prefix of its traced word. -/
@[simp, grind =]
theorem walkWord_drop (p : List A.edges) (k : ℕ) :
    walkWord A (p.drop k) = (walkWord A p).drop k := by simp [walkWord, List.map_drop]

/-- Every letter appearing in `walkWord A p` belongs to the automaton alphabet `A.alphabet`. -/
theorem mem_alphabet_of_mem_walkWord {p : List A.edges} {a : ℤ} (ha : a ∈ walkWord A p) :
    a ∈ A.alphabet := by
  rw [walkWord, List.mem_map] at ha
  obtain ⟨e, _, rfl⟩ := ha
  exact (A.label e).2

/-- An accepting walk of positive length in `A` is a non-empty valid edge chain starting at an
initial state in `A.initial` and ending at a terminal state in `A.terminal`. -/
def IsAcceptingWalk (p : List A.edges) : Prop :=
  ∃ hp : p ≠ [], IsEdgeChain A p ∧ (p.head hp).1.1 ∈ A.initial ∧ (p.getLast hp).1.2 ∈ A.terminal

/-- Definitional expansion of `IsAcceptingWalk`. -/
theorem isAcceptingWalk_def (p : List A.edges) :
    IsAcceptingWalk A p =
      (∃ hp : p ≠ [],
        IsEdgeChain A p ∧ (p.head hp).1.1 ∈ A.initial ∧ (p.getLast hp).1.2 ∈ A.terminal) := by rfl

/-- Characterization of `IsAcceptingWalk`. -/
@[simp, grind =]
theorem isAcceptingWalk_iff {p : List A.edges} :
    IsAcceptingWalk A p ↔
      ∃ hp : p ≠ [],
        IsEdgeChain A p ∧ (p.head hp).1.1 ∈ A.initial ∧ (p.getLast hp).1.2 ∈ A.terminal := by rfl

/-- The set `ℒₙ` of words of length `n` recognized by `A`: for `n ≥ 1`, words traced by an
accepting walk of length `n`, and for `n = 0`, the singleton `{[]}` containing the empty word. -/
def recognizedWordsOfLen (n : ℕ) : Set (List ℤ) :=
  if n = 0 then {[]}
  else {w | ∃ p : List A.edges, p.length = n ∧ IsAcceptingWalk A p ∧ walkWord A p = w}

/-- Definitional expansion of `recognizedWordsOfLen`. -/
theorem recognizedWordsOfLen_def (n : ℕ) :
    recognizedWordsOfLen A n =
      if n = 0 then {[]}
      else {w | ∃ p : List A.edges, p.length = n ∧ IsAcceptingWalk A p ∧ walkWord A p = w} := by
  rfl

/-- At length `0`, `recognizedWordsOfLen A 0` is `{[]}`. -/
@[simp, grind =]
theorem recognizedWordsOfLen_zero : recognizedWordsOfLen A 0 = {[]} := by rfl

/-- Membership in `recognizedWordsOfLen A n` for `n ≥ 1`. -/
@[simp, grind =]
theorem mem_recognizedWordsOfLen_iff {n : ℕ} (hn : 1 ≤ n) {w : List ℤ} :
    w ∈ recognizedWordsOfLen A n ↔
      ∃ p : List A.edges, p.length = n ∧ IsAcceptingWalk A p ∧ walkWord A p = w := by
  have hn0 : n ≠ 0 := by omega
  simp [recognizedWordsOfLen, hn0]

/-- Every word in `recognizedWordsOfLen A n` has length `n`. -/
theorem length_of_mem_recognizedWordsOfLen {n : ℕ} {w : List ℤ}
    (hw : w ∈ recognizedWordsOfLen A n) : w.length = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp_all
  · obtain ⟨p, hp_len, _, rfl⟩ := (mem_recognizedWordsOfLen_iff A (by omega)).mp hw
    simp [hp_len]

/-- Every letter of a word in `recognizedWordsOfLen A n` belongs to `A.alphabet`. -/
theorem mem_alphabet_of_mem_recognizedWordsOfLen {n : ℕ} {w : List ℤ}
    (hw : w ∈ recognizedWordsOfLen A n) {a : ℤ} (ha : a ∈ w) : a ∈ A.alphabet := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp_all
  · obtain ⟨p, _, _, rfl⟩ := (mem_recognizedWordsOfLen_iff A (by omega)).mp hw
    exact mem_alphabet_of_mem_walkWord A ha

/-- Finite set version of `recognizedWordsOfLen A n` via `List.Vector A.edges n`. -/
noncomputable def recognizedFinsetOfLen (n : ℕ) : Finset (List ℤ) := by
  classical
  exact if n = 0 then {[]}
  else
    (Finset.univ : Finset (List.Vector A.edges n)).filter
      (fun v ↦ IsAcceptingWalk A v.toList) |>.image (fun v ↦ walkWord A v.toList)

/-- At length `0`, `recognizedFinsetOfLen A 0` is `{[]}`. -/
@[simp, grind =]
theorem recognizedFinsetOfLen_zero : recognizedFinsetOfLen A 0 = {[]} := by
  simp [recognizedFinsetOfLen]

/-- Coercing `recognizedFinsetOfLen A n` to `Set (List ℤ)` recovers `recognizedWordsOfLen A n`. -/
@[simp, grind =]
theorem coe_recognizedFinsetOfLen (n : ℕ) :
    (recognizedFinsetOfLen A n : Set (List ℤ)) = recognizedWordsOfLen A n := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp [recognizedFinsetOfLen, recognizedWordsOfLen]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    ext w
    simp only [recognizedFinsetOfLen, hn, ↓reduceIte, Finset.mem_coe, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_recognizedWordsOfLen_iff A hn1]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.toList, v.toList_length, hv, rfl⟩
    · rintro ⟨p, hp_len, hp_acc, rfl⟩
      exact ⟨⟨p, hp_len⟩, hp_acc, rfl⟩

/-- Membership in `recognizedFinsetOfLen A n` coincides with membership in
`recognizedWordsOfLen A n`. -/
@[simp, grind =]
theorem mem_recognizedFinsetOfLen_iff {n : ℕ} {w : List ℤ} :
    w ∈ recognizedFinsetOfLen A n ↔ w ∈ recognizedWordsOfLen A n := by
  rw [← Finset.mem_coe, coe_recognizedFinsetOfLen]

/-- The language `ℒ(𝒜) = {ε} ∪ ⋃_{n ≥ 1} ℒₙ` recognized by the automaton `A`. -/
def recognizedLanguage : Set (List ℤ) :=
  {[]} ∪ ⋃ n ≥ 1, recognizedWordsOfLen A n

/-- Definitional expansion of `recognizedLanguage`. -/
theorem recognizedLanguage_def :
    recognizedLanguage A = {[]} ∪ ⋃ n ≥ 1, recognizedWordsOfLen A n := by rfl

/-- The recognized language equals the full union `⋃ n : ℕ, recognizedWordsOfLen A n`. -/
theorem recognizedLanguage_eq_iUnion :
    recognizedLanguage A = ⋃ n : ℕ, recognizedWordsOfLen A n := by
  ext w
  simp only [recognizedLanguage, mem_union, mem_singleton_iff, mem_iUnion]
  constructor
  · rintro (rfl | ⟨n, _, hw⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨n, hw⟩
  · rintro ⟨n, hw⟩
    rcases eq_or_ne n 0 with rfl | hn
    · left; simpa using hw
    · right; exact ⟨n, by omega, hw⟩

/-- The empty word always belongs to `recognizedLanguage A`. -/
theorem nil_mem_recognizedLanguage : [] ∈ recognizedLanguage A := by
  exact Or.inl rfl

/-- Membership characterization for `recognizedLanguage A`. -/
@[simp, grind =]
theorem mem_recognizedLanguage_iff {w : List ℤ} :
    w ∈ recognizedLanguage A ↔ w ∈ recognizedWordsOfLen A w.length := by
  rw [recognizedLanguage_eq_iUnion, mem_iUnion]
  exact ⟨fun ⟨n, hw⟩ ↦ length_of_mem_recognizedWordsOfLen A hw ▸ hw, fun hw ↦ ⟨w.length, hw⟩⟩

/-- Every letter of any word in `recognizedLanguage A` belongs to `A.alphabet`. -/
theorem mem_alphabet_of_mem_recognizedLanguage {w : List ℤ}
    (hw : w ∈ recognizedLanguage A) {a : ℤ} (ha : a ∈ w) : a ∈ A.alphabet :=
  mem_alphabet_of_mem_recognizedWordsOfLen A (mem_recognizedLanguage_iff A |>.mp hw) ha

end WalksAndLanguages

/-- A language `L ⊆ 𝒜*` over a finite integer alphabet `alphabet` is regular if it is recognized
by some finite automaton on a finite vertex type. -/
def IsRegularIntLanguage (alphabet : Finset ℤ) (L : Set (List ℤ)) : Prop :=
  (∀ w ∈ L, ∀ a ∈ w, a ∈ alphabet) ∧
    ∃ (k : ℕ) (A : LabeledAutomaton (Fin k)), A.alphabet = alphabet ∧ recognizedLanguage A = L

/-- Definitional expansion of `IsRegularIntLanguage`. -/
theorem isRegularIntLanguage_def (alphabet : Finset ℤ) (L : Set (List ℤ)) :
    IsRegularIntLanguage alphabet L =
      ((∀ w ∈ L, ∀ a ∈ w, a ∈ alphabet) ∧
        ∃ (k : ℕ) (A : LabeledAutomaton (Fin k)),
          A.alphabet = alphabet ∧ recognizedLanguage A = L) := by rfl

/-- Characterization of `IsRegularIntLanguage`. -/
@[simp, grind =]
theorem isRegularIntLanguage_iff {alphabet : Finset ℤ} {L : Set (List ℤ)} :
    IsRegularIntLanguage alphabet L ↔
      (∀ w ∈ L, ∀ a ∈ w, a ∈ alphabet) ∧
        ∃ (k : ℕ) (A : LabeledAutomaton (Fin k)),
          A.alphabet = alphabet ∧ recognizedLanguage A = L := by rfl

/-- A language `L ⊆ 𝒜*` is irreducible if all its words take letters in `alphabet` and for any
`w₁, w₂ ∈ L` there exists a connecting word `w ∈ 𝒜*` such that `w₁ ++ w ++ w₂ ∈ L`. -/
def IsIrreducibleLanguage (alphabet : Finset ℤ) (L : Set (List ℤ)) : Prop :=
  (∀ w ∈ L, ∀ a ∈ w, a ∈ alphabet) ∧
    ∀ w₁ ∈ L, ∀ w₂ ∈ L, ∃ w : List ℤ, (∀ a ∈ w, a ∈ alphabet) ∧ w₁ ++ w ++ w₂ ∈ L

/-- Definitional expansion of `IsIrreducibleLanguage`. -/
theorem isIrreducibleLanguage_def (alphabet : Finset ℤ) (L : Set (List ℤ)) :
    IsIrreducibleLanguage alphabet L =
      ((∀ w ∈ L, ∀ a ∈ w, a ∈ alphabet) ∧
        ∀ w₁ ∈ L, ∀ w₂ ∈ L, ∃ w : List ℤ, (∀ a ∈ w, a ∈ alphabet) ∧ w₁ ++ w ++ w₂ ∈ L) := by rfl

/-- Characterization of `IsIrreducibleLanguage`. -/
@[simp, grind =]
theorem isIrreducibleLanguage_iff {alphabet : Finset ℤ} {L : Set (List ℤ)} :
    IsIrreducibleLanguage alphabet L ↔
      (∀ w ∈ L, ∀ a ∈ w, a ∈ alphabet) ∧
        ∀ w₁ ∈ L, ∀ w₂ ∈ L, ∃ w : List ℤ, (∀ a ∈ w, a ∈ alphabet) ∧ w₁ ++ w ++ w₂ ∈ L := by rfl

/-- A language `L ⊆ 𝒜*` is primitive if all its words take letters in `alphabet` and there exists
`N ∈ ℕ` such that for any `w₁, w₂ ∈ L` and any `n ≥ N`, there exists `w ∈ 𝒜*` of length `n` with
`w₁ ++ w ++ w₂ ∈ L`. -/
def IsPrimitiveLanguage (alphabet : Finset ℤ) (L : Set (List ℤ)) : Prop :=
  (∀ w ∈ L, ∀ a ∈ w, a ∈ alphabet) ∧
    ∃ N : ℕ, ∀ w₁ ∈ L, ∀ w₂ ∈ L, ∀ n ≥ N,
      ∃ w : List ℤ, w.length = n ∧ (∀ a ∈ w, a ∈ alphabet) ∧ w₁ ++ w ++ w₂ ∈ L

/-- Definitional expansion of `IsPrimitiveLanguage`. -/
theorem isPrimitiveLanguage_def (alphabet : Finset ℤ) (L : Set (List ℤ)) :
    IsPrimitiveLanguage alphabet L =
      ((∀ w ∈ L, ∀ a ∈ w, a ∈ alphabet) ∧
        ∃ N : ℕ, ∀ w₁ ∈ L, ∀ w₂ ∈ L, ∀ n ≥ N,
          ∃ w : List ℤ, w.length = n ∧ (∀ a ∈ w, a ∈ alphabet) ∧ w₁ ++ w ++ w₂ ∈ L) := by rfl

/-- Characterization of `IsPrimitiveLanguage`. -/
@[simp, grind =]
theorem isPrimitiveLanguage_iff {alphabet : Finset ℤ} {L : Set (List ℤ)} :
    IsPrimitiveLanguage alphabet L ↔
      (∀ w ∈ L, ∀ a ∈ w, a ∈ alphabet) ∧
        ∃ N : ℕ, ∀ w₁ ∈ L, ∀ w₂ ∈ L, ∀ n ≥ N,
          ∃ w : List ℤ, w.length = n ∧ (∀ a ∈ w, a ∈ alphabet) ∧ w₁ ++ w ++ w₂ ∈ L := by rfl

/-- Every primitive integer language is irreducible. -/
theorem IsPrimitiveLanguage.isIrreducibleLanguage {alphabet : Finset ℤ} {L : Set (List ℤ)}
    (hL : IsPrimitiveLanguage alphabet L) : IsIrreducibleLanguage alphabet L := by
  obtain ⟨halph, N, hN⟩ := hL
  refine ⟨halph, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  obtain ⟨w, _, hw_alph, hw_mem⟩ := hN w₁ hw₁ w₂ hw₂ N le_rfl
  exact ⟨w, hw_alph, hw_mem⟩

/-! ### 2. Transition matrices, indicator vectors, and walk counting -/

section TransitionMatrices

variable {V : Type*} (A : LabeledAutomaton V)

/-- The `ℕ`-valued `a`-transition matrix `Mₐ` of `A`, with `(i, j)`-entry `1` if `(i, j) ∈ A.edges`
has label `a`, and `0` otherwise. -/
noncomputable def letterMatrix (a : ℤ) : Matrix V V ℕ := by
  classical
  exact Matrix.of fun i j ↦
    if h : (i, j) ∈ A.edges then
      if (A.label ⟨(i, j), h⟩ : ℤ) = a then 1 else 0
    else 0

/-- Definitional entry formula for `letterMatrix`. -/
theorem letterMatrix_apply [DecidableEq V] (a : ℤ) (i j : V) :
    letterMatrix A a i j =
      if h : (i, j) ∈ A.edges then
        if (A.label ⟨(i, j), h⟩ : ℤ) = a then 1 else 0
      else 0 := by
  classical
  simp only [letterMatrix, Matrix.of_apply]
  split_ifs <;> rfl

/-- `letterMatrix A a i j = 1` if and only if `(i, j)` is an edge of `A` with label `a`. -/
theorem letterMatrix_apply_eq_one_iff {a : ℤ} {i j : V} :
    letterMatrix A a i j = 1 ↔
      ∃ h : (i, j) ∈ A.edges, (A.label ⟨(i, j), h⟩ : ℤ) = a := by
  classical
  rw [letterMatrix_apply]
  split_ifs with h₁ h₂
  · exact ⟨fun _ ↦ ⟨h₁, h₂⟩, fun _ ↦ rfl⟩
  · exact ⟨by simp, fun ⟨_, h⟩ ↦ absurd h h₂⟩
  · exact ⟨by simp, fun ⟨h, _⟩ ↦ absurd h h₁⟩

/-- `letterMatrix A a i j > 0` if and only if `(i, j)` is an edge of `A` with label `a`. -/
theorem letterMatrix_apply_pos_iff {a : ℤ} {i j : V} :
    0 < letterMatrix A a i j ↔
      ∃ h : (i, j) ∈ A.edges, (A.label ⟨(i, j), h⟩ : ℤ) = a := by
  classical
  rw [letterMatrix_apply]
  split_ifs with h₁ h₂
  · exact ⟨fun _ ↦ ⟨h₁, h₂⟩, fun _ ↦ Nat.zero_lt_one⟩
  · exact ⟨by simp, fun ⟨_, h⟩ ↦ absurd h h₂⟩
  · exact ⟨by simp, fun ⟨h, _⟩ ↦ absurd h h₁⟩

/-- Entry `(i, j)` of `letterMatrix A a` is at most `1`. -/
theorem letterMatrix_apply_le_one (a : ℤ) (i j : V) :
    letterMatrix A a i j ≤ 1 := by
  classical
  rw [letterMatrix_apply]
  split_ifs <;> omega

/-- If `a ∉ A.alphabet`, then `letterMatrix A a = 0`. -/
theorem letterMatrix_eq_zero_of_notMem {a : ℤ} (ha : a ∉ A.alphabet) :
    letterMatrix A a = 0 := by
  classical
  ext i j
  rw [letterMatrix_apply, Matrix.zero_apply]
  split_ifs with h₁ h₂
  · exact absurd (h₂ ▸ (A.label ⟨(i, j), h₁⟩).2) ha
  · rfl
  · rfl

/-- The `ℝ`-valued `a`-transition matrix `(Mₐ)_ℝ` obtained by casting `letterMatrix A a`. -/
noncomputable def letterMatrixReal (a : ℤ) : Matrix V V ℝ :=
  (letterMatrix A a).map Nat.cast

/-- Definitional expansion of `letterMatrixReal`. -/
theorem letterMatrixReal_def (a : ℤ) :
    letterMatrixReal A a = (letterMatrix A a).map Nat.cast := by rfl

/-- Entrywise cast formula for `letterMatrixReal`. -/
@[simp, grind =]
theorem letterMatrixReal_apply (a : ℤ) (i j : V) :
    letterMatrixReal A a i j = (letterMatrix A a i j : ℝ) := by rfl

/-- Every entry of `letterMatrixReal A a` is nonnegative. -/
theorem letterMatrixReal_nonneg (a : ℤ) (i j : V) :
    0 ≤ letterMatrixReal A a i j :=
  Nat.cast_nonneg _

/-- The `ℕ`-valued total transition matrix `M = ∑_{a ∈ 𝒜} Mₐ` of `A`. -/
noncomputable def transitionMatrix : Matrix V V ℕ :=
  ∑ a ∈ A.alphabet, letterMatrix A a

/-- Definitional expansion of `transitionMatrix`. -/
theorem transitionMatrix_def :
    transitionMatrix A = ∑ a ∈ A.alphabet, letterMatrix A a := by rfl

/-- Entry `(i, j)` of `transitionMatrix A` is `1` if `(i, j) ∈ A.edges` and `0` otherwise. -/
@[simp, grind =]
theorem transitionMatrix_apply [DecidableEq V] (i j : V) :
    transitionMatrix A i j = if (i, j) ∈ A.edges then 1 else 0 := by
  classical
  rw [transitionMatrix, Matrix.sum_apply]
  split_ifs with h
  · have hmem : (A.label ⟨(i, j), h⟩ : ℤ) ∈ A.alphabet := (A.label ⟨(i, j), h⟩).2
    have hsum :
        (∑ x ∈ A.alphabet, letterMatrix A x i j) =
          ∑ x ∈ A.alphabet, if (A.label ⟨(i, j), h⟩ : ℤ) = x then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [letterMatrix_apply, h]
    rw [hsum, Finset.sum_ite_eq]
    simp [hmem]
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [letterMatrix_apply, h]

/-- `0 < transitionMatrix A i j` if and only if `(i, j) ∈ A.edges`. -/
theorem transitionMatrix_apply_pos_iff (i j : V) :
    0 < transitionMatrix A i j ↔ (i, j) ∈ A.edges := by
  classical
  rw [transitionMatrix_apply]
  split_ifs with h <;> simp [h]

/-- The `ℝ`-valued total transition matrix `M_ℝ = ∑_{a ∈ 𝒜} (Mₐ)_ℝ` of `A`. -/
noncomputable def transitionMatrixReal : Matrix V V ℝ :=
  ∑ a ∈ A.alphabet, letterMatrixReal A a

/-- Definitional expansion of `transitionMatrixReal`. -/
theorem transitionMatrixReal_def :
    transitionMatrixReal A = ∑ a ∈ A.alphabet, letterMatrixReal A a := by rfl

/-- `transitionMatrixReal A` equals the entrywise cast of `transitionMatrix A`. -/
theorem transitionMatrixReal_eq_map_cast :
    transitionMatrixReal A = (transitionMatrix A).map Nat.cast := by
  ext i j
  simp [transitionMatrixReal, transitionMatrix, Matrix.sum_apply]

/-- Entrywise cast formula for `transitionMatrixReal`. -/
@[simp, grind =]
theorem transitionMatrixReal_apply (i j : V) :
    transitionMatrixReal A i j = (transitionMatrix A i j : ℝ) := by
  rw [transitionMatrixReal_eq_map_cast, Matrix.map_apply]

/-- Every entry of `transitionMatrixReal A` is nonnegative. -/
theorem transitionMatrixReal_nonneg (i j : V) : 0 ≤ transitionMatrixReal A i j := by
  rw [transitionMatrixReal_apply]; exact Nat.cast_nonneg _

/-- Entrywise positivity of `transitionMatrixReal A` characterizes membership in `A.edges`. -/
theorem transitionMatrixReal_apply_pos_iff (i j : V) :
    0 < transitionMatrixReal A i j ↔ (i, j) ∈ A.edges := by
  rw [transitionMatrixReal_apply, Nat.cast_pos, transitionMatrix_apply_pos_iff]

/-- Powers of `transitionMatrixReal A` agree with entrywise casts of powers of
`transitionMatrix A`. -/
theorem transitionMatrixReal_pow [Fintype V] [DecidableEq V] (n : ℕ) :
    transitionMatrixReal A ^ n = (transitionMatrix A ^ n).map Nat.cast := by
  rw [transitionMatrixReal_eq_map_cast]
  exact (Matrix.map_pow (transitionMatrix A) (Nat.castRingHom ℝ) n).symm

/-- Entrywise cast formula for powers of `transitionMatrixReal A`. -/
@[simp, grind =]
theorem transitionMatrixReal_pow_apply [Fintype V] [DecidableEq V] (n : ℕ) (i j : V) :
    (transitionMatrixReal A ^ n) i j = ((transitionMatrix A ^ n) i j : ℝ) := by
  rw [transitionMatrixReal_pow, Matrix.map_apply]

/-- The `ℕ`-valued word transition matrix `M_w = M_{w₁} ⋯ M_{wₖ}` of `w : List ℤ`. -/
noncomputable def wordMatrix [Fintype V] [DecidableEq V] (w : List ℤ) : Matrix V V ℕ :=
  (w.map (letterMatrix A)).prod

/-- Definitional expansion of `wordMatrix`. -/
theorem wordMatrix_def [Fintype V] [DecidableEq V] (w : List ℤ) :
    wordMatrix A w = (w.map (letterMatrix A)).prod := by rfl

/-- On the empty word, `wordMatrix A []` is the identity matrix `1`. -/
@[simp, grind =]
theorem wordMatrix_nil [Fintype V] [DecidableEq V] : wordMatrix A [] = 1 := by rfl

/-- Consing a letter left-multiplies `wordMatrix` by `letterMatrix A a`. -/
@[simp, grind =]
theorem wordMatrix_cons [Fintype V] [DecidableEq V] (a : ℤ) (w : List ℤ) :
    wordMatrix A (a :: w) = letterMatrix A a * wordMatrix A w := by simp [wordMatrix]

/-- On a singleton word `[a]`, `wordMatrix A [a] = letterMatrix A a`. -/
@[grind =]
theorem wordMatrix_singleton [Fintype V] [DecidableEq V] (a : ℤ) :
    wordMatrix A [a] = letterMatrix A a := by simp [wordMatrix]

/-- Concatenating words multiplies their `wordMatrix` matrices. -/
@[simp, grind =]
theorem wordMatrix_append [Fintype V] [DecidableEq V] (w₁ w₂ : List ℤ) :
    wordMatrix A (w₁ ++ w₂) = wordMatrix A w₁ * wordMatrix A w₂ := by
  simp [wordMatrix, List.map_append, List.prod_append]

/-- If `w` contains a letter outside `A.alphabet`, then `wordMatrix A w = 0`. -/
theorem wordMatrix_eq_zero_of_exists_not_mem_alphabet [Fintype V] [DecidableEq V] {w : List ℤ}
    (hw : ∃ a ∈ w, a ∉ A.alphabet) : wordMatrix A w = 0 := by
  induction w with
  | nil => obtain ⟨_, ha, _⟩ := hw; cases ha
  | cons b bs ih =>
    obtain ⟨a, ha_mem, ha_not⟩ := hw
    rw [List.mem_cons] at ha_mem
    rw [wordMatrix_cons]
    rcases ha_mem with rfl | ha_bs
    · rw [letterMatrix_eq_zero_of_notMem A ha_not, zero_mul]
    · rw [ih ⟨a, ha_bs, ha_not⟩, mul_zero]

/-- The `ℝ`-valued word transition matrix `(M_w)_ℝ` of `w : List ℤ`. -/
noncomputable def wordMatrixReal [Fintype V] [DecidableEq V] (w : List ℤ) : Matrix V V ℝ :=
  (w.map (letterMatrixReal A)).prod

/-- Definitional expansion of `wordMatrixReal`. -/
theorem wordMatrixReal_def [Fintype V] [DecidableEq V] (w : List ℤ) :
    wordMatrixReal A w = (w.map (letterMatrixReal A)).prod := by rfl

/-- `wordMatrixReal A w` equals the entrywise cast of `wordMatrix A w`. -/
theorem wordMatrixReal_eq_map_cast [Fintype V] [DecidableEq V] (w : List ℤ) :
    wordMatrixReal A w = (wordMatrix A w).map Nat.cast := by
  induction w with
  | nil => ext i j; simp [wordMatrixReal, wordMatrix, Matrix.one_apply]
  | cons a ws ih =>
    rw [wordMatrixReal, List.map_cons, List.prod_cons, ← wordMatrixReal, ih, wordMatrix_cons]
    ext i j; simp [Matrix.mul_apply]

/-- Entrywise cast formula for `wordMatrixReal`. -/
@[simp, grind =]
theorem wordMatrixReal_apply [Fintype V] [DecidableEq V] (w : List ℤ) (i j : V) :
    wordMatrixReal A w i j = (wordMatrix A w i j : ℝ) := by
  rw [wordMatrixReal_eq_map_cast, Matrix.map_apply]

/-- On the empty word, `wordMatrixReal A [] = 1`. -/
@[simp, grind =]
theorem wordMatrixReal_nil [Fintype V] [DecidableEq V] : wordMatrixReal A [] = 1 := by rfl

/-- Consing a letter left-multiplies `wordMatrixReal` by `letterMatrixReal A a`. -/
@[simp, grind =]
theorem wordMatrixReal_cons [Fintype V] [DecidableEq V] (a : ℤ) (w : List ℤ) :
    wordMatrixReal A (a :: w) = letterMatrixReal A a * wordMatrixReal A w := by
  simp [wordMatrixReal]

/-- On a singleton word `[a]`, `wordMatrixReal A [a] = letterMatrixReal A a`. -/
@[grind =]
theorem wordMatrixReal_singleton [Fintype V] [DecidableEq V] (a : ℤ) :
    wordMatrixReal A [a] = letterMatrixReal A a := by simp [wordMatrixReal]

/-- Concatenating words multiplies their `wordMatrixReal` matrices. -/
@[simp, grind =]
theorem wordMatrixReal_append [Fintype V] [DecidableEq V] (w₁ w₂ : List ℤ) :
    wordMatrixReal A (w₁ ++ w₂) = wordMatrixReal A w₁ * wordMatrixReal A w₂ := by
  simp [wordMatrixReal, List.map_append, List.prod_append]

/-- Every entry of `wordMatrixReal A w` is nonnegative. -/
theorem wordMatrixReal_nonneg [Fintype V] [DecidableEq V] (w : List ℤ) (i j : V) :
    0 ≤ wordMatrixReal A w i j := by
  rw [wordMatrixReal_apply]; exact Nat.cast_nonneg _

/-- If `w` contains a letter outside `A.alphabet`, then `wordMatrixReal A w = 0`. -/
theorem wordMatrixReal_eq_zero_of_exists_not_mem_alphabet [Fintype V] [DecidableEq V] {w : List ℤ}
    (hw : ∃ a ∈ w, a ∉ A.alphabet) : wordMatrixReal A w = 0 := by
  ext i j; simp [wordMatrix_eq_zero_of_exists_not_mem_alphabet A hw]

/-- Summing `wordMatrix A w` over all words of length `k` in `A.alphabet` yields
`transitionMatrix A ^ k`. -/
theorem sum_wordMatrix_vector [Fintype V] [DecidableEq V] (k : ℕ) :
    (∑ v : List.Vector A.alphabet k, wordMatrix A (v.toList.map Subtype.val)) =
      transitionMatrix A ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have heq :
        (∑ v : List.Vector A.alphabet (m + 1), wordMatrix A (v.toList.map Subtype.val)) =
          ∑ p : A.alphabet × List.Vector A.alphabet m,
            letterMatrix A p.1.1 * wordMatrix A (p.2.toList.map Subtype.val) := by
      refine Fintype.sum_equiv
        { toFun := fun v ↦ (v.head, v.tail)
          invFun := fun p ↦ p.1 ::ᵥ p.2
          left_inv := fun v ↦ List.Vector.cons_head_tail v
          right_inv := fun p ↦ Prod.ext (List.Vector.head_cons p.1 p.2)
            (List.Vector.tail_cons p.1 p.2) }
        _ _ fun v ↦ ?_
      cases v using List.Vector.casesOn with | cons a rest =>
      simp [List.Vector.head_cons, List.Vector.tail_cons, List.Vector.toList_cons]
    rw [heq, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ih, ← Finset.sum_mul]
    have hsum_a : (∑ a : A.alphabet, letterMatrix A a.1) = transitionMatrix A := by
      simp [transitionMatrix, Finset.univ_eq_attach, Finset.sum_attach]
    rw [hsum_a, pow_succ']

/-- The indicator vector `v_I : V → ℝ` of the initial state set `A.initial`. -/
noncomputable def initialVec : V → ℝ := by
  classical exact fun v ↦ if v ∈ A.initial then 1 else 0

/-- Definitional entry formula for `initialVec`. -/
@[simp, grind =]
theorem initialVec_apply [DecidableEq V] (v : V) :
    initialVec A v = if v ∈ A.initial then 1 else 0 := by
  classical simp only [initialVec]; split_ifs <;> rfl

/-- Every entry of `initialVec A` is nonnegative. -/
theorem initialVec_nonneg (v : V) : 0 ≤ initialVec A v := by
  classical rw [initialVec_apply]; split_ifs; exacts [zero_le_one, le_rfl]

/-- `0 < initialVec A v` if and only if `v ∈ A.initial`. -/
theorem initialVec_pos_iff (v : V) : 0 < initialVec A v ↔ v ∈ A.initial := by
  classical rw [initialVec_apply]; split_ifs with h <;> simp [h]

/-- The indicator vector `v_T : V → ℝ` of the terminal state set `A.terminal`. -/
noncomputable def terminalVec : V → ℝ := by
  classical exact fun v ↦ if v ∈ A.terminal then 1 else 0

/-- Definitional entry formula for `terminalVec`. -/
@[simp, grind =]
theorem terminalVec_apply [DecidableEq V] (v : V) :
    terminalVec A v = if v ∈ A.terminal then 1 else 0 := by
  classical simp only [terminalVec]; split_ifs <;> rfl

/-- Every entry of `terminalVec A` is nonnegative. -/
theorem terminalVec_nonneg (v : V) : 0 ≤ terminalVec A v := by
  classical rw [terminalVec_apply]; split_ifs; exacts [zero_le_one, le_rfl]

/-- `0 < terminalVec A v` if and only if `v ∈ A.terminal`. -/
theorem terminalVec_pos_iff (v : V) : 0 < terminalVec A v ↔ v ∈ A.terminal := by
  classical rw [terminalVec_apply]; split_ifs with h <;> simp [h]

/-! #### Exact walk-counting identities -/

/-- Finite set of valid edge walks of length `w.length` from `u` to `v` tracing a non-empty word
`w` (viewed via `List.Vector A.edges w.length`). -/
noncomputable def wordWalkFinset (w : List ℤ) (u v : V) :
    Finset (List.Vector A.edges w.length) := by
  classical
  exact Finset.univ.filter fun p ↦
    ∃ hp : p.toList ≠ [],
      IsEdgeChain A p.toList ∧
        (p.toList.head hp).1.1 = u ∧ (p.toList.getLast hp).1.2 = v ∧ walkWord A p.toList = w

/-- Membership characterization for `wordWalkFinset A w u v`. -/
@[simp, grind =]
theorem mem_wordWalkFinset_iff {w : List ℤ} {u v : V} {p : List.Vector A.edges w.length} :
    p ∈ wordWalkFinset A w u v ↔
      ∃ hp : p.toList ≠ [],
        IsEdgeChain A p.toList ∧ (p.toList.head hp).1.1 = u ∧
          (p.toList.getLast hp).1.2 = v ∧ walkWord A p.toList = w := by
  classical
  simp [wordWalkFinset]

private theorem card_wordWalkFinset_eq_wordMatrix [Fintype V] [DecidableEq V] :
    ∀ {w : List ℤ} (_hw : w ≠ []) (u v : V),
      (wordWalkFinset A w u v).card = wordMatrix A w u v
  | [], hw, _, _ => absurd rfl hw
  | [a], _, u, v => by
    classical
    simp only [wordMatrix_singleton, letterMatrix_apply]
    split_ifs with h₁ h₂
    · let e₀ : A.edges := ⟨(u, v), h₁⟩
      have hcard : wordWalkFinset A [a] u v = {e₀ ::ᵥ List.Vector.nil} := by
        ext p
        cases p using List.Vector.casesOn with | cons e rest =>
        cases rest using List.Vector.casesOn with | nil =>
        simp only [mem_wordWalkFinset_iff, Finset.mem_singleton, List.Vector.toList_cons,
          List.Vector.toList_nil]
        refine ⟨fun ⟨_, _, hhead, hlast, _⟩ ↦ ?_, fun hp_eq ↦ ?_⟩
        · simp only [List.head_cons, List.getLast_singleton] at hhead hlast
          have he : e = e₀ := Subtype.ext (Prod.ext hhead hlast)
          rw [he]
        · have he : e = e₀ := by simpa [List.Vector.head_cons] using congrArg List.Vector.head hp_eq
          rw [he]; exact ⟨List.cons_ne_nil _ _, trivial, rfl, rfl, by simp [e₀, h₂]⟩
      rw [hcard, Finset.card_singleton]
    · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
      cases p using List.Vector.casesOn with | cons e rest =>
      cases rest using List.Vector.casesOn with | nil =>
      obtain ⟨_, _, hhead, hlast, hword⟩ := (mem_wordWalkFinset_iff A).mp hp
      simp only [List.Vector.toList_cons, List.Vector.toList_nil, List.head_cons,
        List.getLast_singleton, walkWord_singleton, List.cons.injEq, and_true] at hhead hlast hword
      have he : e = ⟨(u, v), h₁⟩ := Subtype.ext (Prod.ext hhead hlast)
      exact h₂ (he ▸ hword)
    · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
      cases p using List.Vector.casesOn with | cons e rest =>
      cases rest using List.Vector.casesOn with | nil =>
      obtain ⟨_, _, hhead, hlast, _⟩ := (mem_wordWalkFinset_iff A).mp hp
      simp only [List.Vector.toList_cons, List.Vector.toList_nil, List.head_cons,
        List.getLast_singleton] at hhead hlast
      have huv : (u, v) = e.1 := Prod.ext hhead.symm hlast.symm
      exact h₁ (huv ▸ e.2)
  | a :: b :: ws, _, u, v => by
    classical
    rw [wordMatrix_cons, Matrix.mul_apply]
    simp_rw [← card_wordWalkFinset_eq_wordMatrix (List.cons_ne_nil b ws) _ v]
    have hpart : wordWalkFinset A (a :: b :: ws) u v =
        Finset.univ.biUnion fun z : V ↦
          (wordWalkFinset A (a :: b :: ws) u v).filter fun p ↦ p.head.1.2 = z := by ext p; simp
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases huz : ∃ h : (u, z) ∈ A.edges, (A.label ⟨(u, z), h⟩ : ℤ) = a
      · obtain ⟨huz_mem, huz_lbl⟩ := huz
        rw [(letterMatrix_apply_eq_one_iff A).mpr ⟨huz_mem, huz_lbl⟩, one_mul]
        let e₀ : A.edges := ⟨(u, z), huz_mem⟩
        refine Finset.card_bij (fun p _ ↦ p.tail) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ htail ↦ ?_)
          (fun q hq ↦ ⟨e₀ ::ᵥ q, ?_, List.Vector.tail_cons e₀ q⟩)
        · cases p using List.Vector.casesOn with | cons e rest =>
          cases rest using List.Vector.casesOn with | cons e₂ rest₂ =>
          simp only [Finset.mem_filter, mem_wordWalkFinset_iff, List.Vector.head_cons,
            List.Vector.tail_cons, List.Vector.toList_cons] at hp ⊢
          obtain ⟨⟨_, hch, _, hlast, hword⟩, hez⟩ := hp
          simp only [isEdgeChain_cons_cons, walkWord_cons, List.cons.injEq] at hch hword
          exact ⟨List.cons_ne_nil _ _, hch.2, by simp [← hch.1, hez], by simpa using hlast,
            by simpa [walkWord_cons] using hword.2⟩
        · cases p₁ using List.Vector.casesOn with | cons e₁ r₁ =>
          cases p₂ using List.Vector.casesOn with | cons e₂ r₂ =>
          simp only [Finset.mem_filter, mem_wordWalkFinset_iff, List.Vector.head_cons,
            List.Vector.tail_cons, List.Vector.toList_cons] at hp₁ hp₂ htail
          subst htail
          rw [show e₁ = e₀ from Subtype.ext (Prod.ext hp₁.1.choose_spec.2.1 hp₁.2),
            show e₂ = e₀ from Subtype.ext (Prod.ext hp₂.1.choose_spec.2.1 hp₂.2)]
        · cases q using List.Vector.casesOn with | cons e₂ r₂ =>
          simp only [Finset.mem_filter, mem_wordWalkFinset_iff, List.Vector.toList_cons,
            List.Vector.head_cons] at hq ⊢
          obtain ⟨_, hch, hhead, hlast, hword⟩ := hq
          simp only [List.head_cons] at hhead
          exact ⟨⟨List.cons_ne_nil _ _, ⟨hhead.symm, hch⟩, rfl, by simpa using hlast,
            by simp [e₀, huz_lbl, hword]⟩, rfl⟩
      · have hl0 : letterMatrix A a u z = 0 := by
          by_contra hne
          exact huz ((letterMatrix_apply_pos_iff A).mp (Nat.pos_of_ne_zero hne))
        rw [hl0, zero_mul]
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
        cases p using List.Vector.casesOn with | cons e rest =>
        cases rest using List.Vector.casesOn with | cons e₂ rest₂ =>
        simp only [Finset.mem_filter, mem_wordWalkFinset_iff, List.Vector.head_cons,
          List.Vector.toList_cons] at hp
        obtain ⟨⟨_, _, hhead, _, hword⟩, hez⟩ := hp
        simp only [List.head_cons, walkWord_cons, List.cons.injEq] at hhead hword
        have heq_uv : (u, z) = e.1 := Prod.ext hhead.symm hez.symm
        have huz_edge : (u, z) ∈ A.edges := heq_uv ▸ e.2
        have he_eq : (⟨(u, z), huz_edge⟩ : A.edges) = e := Subtype.ext heq_uv
        exact huz ⟨huz_edge, by rw [he_eq]; exact hword.1⟩
    · intro z₁ _ z₂ _ hz
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
        hz ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

private def mkEdgeVec {n : ℕ} (l : List A.edges) (hl : l.length = n) : List.Vector A.edges n :=
  ⟨l, hl⟩

@[simp]
private theorem toList_mkEdgeVec {n : ℕ} (l : List A.edges) (hl : l.length = n) :
    (mkEdgeVec A l hl).toList = l := rfl

private noncomputable def wordWalkEquiv (w : List ℤ) (u v : V) :
    wordWalkFinset A w u v ≃
      { p : List A.edges //
        ∃ hp : p ≠ [],
          IsEdgeChain A p ∧ (p.head hp).1.1 = u ∧ (p.getLast hp).1.2 = v ∧ walkWord A p = w } where
  toFun pv := ⟨pv.1.toList, (mem_wordWalkFinset_iff A).mp pv.2⟩
  invFun p :=
    ⟨mkEdgeVec A p.1 (by obtain ⟨_, _, _, _, h⟩ := p.2; simpa using congrArg List.length h),
      (mem_wordWalkFinset_iff A).mpr p.2⟩
  left_inv _ := Subtype.ext (List.Vector.toList_injective rfl)
  right_inv _ := rfl

/-- For any non-empty word `w : List ℤ`, entry `(u, v)` of `wordMatrix A w` equals the exact
cardinality of the subtype of valid edge walks in `A` from `u` to `v` whose label sequence is `w`.
-/
theorem wordMatrix_apply_eq_card_walks [Fintype V] [DecidableEq V] {w : List ℤ} (hw : w ≠ [])
    (u v : V) :
    ∀ [Fintype { p : List A.edges //
        ∃ hp : p ≠ [],
          IsEdgeChain A p ∧ (p.head hp).1.1 = u ∧ (p.getLast hp).1.2 = v ∧ walkWord A p = w }],
      wordMatrix A w u v =
        Fintype.card { p : List A.edges //
          ∃ hp : p ≠ [],
            IsEdgeChain A p ∧ (p.head hp).1.1 = u ∧
              (p.getLast hp).1.2 = v ∧ walkWord A p = w } := by
  intro _
  rw [← card_wordWalkFinset_eq_wordMatrix A hw u v, ← Fintype.card_coe]
  exact Fintype.card_congr (wordWalkEquiv A w u v)

/-- Canonical `Fintype` structure on valid edge walks from `u` to `v` tracing `w`. -/
@[instance_reducible]
noncomputable def fintypeWordWalks (w : List ℤ) (u v : V) :
    Fintype { p : List A.edges //
      ∃ hp : p ≠ [],
        IsEdgeChain A p ∧ (p.head hp).1.1 = u ∧ (p.getLast hp).1.2 = v ∧ walkWord A p = w } :=
  Fintype.ofEquiv (wordWalkFinset A w u v) (wordWalkEquiv A w u v)

/-- Entry `(u, v)` of `wordMatrix A w` (for `w ≠ []`) equals `(wordWalkFinset A w u v).card`. -/
theorem wordMatrix_apply_eq_card_wordWalkFinset [Fintype V] [DecidableEq V] {w : List ℤ}
    (hw : w ≠ []) (u v : V) :
    wordMatrix A w u v = (wordWalkFinset A w u v).card :=
  (card_wordWalkFinset_eq_wordMatrix A hw u v).symm

/-- Entry `(u, v)` of `wordMatrix A w` (for `w ≠ []`) is strictly positive if and only if there
exists a valid edge walk from `u` to `v` tracing `w`. -/
theorem wordMatrix_apply_pos_iff_exists_walk [Fintype V] [DecidableEq V] {w : List ℤ}
    (hw : w ≠ []) (u v : V) :
    0 < wordMatrix A w u v ↔
      ∃ p : List A.edges, ∃ hp : p ≠ [],
        IsEdgeChain A p ∧ (p.head hp).1.1 = u ∧ (p.getLast hp).1.2 = v ∧ walkWord A p = w := by
  rw [wordMatrix_apply_eq_card_wordWalkFinset A hw u v, Finset.card_pos]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.toList, (mem_wordWalkFinset_iff A).mp hp⟩, fun ⟨p, hp⟩ ↦ ?_⟩
  have hlen : p.length = w.length := by
    obtain ⟨_, _, _, _, h⟩ := hp; simpa using congrArg List.length h
  exact ⟨mkEdgeVec A p hlen, (mem_wordWalkFinset_iff A).mpr hp⟩

/-- `wordMatrix A w ≠ 0` (for `w ≠ []`) if and only if some valid edge walk in `A` traces `w`. -/
theorem wordMatrix_ne_zero_iff_exists_walk [Fintype V] [DecidableEq V] {w : List ℤ} (hw : w ≠ []) :
    wordMatrix A w ≠ 0 ↔ ∃ p : List A.edges, IsEdgeChain A p ∧ walkWord A p = w := by
  constructor
  · intro hne
    have hex : ∃ u v : V, 0 < wordMatrix A w u v := by
      by_contra! hall
      exact hne (Matrix.ext fun u v ↦ Nat.eq_zero_of_le_zero (hall u v))
    obtain ⟨u, v, huv⟩ := hex
    obtain ⟨p, _, hch, _, _, hword⟩ := (wordMatrix_apply_pos_iff_exists_walk A hw u v).mp huv
    exact ⟨p, hch, hword⟩
  · rintro ⟨p, hch, rfl⟩ hzero
    have hp : p ≠ [] := fun h ↦ hw (by simp [h])
    have hpos : 0 < wordMatrix A (walkWord A p) (p.head hp).1.1 (p.getLast hp).1.2 :=
      (wordMatrix_apply_pos_iff_exists_walk A hw _ _).mpr ⟨p, hp, hch, rfl, rfl, rfl⟩
    rw [hzero, Matrix.zero_apply] at hpos
    exact lt_irrefl 0 hpos

/-- Finite set of all valid edge walks of length `m` from `u` to `v` (for `m ≥ 1`). -/
private noncomputable def lenWalkFinset (m : ℕ) (u v : V) :
    Finset (List.Vector A.edges m) := by
  classical exact Finset.univ.filter fun p ↦
    ∃ hp : p.toList ≠ [],
      IsEdgeChain A p.toList ∧ (p.toList.head hp).1.1 = u ∧ (p.toList.getLast hp).1.2 = v

private theorem mem_lenWalkFinset_iff {m : ℕ} {u v : V} {p : List.Vector A.edges m} :
    p ∈ lenWalkFinset A m u v ↔
      ∃ hp : p.toList ≠ [],
        IsEdgeChain A p.toList ∧ (p.toList.head hp).1.1 = u ∧ (p.toList.getLast hp).1.2 = v := by
  classical simp [lenWalkFinset]

private theorem card_lenWalkFinset_eq_pow_transitionMatrix [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) (u v : V) :
    (lenWalkFinset A m u v).card = (transitionMatrix A ^ m) u v := by
  classical
  rw [← sum_wordMatrix_vector A m, Matrix.sum_apply]
  have hpart : lenWalkFinset A m u v =
      Finset.univ.biUnion fun w : List.Vector A.alphabet m ↦
        (lenWalkFinset A m u v).filter
          fun p ↦ walkWord A p.toList = w.toList.map Subtype.val := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun hp ↦ ⟨p.map A.label, hp, by simp [walkWord, List.Vector.toList_map]⟩,
      fun ⟨_, hp, _⟩ ↦ hp⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hw_ne : w.toList.map Subtype.val ≠ [] := by
      intro h; have hlen := congrArg List.length h; simp [List.Vector.toList_length] at hlen; omega
    rw [← card_wordWalkFinset_eq_wordMatrix A hw_ne u v]
    have hlen : (w.toList.map Subtype.val).length = m := by simp
    refine Finset.card_bij
      (fun p _ ↦ mkEdgeVec A p.toList (p.toList_length.trans hlen.symm))
      (fun p hp ↦ ?_)
      (fun _ _ _ _ heq ↦
        List.Vector.toList_injective (by simpa using congrArg List.Vector.toList heq))
      (fun q hq ↦ ?_)
    · obtain ⟨hp_mem, hword⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_ne, hch, hhead, hlast⟩ := (mem_lenWalkFinset_iff A).mp hp_mem
      exact (mem_wordWalkFinset_iff A).mpr ⟨hp_ne, hch, hhead, hlast, hword⟩
    · obtain ⟨hq_ne, hch, hhead, hlast, hword⟩ := (mem_wordWalkFinset_iff A).mp hq
      exact ⟨mkEdgeVec A q.toList (q.toList_length.trans hlen),
        Finset.mem_filter.mpr ⟨(mem_lenWalkFinset_iff A).mpr ⟨hq_ne, hch, hhead, hlast⟩, hword⟩,
        List.Vector.toList_injective rfl⟩
  · intro w₁ _ w₂ _ hw
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hw ?_
    have hval : w₁.toList.map Subtype.val = w₂.toList.map Subtype.val :=
      (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    exact List.Vector.toList_injective (List.map_injective_iff.mpr Subtype.val_injective hval)

/-- Entry `(u, v)` of `transitionMatrix A ^ m` (for `m ≥ 1`) is positive if and only if there is
a valid edge walk of length `m` from `u` to `v`. -/
theorem transitionMatrix_pow_apply_pos_iff [Fintype V] [DecidableEq V] {m : ℕ} (hm : 1 ≤ m)
    (u v : V) :
    0 < (transitionMatrix A ^ m) u v ↔
      ∃ p : List A.edges, ∃ hp : p ≠ [],
        p.length = m ∧ IsEdgeChain A p ∧ (p.head hp).1.1 = u ∧ (p.getLast hp).1.2 = v := by
  rw [← card_lenWalkFinset_eq_pow_transitionMatrix A hm u v, Finset.card_pos]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hp_ne, hch, hhead, hlast⟩ := (mem_lenWalkFinset_iff A).mp hp
    exact ⟨p.toList, hp_ne, p.toList_length, hch, hhead, hlast⟩
  · rintro ⟨p, hp_ne, hp_len, hch, hhead, hlast⟩
    exact ⟨mkEdgeVec A p hp_len, (mem_lenWalkFinset_iff A).mpr ⟨hp_ne, hch, hhead, hlast⟩⟩

private theorem append_walk_props {p₁ p₂ : List A.edges} (hp₁ : p₁ ≠ []) (hp₂ : p₂ ≠ [])
    (hch₁ : IsEdgeChain A p₁) (hch₂ : IsEdgeChain A p₂)
    (hjoin : (p₁.getLast hp₁).1.2 = (p₂.head hp₂).1.1) :
    ∃ hp : p₁ ++ p₂ ≠ [],
      IsEdgeChain A (p₁ ++ p₂) ∧
        ((p₁ ++ p₂).head hp).1.1 = (p₁.head hp₁).1.1 ∧
        ((p₁ ++ p₂).getLast hp).1.2 = (p₂.getLast hp₂).1.2 := by
  have hp : p₁ ++ p₂ ≠ [] := by simp [hp₁]
  refine ⟨hp, (isEdgeChain_append A).mpr ⟨hch₁, hch₂, fun _ _ ↦ hjoin⟩, ?_, ?_⟩
  · cases p₁ with
    | nil => exact absurd rfl hp₁
    | cons _ _ => rfl
  · have hlast_eq : ∀ (l : List A.edges) (hl : l ++ p₂ ≠ []),
        (l ++ p₂).getLast hl = p₂.getLast hp₂ := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons _ es ih =>
        intro _; have hes : es ++ p₂ ≠ [] := by simp [hp₂]
        exact (List.getLast_cons hes).trans (ih hes)
    rw [hlast_eq p₁ hp]

/-- Finite set of walks of length `n` from `u` to `v` whose traced word has prefix `w`. -/
private noncomputable def prefixWalkFinset (w : List ℤ) (n : ℕ) (u v : V) :
    Finset (List.Vector A.edges n) := by
  classical exact Finset.univ.filter fun p ↦
    ∃ hp : p.toList ≠ [],
      IsEdgeChain A p.toList ∧
        (p.toList.head hp).1.1 = u ∧ (p.toList.getLast hp).1.2 = v ∧ w <+: walkWord A p.toList

private theorem mem_prefixWalkFinset_iff {w : List ℤ} {n : ℕ} {u v : V}
    {p : List.Vector A.edges n} :
    p ∈ prefixWalkFinset A w n u v ↔
      ∃ hp : p.toList ≠ [],
        IsEdgeChain A p.toList ∧
          (p.toList.head hp).1.1 = u ∧ (p.toList.getLast hp).1.2 = v ∧
          w <+: walkWord A p.toList := by
  classical simp [prefixWalkFinset]

private theorem card_prefixWalkFinset_eq [Fintype V] [DecidableEq V] {w : List ℤ} {n : ℕ}
    (hn : 1 ≤ n) (hwn : w.length ≤ n) (u v : V) :
    (prefixWalkFinset A w n u v).card =
      (wordMatrix A w * transitionMatrix A ^ (n - w.length)) u v := by
  classical
  rcases eq_or_ne w [] with rfl | hw_ne
  · simp only [List.length_nil, Nat.sub_zero, wordMatrix_nil, one_mul]
    rw [← card_lenWalkFinset_eq_pow_transitionMatrix A hn u v]
    congr 1; ext p; simp [mem_prefixWalkFinset_iff, mem_lenWalkFinset_iff]
  · have hw_pos : 1 ≤ w.length := List.length_pos_iff.mpr hw_ne
    rcases eq_or_lt_of_le hwn with rfl | hlen_lt
    · simp only [Nat.sub_self, pow_zero, mul_one]
      rw [← card_wordWalkFinset_eq_wordMatrix A hw_ne u v]
      congr 1; ext p
      simp only [mem_prefixWalkFinset_iff, mem_wordWalkFinset_iff]
      refine exists_congr fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      exact ⟨fun hpre ↦ ((List.prefix_iff_eq_take.mp hpre).trans
        (List.take_of_length_le (by simp))).symm, fun hword ↦ by rw [hword]⟩
    · have hrem : 1 ≤ n - w.length := by omega
      rw [Matrix.mul_apply]
      have hpart : prefixWalkFinset A w n u v =
          Finset.univ.biUnion fun z : V ↦
            (prefixWalkFinset A w n u v).filter
              fun p ↦ (p.toList[w.length - 1]'(by simp; omega)).1.2 = z := by ext p; simp
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← card_wordWalkFinset_eq_wordMatrix A hw_ne u z,
          ← card_lenWalkFinset_eq_pow_transitionMatrix A hrem z v, ← Finset.card_product]
        have htake_len : ∀ p : List.Vector A.edges n,
            (p.toList.take w.length).length = w.length := fun p ↦ by
          rw [List.length_take, p.toList_length, Nat.min_eq_left hwn]
        have hdrop_len : ∀ p : List.Vector A.edges n,
            (p.toList.drop w.length).length = n - w.length := fun p ↦ by
          rw [List.length_drop, p.toList_length]
        refine Finset.card_bij
          (fun p _ ↦
            (mkEdgeVec A (p.toList.take w.length) (htake_len p),
             mkEdgeVec A (p.toList.drop w.length) (hdrop_len p)))
          (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_)
        · obtain ⟨hp_mem, hz⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp_ne, hch, hhead, hlast, hpre⟩ := (mem_prefixWalkFinset_iff A).mp hp_mem
          have htake_ne : p.toList.take w.length ≠ [] := fun h ↦ by
            have hl := htake_len p; rw [h, List.length_nil] at hl; omega
          have hdrop_ne : p.toList.drop w.length ≠ [] := fun h ↦ by
            have hl := hdrop_len p; rw [h, List.length_nil] at hl; omega
          have hlast_take : (p.toList.take w.length).getLast htake_ne =
              p.toList[w.length - 1]'(by simp; omega) := by
            rw [List.getLast_eq_getElem, List.getElem_take]
            simp [htake_len p]
          have hhead_drop : (p.toList.drop w.length).head hdrop_ne =
              p.toList[w.length]'(by simp; omega) := by rw [List.head_eq_getElem]; simp
          have hjoin : (p.toList[w.length - 1]'(by simp; omega)).1.2 =
              (p.toList[w.length]'(by simp; omega)).1.1 := by
            simpa [Nat.sub_add_cancel hw_pos] using
              (isEdgeChain_iff_getElem A).mp hch (w.length - 1) (by simp; omega)
          refine Finset.mem_product.mpr ⟨(mem_wordWalkFinset_iff A).mpr ?_,
            (mem_lenWalkFinset_iff A).mpr ?_⟩
          · dsimp only [toList_mkEdgeVec]
            refine ⟨htake_ne, IsEdgeChain.take A hch w.length, ?_, by simpa [hlast_take] using hz,
              by rw [walkWord_take]; exact (List.prefix_iff_eq_take.mp hpre).symm⟩
            rw [List.head_eq_getElem] at hhead ⊢; simpa using hhead
          · dsimp only [toList_mkEdgeVec]
            refine ⟨hdrop_ne, IsEdgeChain.drop A hch w.length, by rw [hhead_drop, ← hjoin, hz], ?_⟩
            have hidx_last : w.length + (n - w.length - 1) = n - 1 := by omega
            rw [List.getLast_eq_getElem, List.getElem_drop]
            rw [List.getLast_eq_getElem] at hlast
            simpa [hdrop_len p, hidx_last] using hlast
        · have htake : p₁.toList.take w.length = p₂.toList.take w.length :=
            congrArg (fun r ↦ r.1.toList) heq
          have hdrop : p₁.toList.drop w.length = p₂.toList.drop w.length :=
            congrArg (fun r ↦ r.2.toList) heq
          apply List.Vector.toList_injective
          rw [← List.take_append_drop w.length p₁.toList, htake, hdrop, List.take_append_drop]
        · obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
          obtain ⟨hq₁_ne, hch₁, hhead₁, hlast₁, hword₁⟩ := (mem_wordWalkFinset_iff A).mp hq₁
          obtain ⟨hq₂_ne, hch₂, hhead₂, hlast₂⟩ := (mem_lenWalkFinset_iff A).mp hq₂
          let plist := q.1.toList ++ q.2.toList
          have hplen : plist.length = n := by simp [plist, hwn]
          obtain ⟨hp_ne, hch_p, hhead_p, hlast_p⟩ :=
            append_walk_props A hq₁_ne hq₂_ne hch₁ hch₂ (hlast₁.trans hhead₂.symm)
          refine ⟨mkEdgeVec A plist hplen, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨(mem_prefixWalkFinset_iff A).mpr ?_, ?_⟩
            · dsimp only [toList_mkEdgeVec]
              refine ⟨hp_ne, hch_p, hhead_p.trans hhead₁, hlast_p.trans hlast₂, ?_⟩
              rw [walkWord_append, hword₁]; exact List.prefix_append _ _
            · simp only [toList_mkEdgeVec]
              have hidx : plist[w.length - 1]'(by simp [hplen]; omega) =
                  q.1.toList.getLast hq₁_ne := by
                rw [List.getElem_append_left (by simp; omega), List.getLast_eq_getElem]; simp
              rw [hidx]; exact hlast₁
          · ext1 <;> apply List.Vector.toList_injective <;> simp [plist]
      · intro z₁ _ z₂ _ hz
        exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
          hz ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

/-- Finite set of accepting walks of length `n` whose traced word starts with prefix `w`. -/
noncomputable def acceptingPrefixWalkFinset (w : List ℤ) (n : ℕ) :
    Finset (List.Vector A.edges n) := by
  classical
  exact Finset.univ.filter fun p ↦ IsAcceptingWalk A p.toList ∧ w <+: walkWord A p.toList

/-- Membership in `acceptingPrefixWalkFinset A w n`. -/
@[simp, grind =]
theorem mem_acceptingPrefixWalkFinset_iff {w : List ℤ} {n : ℕ} {p : List.Vector A.edges n} :
    p ∈ acceptingPrefixWalkFinset A w n ↔
      IsAcceptingWalk A p.toList ∧ w <+: walkWord A p.toList := by
  classical simp [acceptingPrefixWalkFinset]

/-- Exact path-counting identity: for `1 ≤ n` and `w.length ≤ n` (covering both `1 ≤ w.length ≤ n`
and `w = []`), `v_Iᵀ (M_w M^{n - |w|}) v_T` equals the number of accepting walks of length `n` in
`A` whose traced word has prefix `w`. -/
theorem vecMul_wordMatrixReal_mul_pow_dotProduct_terminalVec [Fintype V] [DecidableEq V]
    {w : List ℤ} {n : ℕ} (hn : 1 ≤ n) (hwn : w.length ≤ n) :
    (initialVec A ᵥ* (wordMatrixReal A w * transitionMatrixReal A ^ (n - w.length))) ⬝ᵥ
        terminalVec A =
      (acceptingPrefixWalkFinset A w n).card := by
  classical
  have hmat : ∀ i j : V,
      (wordMatrixReal A w * transitionMatrixReal A ^ (n - w.length)) i j =
        ((wordMatrix A w * transitionMatrix A ^ (n - w.length)) i j : ℝ) := fun i j ↦ by
    simp [Matrix.mul_apply]
  have hpart : acceptingPrefixWalkFinset A w n =
      Finset.biUnion (A.initial ×ˢ A.terminal) fun uv ↦
        prefixWalkFinset A w n uv.1 uv.2 := by
    ext p
    simp only [mem_acceptingPrefixWalkFinset_iff, isAcceptingWalk_iff, Finset.mem_biUnion,
      Finset.mem_product, mem_prefixWalkFinset_iff]
    constructor
    · rintro ⟨⟨hp_ne, hch, hi, ht⟩, hpre⟩
      exact ⟨((p.toList.head hp_ne).1.1, (p.toList.getLast hp_ne).1.2), ⟨hi, ht⟩,
        hp_ne, hch, rfl, rfl, hpre⟩
    · rintro ⟨⟨_, _⟩, ⟨hu, hv⟩, hp_ne, hch, rfl, rfl, hpre⟩
      exact ⟨⟨hp_ne, hch, hu, hv⟩, hpre⟩
  rw [hpart, Finset.card_biUnion]
  · simp_rw [card_prefixWalkFinset_eq A hn hwn]
    rw [Nat.cast_sum, Finset.sum_product]
    simp only [dotProduct, Matrix.vecMul, hmat, initialVec_apply, terminalVec_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    let F : V → V → ℝ := fun u v ↦
      ((wordMatrix A w * transitionMatrix A ^ (n - w.length)) u v : ℝ)
    change (∑ u : V, ∑ v : V,
        (if u ∈ A.initial then (1 : ℝ) else 0) * F u v * (if v ∈ A.terminal then 1 else 0)) =
      ∑ u ∈ A.initial, ∑ v ∈ A.terminal, F u v
    have hinner : ∀ u : V,
        (∑ v : V,
          (if u ∈ A.initial then (1 : ℝ) else 0) * F u v * (if v ∈ A.terminal then 1 else 0)) =
        if u ∈ A.initial then ∑ v ∈ A.terminal, F u v else 0 := fun u ↦ by
      by_cases hu : u ∈ A.initial
      · simp only [hu, ↓reduceIte, one_mul, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        congr 1; ext v; simp
      · simp [hu]
    simp_rw [hinner, ← Finset.sum_filter]
    congr 1; ext u; simp
  · intro uv₁ _ uv₂ _ huv
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ huv ?_
    obtain ⟨_, _, hu₁, hv₁, _⟩ := (mem_prefixWalkFinset_iff A).mp hp₁
    obtain ⟨_, _, hu₂, hv₂, _⟩ := (mem_prefixWalkFinset_iff A).mp hp₂
    exact Prod.ext (hu₁.symm.trans hu₂) (hv₁.symm.trans hv₂)

/-! #### Right-resolving and deterministic automata, irreducibility, and primitivity -/

/-- An automaton `A` is right-resolving if for every state `v : V` and letter `a : ℤ` there is at
most one outgoing edge from `v` with label `a`. -/
def IsRightResolving : Prop :=
  ∀ (v : V) (a : ℤ) (e₁ e₂ : A.edges),
    e₁.1.1 = v → e₂.1.1 = v → (A.label e₁ : ℤ) = a → (A.label e₂ : ℤ) = a → e₁ = e₂

/-- Definitional expansion of `IsRightResolving`. -/
theorem isRightResolving_def :
    IsRightResolving A =
      ∀ (v : V) (a : ℤ) (e₁ e₂ : A.edges),
        e₁.1.1 = v → e₂.1.1 = v → (A.label e₁ : ℤ) = a → (A.label e₂ : ℤ) = a → e₁ = e₂ := by rfl

/-- Characterization of `IsRightResolving`. -/
@[simp, grind =]
theorem isRightResolving_iff :
    IsRightResolving A ↔
      ∀ (v : V) (a : ℤ) (e₁ e₂ : A.edges),
        e₁.1.1 = v → e₂.1.1 = v → (A.label e₁ : ℤ) = a → (A.label e₂ : ℤ) = a → e₁ = e₂ := by rfl

/-- In a right-resolving automaton, two non-empty valid edge walks starting at the same vertex and
tracing the same word are equal. -/
theorem IsRightResolving.eq_of_walkWord_eq (hrr : IsRightResolving A)
    {p₁ p₂ : List A.edges} (hp₁ : p₁ ≠ []) (hp₂ : p₂ ≠ [])
    (hch₁ : IsEdgeChain A p₁) (hch₂ : IsEdgeChain A p₂)
    (hinit : (p₁.head hp₁).1.1 = (p₂.head hp₂).1.1)
    (hword : walkWord A p₁ = walkWord A p₂) : p₁ = p₂ := by
  induction p₁ generalizing p₂ with
  | nil => exact absurd rfl hp₁
  | cons e₁ r₁ ih =>
    cases p₂ with
    | nil => exact absurd rfl hp₂
    | cons e₂ r₂ =>
      simp only [List.head_cons, walkWord_cons, List.cons.injEq] at hinit hword
      have he : e₁ = e₂ := hrr e₁.1.1 (A.label e₁ : ℤ) e₁ e₂ rfl hinit.symm rfl hword.1.symm
      subst he
      rcases r₁ with _ | ⟨f₁, r₁'⟩ <;> rcases r₂ with _ | ⟨f₂, r₂'⟩
      · rfl
      · simp at hword
      · simp at hword
      · exact congrArg (e₁ :: ·) (ih (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          hch₁.2 hch₂.2 (hch₁.1.symm.trans hch₂.1) hword.2)

/-- An automaton `A` is deterministic if it has at most one initial state (`A.initial.card ≤ 1`)
and for every state `v : V` and letter `a : ℤ` there is at most one outgoing edge from `v` with
label `a`. -/
def IsDeterministicAutomaton : Prop :=
  A.initial.card ≤ 1 ∧
    ∀ (v : V) (a : ℤ) (e₁ e₂ : A.edges),
      e₁.1.1 = v → e₂.1.1 = v → (A.label e₁ : ℤ) = a → (A.label e₂ : ℤ) = a → e₁ = e₂

/-- Definitional expansion of `IsDeterministicAutomaton`. -/
theorem isDeterministicAutomaton_def :
    IsDeterministicAutomaton A =
      (A.initial.card ≤ 1 ∧
        ∀ (v : V) (a : ℤ) (e₁ e₂ : A.edges),
          e₁.1.1 = v → e₂.1.1 = v → (A.label e₁ : ℤ) = a → (A.label e₂ : ℤ) = a → e₁ = e₂) := by
  rfl

/-- Characterization of `IsDeterministicAutomaton`. -/
@[simp, grind =]
theorem isDeterministicAutomaton_iff :
    IsDeterministicAutomaton A ↔
      A.initial.card ≤ 1 ∧
        ∀ (v : V) (a : ℤ) (e₁ e₂ : A.edges),
          e₁.1.1 = v → e₂.1.1 = v → (A.label e₁ : ℤ) = a → (A.label e₂ : ℤ) = a → e₁ = e₂ := by
  rfl

/-- Every deterministic automaton is right-resolving. -/
theorem IsDeterministicAutomaton.isRightResolving (hdet : IsDeterministicAutomaton A) :
    IsRightResolving A := by exact hdet.2

/-- In a deterministic automaton, two non-empty valid edge walks starting at the same vertex and
tracing the same word are equal. -/
theorem IsDeterministicAutomaton.eq_of_walkWord_eq (hdet : IsDeterministicAutomaton A)
    {p₁ p₂ : List A.edges} (hp₁ : p₁ ≠ []) (hp₂ : p₂ ≠ [])
    (hch₁ : IsEdgeChain A p₁) (hch₂ : IsEdgeChain A p₂)
    (hinit : (p₁.head hp₁).1.1 = (p₂.head hp₂).1.1)
    (hword : walkWord A p₁ = walkWord A p₂) : p₁ = p₂ :=
  IsRightResolving.eq_of_walkWord_eq A (IsDeterministicAutomaton.isRightResolving A hdet)
    hp₁ hp₂ hch₁ hch₂ hinit hword

/-- Under `IsDeterministicAutomaton A`, for `1 ≤ n` and `w.length ≤ n`, the matrix product
`v_Iᵀ (M_w M^{n - |w|}) v_T` equals the exact cardinality of
`(recognizedFinsetOfLen A n).filter (fun u ↦ w <+: u)`. -/
theorem IsDeterministicAutomaton.vecMul_wordMatrixReal_mul_pow_eq_card_filter
    [Fintype V] [DecidableEq V] (hdet : IsDeterministicAutomaton A) {w : List ℤ} {n : ℕ}
    (hn : 1 ≤ n) (hwn : w.length ≤ n) :
    (initialVec A ᵥ* (wordMatrixReal A w * transitionMatrixReal A ^ (n - w.length))) ⬝ᵥ
        terminalVec A =
      ((recognizedFinsetOfLen A n).filter (fun u ↦ w <+: u)).card := by
  rw [vecMul_wordMatrixReal_mul_pow_dotProduct_terminalVec A hn hwn]
  congr 1
  refine Finset.card_bij (fun p _ ↦ walkWord A p.toList)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hword ↦ ?_) (fun u hu ↦ ?_)
  · obtain ⟨hacc, hpre⟩ := (mem_acceptingPrefixWalkFinset_iff A).mp hp
    refine Finset.mem_filter.mpr ⟨?_, hpre⟩
    rw [mem_recognizedFinsetOfLen_iff, mem_recognizedWordsOfLen_iff A hn]
    exact ⟨p.toList, p.toList_length, hacc, rfl⟩
  · obtain ⟨⟨hp₁_ne, hch₁, hi₁, _⟩, _⟩ := (mem_acceptingPrefixWalkFinset_iff A).mp hp₁
    obtain ⟨⟨hp₂_ne, hch₂, hi₂, _⟩, _⟩ := (mem_acceptingPrefixWalkFinset_iff A).mp hp₂
    exact List.Vector.toList_injective (IsDeterministicAutomaton.eq_of_walkWord_eq A hdet
      hp₁_ne hp₂_ne hch₁ hch₂ (Finset.card_le_one.mp hdet.1 _ hi₁ _ hi₂) hword)
  · obtain ⟨hu_mem, hpre⟩ := Finset.mem_filter.mp hu
    rw [mem_recognizedFinsetOfLen_iff, mem_recognizedWordsOfLen_iff A hn] at hu_mem
    obtain ⟨p, hp_len, hacc, rfl⟩ := hu_mem
    exact ⟨mkEdgeVec A p hp_len, (mem_acceptingPrefixWalkFinset_iff A).mpr ⟨hacc, hpre⟩, rfl⟩

/-- Specialization of `IsDeterministicAutomaton.vecMul_wordMatrixReal_mul_pow_eq_card_filter` at
`w = []`: `(initialVec A ᵥ* transitionMatrixReal A ^ n) ⬝ᵥ terminalVec A` equals
`(recognizedFinsetOfLen A n).card` for `n ≥ 1`. -/
theorem IsDeterministicAutomaton.vecMul_pow_transitionMatrixReal_eq_card_recognizedFinsetOfLen
    [Fintype V] [DecidableEq V] (hdet : IsDeterministicAutomaton A) {n : ℕ} (hn : 1 ≤ n) :
    (initialVec A ᵥ* transitionMatrixReal A ^ n) ⬝ᵥ terminalVec A =
      (recognizedFinsetOfLen A n).card := by
  simpa using
    IsDeterministicAutomaton.vecMul_wordMatrixReal_mul_pow_eq_card_filter A hdet (w := []) hn
      (Nat.zero_le n)

/-- The word traced by any accepting walk in `A` belongs to `recognizedLanguage A`. -/
theorem IsAcceptingWalk.walkWord_mem_recognizedLanguage {p : List A.edges}
    (hp : IsAcceptingWalk A p) : walkWord A p ∈ recognizedLanguage A := by
  have ⟨hp_ne, _⟩ := hp
  have hlen : 1 ≤ (walkWord A p).length := by
    rw [length_walkWord]; exact List.length_pos_iff.mpr hp_ne
  rw [mem_recognizedLanguage_iff, mem_recognizedWordsOfLen_iff A hlen]
  exact ⟨p, length_walkWord A p ▸ rfl, hp, rfl⟩

private theorem append_three_accepting {p₁ p p₂ : List A.edges}
    (hp₁ : p₁ ≠ []) (hp : p ≠ []) (hp₂ : p₂ ≠ [])
    (hch₁ : IsEdgeChain A p₁) (hch : IsEdgeChain A p) (hch₂ : IsEdgeChain A p₂)
    (hi₁ : (p₁.head hp₁).1.1 ∈ A.initial) (ht₂ : (p₂.getLast hp₂).1.2 ∈ A.terminal)
    (hhead : (p.head hp).1.1 = (p₁.getLast hp₁).1.2)
    (hlast : (p.getLast hp).1.2 = (p₂.head hp₂).1.1) :
    walkWord A p₁ ++ walkWord A p ++ walkWord A p₂ ∈ recognizedLanguage A := by
  obtain ⟨h12_ne, hch12, hhead12, hlast12⟩ :=
    append_walk_props A hp₁ hp hch₁ hch hhead.symm
  obtain ⟨hq_ne, hch_q, hhead_q, hlast_q⟩ :=
    append_walk_props A h12_ne hp₂ hch12 hch₂ (hlast12.trans hlast)
  have hacc : IsAcceptingWalk A ((p₁ ++ p) ++ p₂) :=
    ⟨hq_ne, hch_q, by rwa [hhead_q, hhead12], by rwa [hlast_q]⟩
  simpa [walkWord_append] using IsAcceptingWalk.walkWord_mem_recognizedLanguage A hacc

/-- If `(transitionMatrixReal A).IsIrreducible`, then `recognizedLanguage A` is an irreducible
language over `A.alphabet`. -/
theorem isIrreducibleLanguage_recognizedLanguage_of_isIrreducible [Finite V]
    (hirr : (transitionMatrixReal A).IsIrreducible) :
    IsIrreducibleLanguage A.alphabet (recognizedLanguage A) := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨fun w hw a ha ↦ mem_alphabet_of_mem_recognizedLanguage A hw ha, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  rcases eq_or_ne w₁ [] with rfl | hw₁_ne
  · exact ⟨[], by simp, by simpa using hw₂⟩
  · rcases eq_or_ne w₂ [] with rfl | hw₂_ne
    · exact ⟨[], by simp, by simpa using hw₁⟩
    · obtain ⟨p₁, _, ⟨hp₁_ne, hch₁, hi₁, _⟩, rfl⟩ :=
        (mem_recognizedWordsOfLen_iff A (List.length_pos_iff.mpr hw₁_ne)).mp
          ((mem_recognizedLanguage_iff A).mp hw₁)
      obtain ⟨p₂, _, ⟨hp₂_ne, hch₂, _, ht₂⟩, rfl⟩ :=
        (mem_recognizedWordsOfLen_iff A (List.length_pos_iff.mpr hw₂_ne)).mp
          ((mem_recognizedLanguage_iff A).mp hw₂)
      obtain ⟨k, hk_pos, hk_entry⟩ :=
        (Matrix.isIrreducible_iff_exists_pow_pos (transitionMatrixReal_nonneg A)).mp hirr
          (p₁.getLast hp₁_ne).1.2 (p₂.head hp₂_ne).1.1
      rw [transitionMatrixReal_pow_apply, Nat.cast_pos] at hk_entry
      obtain ⟨p, hp_ne, _, hp_ch, hp_head, hp_last⟩ :=
        (transitionMatrix_pow_apply_pos_iff A hk_pos _ _).mp hk_entry
      exact ⟨walkWord A p, fun a ha ↦ mem_alphabet_of_mem_walkWord A ha,
        append_three_accepting A hp₁_ne hp_ne hp₂_ne hch₁ hp_ch hch₂ hi₁ ht₂ hp_head hp_last⟩

/-- If `(transitionMatrixReal A).IsPrimitive` and both `A.initial` and `A.terminal` are nonempty,
then `recognizedLanguage A` is a primitive language over `A.alphabet`. -/
theorem isPrimitiveLanguage_recognizedLanguage_of_isPrimitive [Fintype V] [DecidableEq V]
    (hprim : (transitionMatrixReal A).IsPrimitive) (hI : A.initial.Nonempty)
    (hT : A.terminal.Nonempty) :
    IsPrimitiveLanguage A.alphabet (recognizedLanguage A) := by
  obtain ⟨k, hk_pos, hk_all⟩ := hprim.exists_pos_pow
  have hconn : ∀ m ≥ k, ∀ u v : V,
      ∃ p : List A.edges, ∃ hp : p ≠ [],
        p.length = m ∧ IsEdgeChain A p ∧ (p.head hp).1.1 = u ∧ (p.getLast hp).1.2 = v := by
    intro m hm u v
    have hreal : 0 < (transitionMatrixReal A ^ m) u v :=
      Matrix.pow_apply_pos_of_le hprim.nonneg hk_pos hk_all hm u v
    rw [transitionMatrixReal_pow_apply, Nat.cast_pos] at hreal
    exact (transitionMatrix_pow_apply_pos_iff A (by omega) u v).mp hreal
  refine ⟨fun w hw a ha ↦ mem_alphabet_of_mem_recognizedLanguage A hw ha, k, ?_⟩
  intro w₁ hw₁ w₂ hw₂ n hn
  obtain ⟨u₀, hu₀⟩ := hI
  obtain ⟨v₀, hv₀⟩ := hT
  rcases eq_or_ne w₁ [] with rfl | hw₁_ne
  · rcases eq_or_ne w₂ [] with rfl | hw₂_ne
    · obtain ⟨p, hp_ne, hp_len, hp_ch, hp_head, hp_last⟩ := hconn n hn u₀ v₀
      have hacc : IsAcceptingWalk A p := ⟨hp_ne, hp_ch, by rwa [hp_head], by rwa [hp_last]⟩
      exact ⟨walkWord A p, by simp [hp_len], fun a ha ↦ mem_alphabet_of_mem_walkWord A ha,
        by simpa using IsAcceptingWalk.walkWord_mem_recognizedLanguage A hacc⟩
    · obtain ⟨p₂, _, ⟨hp₂_ne, hch₂, _, ht₂⟩, rfl⟩ :=
        (mem_recognizedWordsOfLen_iff A (List.length_pos_iff.mpr hw₂_ne)).mp
          ((mem_recognizedLanguage_iff A).mp hw₂)
      obtain ⟨p, hp_ne, hp_len, hp_ch, hp_head, hp_last⟩ := hconn n hn u₀ (p₂.head hp₂_ne).1.1
      obtain ⟨hq_ne, hch_q, hhead_q, hlast_q⟩ :=
        append_walk_props A hp_ne hp₂_ne hp_ch hch₂ hp_last
      have hacc : IsAcceptingWalk A (p ++ p₂) :=
        ⟨hq_ne, hch_q, by rwa [hhead_q, hp_head], by rwa [hlast_q]⟩
      exact ⟨walkWord A p, by simp [hp_len], fun a ha ↦ mem_alphabet_of_mem_walkWord A ha,
        by simpa [walkWord_append] using IsAcceptingWalk.walkWord_mem_recognizedLanguage A hacc⟩
  · obtain ⟨p₁, _, ⟨hp₁_ne, hch₁, hi₁, _⟩, rfl⟩ :=
      (mem_recognizedWordsOfLen_iff A (List.length_pos_iff.mpr hw₁_ne)).mp
        ((mem_recognizedLanguage_iff A).mp hw₁)
    rcases eq_or_ne w₂ [] with rfl | hw₂_ne
    · obtain ⟨p, hp_ne, hp_len, hp_ch, hp_head, hp_last⟩ :=
        hconn n hn (p₁.getLast hp₁_ne).1.2 v₀
      obtain ⟨hq_ne, hch_q, hhead_q, hlast_q⟩ :=
        append_walk_props A hp₁_ne hp_ne hch₁ hp_ch hp_head.symm
      have hacc : IsAcceptingWalk A (p₁ ++ p) :=
        ⟨hq_ne, hch_q, by rwa [hhead_q], by rwa [hlast_q, hp_last]⟩
      exact ⟨walkWord A p, by simp [hp_len], fun a ha ↦ mem_alphabet_of_mem_walkWord A ha,
        by simpa [walkWord_append] using IsAcceptingWalk.walkWord_mem_recognizedLanguage A hacc⟩
    · obtain ⟨p₂, _, ⟨hp₂_ne, hch₂, _, ht₂⟩, rfl⟩ :=
        (mem_recognizedWordsOfLen_iff A (List.length_pos_iff.mpr hw₂_ne)).mp
          ((mem_recognizedLanguage_iff A).mp hw₂)
      obtain ⟨p, hp_ne, hp_len, hp_ch, hp_head, hp_last⟩ :=
        hconn n hn (p₁.getLast hp₁_ne).1.2 (p₂.head hp₂_ne).1.1
      exact ⟨walkWord A p, by simp [hp_len], fun a ha ↦ mem_alphabet_of_mem_walkWord A ha,
        append_three_accepting A hp₁_ne hp_ne hp₂_ne hch₁ hp_ch hch₂ hi₁ ht₂ hp_head hp_last⟩

end TransitionMatrices

end Papers.arxiv_1908_09023
