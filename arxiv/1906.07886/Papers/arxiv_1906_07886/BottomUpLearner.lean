module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jane Chandlee, Remi Eyraud, Jeffrey Heinz,
   Adam Jardine, Jonathan Rawski, "Learning with Partially Ordered Representations",
   arXiv:1906.07886, https://arxiv.org/abs/1906.07886. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_07886.Grammars

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Antichain
import Mathlib.Order.Cover

/-!
# Bottom-Up Learning Algorithm and Correctness (Theorem 1)

This module formalizes Section 7 (Algorithm 1, `NextSupFact`, and Theorem 1) of Chandlee,
Eyraud, Heinz, Jardine, and Rawski, *"Learning with Partially Ordered Representations"*
(`arXiv:1906.07886`, `main.tex:878-981`).

## Main definitions

- `Papers.arxiv_1906_07886.QueueOrder`: a duplicate-free enumeration ordering for enqueueing
  a finite set of candidate superfactors into the FIFO queue `Q`.
- `Papers.arxiv_1906_07886.defaultQueueOrder`: canonical `QueueOrder` via `Finset.toList`.
- `Papers.arxiv_1906_07886.nextSupFact`: the covering relation `NextSupFact(s)` in the finite
  poset `SubfactK M k` (`main.tex:924-927`).
- `Papers.arxiv_1906_07886.filterCandidates`: the candidate filter `S'` in line 901 of
  Algorithm 1 (`alg2`, `main.tex:901`).
- `Papers.arxiv_1906_07886.bottomUpLearnerLoop`, `Papers.arxiv_1906_07886.bottomUpLearnerWith`,
  `Papers.arxiv_1906_07886.bottomUpLearner`: step-by-step formalization of Algorithm 1
  (`alg2`, `main.tex:890-909`) proved terminating via a DAG covering-weight measure.
- `Papers.arxiv_1906_07886.bottomUpLearnerMinimal`: minimal-element pruning of Algorithm 1's
  output yielding the unique antichain solution.

## Main results

- `Papers.arxiv_1906_07886.bottomUpLearnerWith_solvesLearningProblem`: Theorem 1
  (`main.tex:956-981`) proved for every valid FIFO queue ordering `ord`.
- `Papers.arxiv_1906_07886.bottomUpLearner_solvesLearningProblem` and
  `Papers.arxiv_1906_07886.bottomUpLearner_language_subset`: Theorem 1 for the default
  bottom-up learner and its target-language inclusion corollary.
- `Papers.arxiv_1906_07886.bottomUpLearnerMinimal_eq_minimalUnobserved`: pruning redundant
  constraints from Algorithm 1's output produces the exact minimal-constraint antichain
  `minimalUnobserved M k D`.
-/

public section

namespace Papers.arxiv_1906_07886

open FirstOrder

universe u v w

/-! ### Queue Ordering and `NextSupFact` (`main.tex:924-927`) -/

/-- A duplicate-free enumeration ordering converting a finite set into a list to enqueue in
Algorithm 1 (`main.tex:902`). -/
structure QueueOrder (β : Type*) where
  /-- Convert a finite set into a list of elements to enqueue. -/
  toList : Finset β → List β
  /-- Enqueued lists contain no duplicates. -/
  nodup : ∀ s, (toList s).Nodup
  /-- Enqueued lists contain the exact elements of the set. -/
  mem_iff : ∀ s x, x ∈ toList s ↔ x ∈ s

/-- Canonical `QueueOrder` backed by `Finset.toList`. -/
noncomputable def defaultQueueOrder (β : Type*) : QueueOrder β where
  toList := Finset.toList
  nodup := Finset.nodup_toList
  mem_iff _ _ := Finset.mem_toList

/-- Insert helper on `Finset (SubfactK M k)` using classical decidable equality. -/
noncomputable def insertSubfact {L : FirstOrder.Language.{u, v}} {α : Type w}
    (M : WordModel L α) (k : ℕ) (s : SubfactK M k)
    (S : Finset (SubfactK M k)) : Finset (SubfactK M k) := by
  classical
  exact insert s S

/-- Membership in `insertSubfact`. -/
theorem mem_insertSubfact_iff {L : FirstOrder.Language.{u, v}} {α : Type w}
    (M : WordModel L α) (k : ℕ) (s x : SubfactK M k)
    (S : Finset (SubfactK M k)) :
    x ∈ insertSubfact M k s S ↔ x = s ∨ x ∈ S := by
  classical
  simp [insertSubfact]

section Learner

variable {L : FirstOrder.Language.{u, v}} [L.IsRelational] [Finite (Σ n, L.Relations n)]
variable {α : Type w}

/-- `NextSupFact(s)` (`main.tex:924-927`): the set of immediate (least strict) superfactors
of `s` in the finite poset `SubfactK M k`, i.e., all `t` with `s ⋖ t`. -/
noncomputable def nextSupFact (M : WordModel L α) (k : ℕ) (s : SubfactK M k) :
    Finset (SubfactK M k) := by
  classical
  let _ : Fintype (SubfactK M k) := Fintype.ofFinite (SubfactK M k)
  exact Finset.univ.filter (fun t : SubfactK M k => s ⋖ t)

/-- Membership in `nextSupFact M k s` coincides with the covering relation `s ⋖ t`. -/
theorem mem_nextSupFact_iff (M : WordModel L α) (k : ℕ) (s t : SubfactK M k) :
    t ∈ nextSupFact M k s ↔ s ⋖ t := by
  classical
  simp [nextSupFact]

/-- Explicit characterization of `s ⋖ t` in `SubfactK M k` (`main.tex:927`). -/
theorem mem_nextSupFact_iff_strict (M : WordModel L α) (k : ℕ) (s t : SubfactK M k) :
    t ∈ nextSupFact M k s ↔ s < t ∧ ∀ u : SubfactK M k, s < u → ¬ u < t := by
  rw [mem_nextSupFact_iff, covBy_iff_lt_and_eq_or_eq]
  constructor
  · rintro ⟨hlt, hmid⟩
    refine ⟨hlt, fun u hsu hut => ?_⟩
    rcases hmid u hsu.le hut.le with rfl | rfl
    · exact lt_irrefl _ hsu
    · exact lt_irrefl _ hut
  · rintro ⟨hlt, hno⟩
    refine ⟨hlt, fun u hsu hut => ?_⟩
    rcases eq_or_lt_of_le hsu with rfl | hsu'
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hut with rfl | hut'
      · exact Or.inr rfl
      · exact False.elim (hno u hsu' hut')

/-- The filtered candidate set `S'` in Algorithm 1 (`main.tex:901`): immediate superfactors of `s`
of size `≤ k`, not above any element of `G`, and not yet visited in `V'`. -/
noncomputable def filterCandidates (M : WordModel L α) (k : ℕ)
    (G V' : Finset (SubfactK M k)) (s : SubfactK M k) : Finset (SubfactK M k) := by
  classical
  exact (nextSupFact M k s).filter (fun t => t.1.size ≤ k ∧ (¬ ∃ g ∈ G, g ≤ t) ∧ t ∉ V')

/-- Membership characterization for `filterCandidates`. -/
theorem mem_filterCandidates_iff (M : WordModel L α) (k : ℕ)
    (G V' : Finset (SubfactK M k)) (s t : SubfactK M k) :
    t ∈ filterCandidates M k G V' s ↔
      t ∈ nextSupFact M k s ∧ t.1.size ≤ k ∧ (¬ ∃ g ∈ G, g ≤ t) ∧ t ∉ V' := by
  classical
  simp [filterCandidates]

/-- `filterCandidates` is a subset of `nextSupFact`. -/
theorem filterCandidates_subset (M : WordModel L α) (k : ℕ)
    (G V' : Finset (SubfactK M k)) (s : SubfactK M k) :
    filterCandidates M k G V' s ⊆ nextSupFact M k s := by
  intro t ht
  exact ((mem_filterCandidates_iff M k G V' s t).1 ht).1

/-! ### DAG Covering-Weight Termination Measure -/

private theorem card_strictUpper_lt_of_covBy {U : Type*} [Fintype U] [PartialOrder U]
    [DecidableRel (fun a b : U => a < b)] {s t : U} (h : s ⋖ t) :
    (Finset.univ.filter (fun u : U => t < u)).card <
      (Finset.univ.filter (fun u : U => s < u)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ t, h.lt⟩, by simp⟩
  · intro u hu
    exact Finset.mem_filter.2 ⟨Finset.mem_univ u, h.lt.trans (Finset.mem_filter.1 hu).2⟩

private noncomputable def covWeight (M : WordModel L α) (k : ℕ) (s : SubfactK M k) : ℕ :=
  let _ : Fintype (SubfactK M k) := Fintype.ofFinite (SubfactK M k)
  let _ : DecidableRel (fun a b : SubfactK M k => a < b) := Classical.decRel _
  1 + ∑ t ∈ (nextSupFact M k s).attach, covWeight M k t.1
termination_by
  let _ : Fintype (SubfactK M k) := Fintype.ofFinite (SubfactK M k)
  let _ : DecidableRel (fun a b : SubfactK M k => a < b) := Classical.decRel _
  (Finset.univ.filter (fun u : SubfactK M k => s < u)).card
decreasing_by
  have hcov : s ⋖ t.1 := (mem_nextSupFact_iff M k s t.1).1 t.2
  exact card_strictUpper_lt_of_covBy hcov

private theorem covWeight_eq (M : WordModel L α) (k : ℕ) (s : SubfactK M k) :
    covWeight M k s = 1 + ∑ t ∈ nextSupFact M k s, covWeight M k t := by
  rw [covWeight]
  congr 1
  exact Finset.sum_attach (nextSupFact M k s) (covWeight M k)

private theorem covWeight_pos (M : WordModel L α) (k : ℕ) (s : SubfactK M k) :
    0 < covWeight M k s := by
  rw [covWeight_eq]
  omega

private noncomputable def queueWeight (M : WordModel L α) (k : ℕ)
    (Q : List (SubfactK M k)) : ℕ :=
  (Q.map (covWeight M k)).sum

private theorem queueWeight_cons (M : WordModel L α) (k : ℕ)
    (s : SubfactK M k) (rest : List (SubfactK M k)) :
    queueWeight M k (s :: rest) = covWeight M k s + queueWeight M k rest := by
  simp [queueWeight]

private theorem queueWeight_append (M : WordModel L α) (k : ℕ)
    (Q₁ Q₂ : List (SubfactK M k)) :
    queueWeight M k (Q₁ ++ Q₂) = queueWeight M k Q₁ + queueWeight M k Q₂ := by
  simp [queueWeight]

private theorem list_map_sum_eq_finset_sum {β : Type*} [DecidableEq β]
    (l : List β) (hnodup : l.Nodup) (f : β → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha, ht⟩
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa [List.mem_toFinset] using ha)]
    rw [ih ht]

private theorem queueWeight_enqueue_lt (M : WordModel L α) (k : ℕ)
    (ord : QueueOrder (SubfactK M k)) (s : SubfactK M k)
    (rest : List (SubfactK M k)) {S' : Finset (SubfactK M k)}
    (hsub : S' ⊆ nextSupFact M k s) :
    queueWeight M k (rest ++ ord.toList S') < queueWeight M k (s :: rest) := by
  classical
  rw [queueWeight_append, queueWeight_cons]
  have htoFinset : (ord.toList S').toFinset = S' := by
    ext x
    rw [List.mem_toFinset, ord.mem_iff]
  have hsum : queueWeight M k (ord.toList S') = ∑ t ∈ S', covWeight M k t := by
    change ((ord.toList S').map (covWeight M k)).sum = _
    rw [list_map_sum_eq_finset_sum (ord.toList S') (ord.nodup S') (covWeight M k), htoFinset]
  have hle : ∑ t ∈ S', covWeight M k t ≤ ∑ t ∈ nextSupFact M k s, covWeight M k t :=
    Finset.sum_le_sum_of_subset hsub
  have hlt : ∑ t ∈ nextSupFact M k s, covWeight M k t < covWeight M k s := by
    rw [covWeight_eq]
    omega
  omega

/-! ### Algorithm 1 (`alg2`, `main.tex:890-909`) -/

/-- Main loop of Algorithm 1 (`alg2`, `main.tex:896-905`), returning the final grammar `G` and
visited set `V`. -/
noncomputable def bottomUpLearnerLoop (M : WordModel L α) (k : ℕ)
    (D : Finset (List α)) (ord : QueueOrder (SubfactK M k))
    (Q : List (SubfactK M k)) (G V : Finset (SubfactK M k)) :
    Finset (SubfactK M k) × Finset (SubfactK M k) := by
  classical
  match Q with
  | [] => exact (G, V)
  | s :: rest =>
    let V' := insertSubfact M k s V
    if ∃ x ∈ D, s.1.SubfactorOf (M x) then
      let S' := filterCandidates M k G V' s
      exact bottomUpLearnerLoop M k D ord (rest ++ ord.toList S') G V'
    else
      exact bottomUpLearnerLoop M k D ord rest (insertSubfact M k s G) V'
termination_by queueWeight M k Q
decreasing_by
  · exact queueWeight_enqueue_lt M k ord s rest (filterCandidates_subset M k G V' s)
  · rw [queueWeight_cons]
    have hpos := covWeight_pos M k s
    omega

/-- Unfolding equation for `bottomUpLearnerLoop` on an empty queue. -/
theorem bottomUpLearnerLoop_nil (M : WordModel L α) (k : ℕ) (D : Finset (List α))
    (ord : QueueOrder (SubfactK M k)) (G V : Finset (SubfactK M k)) :
    bottomUpLearnerLoop M k D ord [] G V = (G, V) := by
  rw [bottomUpLearnerLoop]

/-- Unfolding equation for `bottomUpLearnerLoop` when the dequeued subfactor is observed in `D`. -/
theorem bottomUpLearnerLoop_cons_obs (M : WordModel L α) (k : ℕ) (D : Finset (List α))
    (ord : QueueOrder (SubfactK M k)) (s : SubfactK M k) (rest : List (SubfactK M k))
    (G V : Finset (SubfactK M k)) (hobs : ∃ x ∈ D, s.1.SubfactorOf (M x)) :
    bottomUpLearnerLoop M k D ord (s :: rest) G V =
      bottomUpLearnerLoop M k D ord
        (rest ++ ord.toList (filterCandidates M k G (insertSubfact M k s V) s))
        G (insertSubfact M k s V) := by
  rw [bottomUpLearnerLoop]
  simp only [hobs, dite_true]

/-- Unfolding equation for `bottomUpLearnerLoop` when the dequeued subfactor is unobserved. -/
theorem bottomUpLearnerLoop_cons_unobs (M : WordModel L α) (k : ℕ) (D : Finset (List α))
    (ord : QueueOrder (SubfactK M k)) (s : SubfactK M k) (rest : List (SubfactK M k))
    (G V : Finset (SubfactK M k)) (hunobs : ¬ ∃ x ∈ D, s.1.SubfactorOf (M x)) :
    bottomUpLearnerLoop M k D ord (s :: rest) G V =
      bottomUpLearnerLoop M k D ord rest
        (insertSubfact M k s G) (insertSubfact M k s V) := by
  rw [bottomUpLearnerLoop]
  simp only [hunobs, dite_false]

/-- Output grammar of Algorithm 1 (`alg2`, `main.tex:890-909`) for a specified FIFO queue
ordering `ord`, initialized with `Q = [⊥]`, `G = ∅`, `V = ∅`. -/
noncomputable def bottomUpLearnerWith (M : WordModel L α) (k : ℕ)
    (D : Finset (List α)) (ord : QueueOrder (SubfactK M k)) :
    Set (ConnectedStructureClass L) :=
  Subtype.val '' ((bottomUpLearnerLoop M k D ord [⊥] ∅ ∅).1 : Set (SubfactK M k))

/-- Membership characterization for `bottomUpLearnerWith`. -/
theorem mem_bottomUpLearnerWith_iff (M : WordModel L α) (k : ℕ)
    (D : Finset (List α)) (ord : QueueOrder (SubfactK M k))
    (c : ConnectedStructureClass L) :
    c ∈ bottomUpLearnerWith M k D ord ↔
      ∃ g ∈ (bottomUpLearnerLoop M k D ord [⊥] ∅ ∅).1, g.1 = c := by
  rfl

/-- Output grammar of Algorithm 1 (`alg2`, `main.tex:890-909`) with the canonical queue ordering
`defaultQueueOrder`. -/
noncomputable def bottomUpLearner (M : WordModel L α) (k : ℕ)
    (D : Finset (List α)) : Set (ConnectedStructureClass L) :=
  bottomUpLearnerWith M k D (defaultQueueOrder (SubfactK M k))

/-! ### Loop Invariants and Correctness Proof (Theorem 1, `main.tex:956-981`) -/

private structure LoopInvariant (M : WordModel L α) (k : ℕ) (D : Finset (List α))
    (Q : List (SubfactK M k)) (G V : Finset (SubfactK M k)) : Prop where
  grammar_unobserved : ∀ g ∈ G, ¬ ∃ x ∈ D, g.1.SubfactorOf (M x)
  visited_unobserved_mem_grammar : ∀ v ∈ V, (¬ ∃ x ∈ D, v.1.SubfactorOf (M x)) → v ∈ G
  visited_observed_covBy : ∀ u ∈ V, (∃ x ∈ D, u.1.SubfactorOf (M x)) →
    ∀ t : SubfactK M k, u ⋖ t → t ∈ V ∨ t ∈ Q ∨ ∃ g ∈ G, g ≤ t
  bot_seen : (⊥ : SubfactK M k) ∈ V ∨ (⊥ : SubfactK M k) ∈ Q

omit [Finite (Σ n, L.Relations n)] in
private theorem loopInvariant_init (M : WordModel L α) (k : ℕ) (D : Finset (List α)) :
    LoopInvariant M k D [⊥] ∅ ∅ where
  grammar_unobserved _ hg := False.elim (Finset.notMem_empty _ hg)
  visited_unobserved_mem_grammar _ hv := False.elim (Finset.notMem_empty _ hv)
  visited_observed_covBy _ hu := False.elim (Finset.notMem_empty _ hu)
  bot_seen := Or.inr List.mem_cons_self

private theorem loopInvariant_step_obs (M : WordModel L α) (k : ℕ) (D : Finset (List α))
    (ord : QueueOrder (SubfactK M k)) {s : SubfactK M k} {rest : List (SubfactK M k)}
    {G V : Finset (SubfactK M k)} (hinv : LoopInvariant M k D (s :: rest) G V)
    (hobs : ∃ x ∈ D, s.1.SubfactorOf (M x)) :
    LoopInvariant M k D
      (rest ++ ord.toList (filterCandidates M k G (insertSubfact M k s V) s))
      G (insertSubfact M k s V) := by
  refine
    { grammar_unobserved := hinv.grammar_unobserved
      visited_unobserved_mem_grammar := ?_
      visited_observed_covBy := ?_
      bot_seen := ?_ }
  · intro v hv hnot
    rcases (mem_insertSubfact_iff M k s v V).1 hv with rfl | hvV
    · exact False.elim (hnot hobs)
    · exact hinv.visited_unobserved_mem_grammar v hvV hnot
  · intro u hu huobs t hcov
    rcases (mem_insertSubfact_iff M k s u V).1 hu with rfl | huV
    · by_cases htV : t ∈ insertSubfact M k u V
      · exact Or.inl htV
      · by_cases htG : ∃ g ∈ G, g ≤ t
        · exact Or.inr (Or.inr htG)
        · refine Or.inr (Or.inl (List.mem_append_right rest ?_))
          rw [ord.mem_iff, mem_filterCandidates_iff]
          refine ⟨(mem_nextSupFact_iff M k u t).2 hcov, ?_, htG, htV⟩
          exact ((mem_subfactKUniv_iff M k t.1).1 t.2).2
    · rcases hinv.visited_observed_covBy u huV huobs t hcov with htV | htQ | htG
      · exact Or.inl ((mem_insertSubfact_iff M k s t V).2 (Or.inr htV))
      · rcases List.mem_cons.1 htQ with rfl | htRest
        · exact Or.inl ((mem_insertSubfact_iff M k t t V).2 (Or.inl rfl))
        · exact Or.inr (Or.inl (List.mem_append_left _ htRest))
      · exact Or.inr (Or.inr htG)
  · rcases hinv.bot_seen with hV | hQ
    · exact Or.inl ((mem_insertSubfact_iff M k s ⊥ V).2 (Or.inr hV))
    · rcases List.mem_cons.1 hQ with hEq | hRest
      · exact Or.inl ((mem_insertSubfact_iff M k s ⊥ V).2 (Or.inl hEq))
      · exact Or.inr (List.mem_append_left _ hRest)

omit [Finite (Σ n, L.Relations n)] in
private theorem loopInvariant_step_unobs (M : WordModel L α) (k : ℕ) (D : Finset (List α))
    {s : SubfactK M k} {rest : List (SubfactK M k)} {G V : Finset (SubfactK M k)}
    (hinv : LoopInvariant M k D (s :: rest) G V)
    (hunobs : ¬ ∃ x ∈ D, s.1.SubfactorOf (M x)) :
    LoopInvariant M k D rest (insertSubfact M k s G) (insertSubfact M k s V) := by
  refine
    { grammar_unobserved := ?_
      visited_unobserved_mem_grammar := ?_
      visited_observed_covBy := ?_
      bot_seen := ?_ }
  · intro g hg
    rcases (mem_insertSubfact_iff M k s g G).1 hg with rfl | hgG
    · exact hunobs
    · exact hinv.grammar_unobserved g hgG
  · intro v hv hnot
    rcases (mem_insertSubfact_iff M k s v V).1 hv with rfl | hvV
    · exact (mem_insertSubfact_iff M k v v G).2 (Or.inl rfl)
    · exact (mem_insertSubfact_iff M k s v G).2
        (Or.inr (hinv.visited_unobserved_mem_grammar v hvV hnot))
  · intro u hu huobs t hcov
    rcases (mem_insertSubfact_iff M k s u V).1 hu with rfl | huV
    · exact False.elim (hunobs huobs)
    · rcases hinv.visited_observed_covBy u huV huobs t hcov with htV | htQ | ⟨g, hg, hgt⟩
      · exact Or.inl ((mem_insertSubfact_iff M k s t V).2 (Or.inr htV))
      · rcases List.mem_cons.1 htQ with rfl | htRest
        · exact Or.inl ((mem_insertSubfact_iff M k t t V).2 (Or.inl rfl))
        · exact Or.inr (Or.inl htRest)
      · exact Or.inr (Or.inr ⟨g, (mem_insertSubfact_iff M k s g G).2 (Or.inr hg), hgt⟩)
  · rcases hinv.bot_seen with hV | hQ
    · exact Or.inl ((mem_insertSubfact_iff M k s ⊥ V).2 (Or.inr hV))
    · rcases List.mem_cons.1 hQ with hEq | hRest
      · exact Or.inl ((mem_insertSubfact_iff M k s ⊥ V).2 (Or.inl hEq))
      · exact Or.inr hRest

private theorem bottomUpLearnerLoop_preserves_invariant (M : WordModel L α) (k : ℕ)
    (D : Finset (List α)) (ord : QueueOrder (SubfactK M k)) :
    ∀ (n : ℕ) (Q : List (SubfactK M k)) (G V : Finset (SubfactK M k)),
      queueWeight M k Q ≤ n →
      LoopInvariant M k D Q G V →
      LoopInvariant M k D []
        (bottomUpLearnerLoop M k D ord Q G V).1
        (bottomUpLearnerLoop M k D ord Q G V).2 := by
  intro n
  induction n with
  | zero =>
    intro Q G V hle hinv
    cases Q with
    | nil =>
      simpa [bottomUpLearnerLoop_nil] using hinv
    | cons s rest =>
      rw [queueWeight_cons] at hle
      have hpos := covWeight_pos M k s
      omega
  | succ n ih =>
    intro Q G V hle hinv
    cases Q with
    | nil =>
      simpa [bottomUpLearnerLoop_nil] using hinv
    | cons s rest =>
      by_cases hobs : ∃ x ∈ D, s.1.SubfactorOf (M x)
      · rw [bottomUpLearnerLoop_cons_obs M k D ord s rest G V hobs]
        let V' := insertSubfact M k s V
        let S' := filterCandidates M k G V' s
        have hlt : queueWeight M k (rest ++ ord.toList S') < queueWeight M k (s :: rest) :=
          queueWeight_enqueue_lt M k ord s rest (filterCandidates_subset M k G V' s)
        exact ih (rest ++ ord.toList S') G V' (by omega)
          (loopInvariant_step_obs M k D ord hinv hobs)
      · rw [bottomUpLearnerLoop_cons_unobs M k D ord s rest G V hobs]
        have hlt : queueWeight M k rest < queueWeight M k (s :: rest) := by
          rw [queueWeight_cons]
          have hpos := covWeight_pos M k s
          omega
        exact ih rest (insertSubfact M k s G) (insertSubfact M k s V) (by omega)
          (loopInvariant_step_unobs M k D hinv hobs)

private theorem exists_covBy_of_ne_bot {U : Type*} [Finite U] [PartialOrder U] [OrderBot U]
    {u : U} (hu : u ≠ ⊥) : ∃ v : U, v ⋖ u := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let sLt : Finset U := Finset.univ.filter (fun v => v < u)
  have hne : sLt.Nonempty := ⟨⊥, Finset.mem_filter.2 ⟨Finset.mem_univ _, bot_lt_iff_ne_bot.2 hu⟩⟩
  obtain ⟨v, hv, hmax⟩ := sLt.exists_maximal hne
  have hvu : v < u := (Finset.mem_filter.1 hv).2
  refine ⟨v, hvu, fun {w} hvw hwu => ?_⟩
  have hle : w ≤ v := hmax (Finset.mem_filter.2 ⟨Finset.mem_univ w, hwu⟩) hvw.le
  exact not_le_of_gt hvw hle

private theorem covers_or_visited_of_terminal_invariant (M : WordModel L α) (k : ℕ)
    (D : Finset (List α)) {G V : Finset (SubfactK M k)}
    (hinv : LoopInvariant M k D [] G V) :
    ∀ u : SubfactK M k,
      (∃ g ∈ G, g ≤ u) ∨ (u ∈ V ∧ ∃ x ∈ D, u.1.SubfactorOf (M x)) := by
  classical
  let _ : Fintype (SubfactK M k) := Fintype.ofFinite (SubfactK M k)
  suffices h : ∀ (n : ℕ) (u : SubfactK M k),
      (Finset.univ.filter (fun v : SubfactK M k => v < u)).card ≤ n →
      (∃ g ∈ G, g ≤ u) ∨ (u ∈ V ∧ ∃ x ∈ D, u.1.SubfactorOf (M x)) by
    intro u
    exact h _ u le_rfl
  intro n
  induction n with
  | zero =>
    intro u hle
    have huBot : u = ⊥ := by
      by_contra hne
      have hmem : (⊥ : SubfactK M k) ∈ Finset.univ.filter (fun v : SubfactK M k => v < u) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, bot_lt_iff_ne_bot.2 hne⟩
      have hpos : 0 < (Finset.univ.filter (fun v : SubfactK M k => v < u)).card :=
        Finset.card_pos.2 ⟨⊥, hmem⟩
      omega
    subst huBot
    have hbotV : (⊥ : SubfactK M k) ∈ V := by
      rcases hinv.bot_seen with hV | hQ
      · exact hV
      · exact False.elim (List.not_mem_nil hQ)
    by_cases hobs : ∃ x ∈ D, (⊥ : SubfactK M k).1.SubfactorOf (M x)
    · exact Or.inr ⟨hbotV, hobs⟩
    · exact Or.inl ⟨⊥, hinv.visited_unobserved_mem_grammar ⊥ hbotV hobs, le_rfl⟩
  | succ n ih =>
    intro u hle
    by_cases huBot : u = ⊥
    · subst huBot
      have hbotV : (⊥ : SubfactK M k) ∈ V := by
        rcases hinv.bot_seen with hV | hQ
        · exact hV
        · exact False.elim (List.not_mem_nil hQ)
      by_cases hobs : ∃ x ∈ D, (⊥ : SubfactK M k).1.SubfactorOf (M x)
      · exact Or.inr ⟨hbotV, hobs⟩
      · exact Or.inl ⟨⊥, hinv.visited_unobserved_mem_grammar ⊥ hbotV hobs, le_rfl⟩
    · obtain ⟨v, hvu⟩ := exists_covBy_of_ne_bot huBot
      have hcard : (Finset.univ.filter (fun w : SubfactK M k => w < v)).card <
          (Finset.univ.filter (fun w : SubfactK M k => w < u)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hvu.lt⟩, by simp⟩
        · intro w hw
          exact Finset.mem_filter.2 ⟨Finset.mem_univ w, (Finset.mem_filter.1 hw).2.trans hvu.lt⟩
      rcases ih v (by omega) with ⟨g, hg, hgv⟩ | ⟨hvV, hvobs⟩
      · exact Or.inl ⟨g, hg, hgv.trans hvu.le⟩
      · rcases hinv.visited_observed_covBy v hvV hvobs u hvu with huV | huQ | huG
        · by_cases huobs : ∃ x ∈ D, u.1.SubfactorOf (M x)
          · exact Or.inr ⟨huV, huobs⟩
          · exact Or.inl ⟨u, hinv.visited_unobserved_mem_grammar u huV huobs, le_rfl⟩
        · exact False.elim (List.not_mem_nil huQ)
        · exact Or.inl huG

/-- Theorem 1 (`main.tex:956-981`), generalized over any valid FIFO queue ordering `ord`:
Algorithm 1 returns a grammar satisfying all three criteria of Definition `def:lp`. -/
theorem bottomUpLearnerWith_solvesLearningProblem (M : WordModel L α) (k : ℕ)
    (D : Finset (List α)) (ord : QueueOrder (SubfactK M k)) :
    SolvesLearningProblem M k D (bottomUpLearnerWith M k D ord) := by
  have hterm : LoopInvariant M k D []
      (bottomUpLearnerLoop M k D ord [⊥] ∅ ∅).1
      (bottomUpLearnerLoop M k D ord [⊥] ∅ ∅).2 :=
    bottomUpLearnerLoop_preserves_invariant M k D ord _ [⊥] ∅ ∅ le_rfl
      (loopInvariant_init M k D)
  refine solvesLearningProblem_of_covers_unobserved ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact (mem_unobservedSubfacts_iff M k D g.1).2 ⟨g.2, hterm.grammar_unobserved g hg⟩
  · intro u hu
    rcases (mem_unobservedSubfacts_iff M k D u).1 hu with ⟨huK, huNot⟩
    let u' : SubfactK M k := ⟨u, huK⟩
    rcases covers_or_visited_of_terminal_invariant M k D hterm u' with ⟨g, hg, hgu⟩ | ⟨_, hobs⟩
    · exact ⟨g.1, ⟨g, hg, rfl⟩, hgu⟩
    · exact False.elim (huNot hobs)

/-- Theorem 1 (`main.tex:956-981`): Algorithm 1 (`bottomUpLearner`) returns a grammar satisfying
Definition `def:lp` for every word model `M`, size bound `k`, and finite positive sample `D`. -/
theorem bottomUpLearner_solvesLearningProblem (M : WordModel L α) (k : ℕ)
    (D : Finset (List α)) :
    SolvesLearningProblem M k D (bottomUpLearner M k D) :=
  bottomUpLearnerWith_solvesLearningProblem M k D (defaultQueueOrder (SubfactK M k))

/-- Corollary of Theorem 1 (`main.tex:956-958`): for any target language `Lang ∈ ℒ(M, k)` and
finite sample `D ⊆ Lang`, the language learned by Algorithm 1 is contained in `Lang`. -/
theorem bottomUpLearner_language_subset (M : WordModel L α) (k : ℕ)
    {Lang : Language α} (hL : Lang ∈ languageClass M k)
    {D : Finset (List α)} (hD : ∀ w ∈ D, w ∈ Lang) :
    grammarLanguage M k (bottomUpLearner M k D) ≤ Lang :=
  (bottomUpLearner_solvesLearningProblem M k D).smallest Lang hL hD

/-- Every minimal unobserved `k`-subfactor is always included in Algorithm 1's output. -/
theorem minimalUnobserved_subset_bottomUpLearnerWith (M : WordModel L α) (k : ℕ)
    (D : Finset (List α)) (ord : QueueOrder (SubfactK M k)) :
    minimalUnobserved M k D ⊆ bottomUpLearnerWith M k D ord :=
  minimalUnobserved_subset_of_solvesLearningProblem
    (bottomUpLearnerWith_solvesLearningProblem M k D ord)

/-! ### Minimal-Constraint Antichain Refinement -/

/-- Pruning non-minimal constraints from Algorithm 1's output produces an antichain grammar. -/
noncomputable def bottomUpLearnerMinimal (M : WordModel L α) (k : ℕ)
    (D : Finset (List α)) (ord : QueueOrder (SubfactK M k)) :
    Set (ConnectedStructureClass L) :=
  let G := bottomUpLearnerWith M k D ord
  { g ∈ G | ∀ g' ∈ G, g' ≤ g → g' = g }

/-- `bottomUpLearnerMinimal` is an antichain under the subfactor partial order. -/
theorem isAntichain_bottomUpLearnerMinimal (M : WordModel L α) (k : ℕ)
    (D : Finset (List α)) (ord : QueueOrder (SubfactK M k)) :
    IsAntichain (· ≤ ·) (bottomUpLearnerMinimal M k D ord) := by
  intro a ha b hb hne hab
  exact hne (hb.2 a ha.1 hab)

/-- Pruning non-minimal elements from Algorithm 1's output yields the exact canonical minimal
unobserved grammar `minimalUnobserved M k D`. -/
theorem bottomUpLearnerMinimal_eq_minimalUnobserved (M : WordModel L α) (k : ℕ)
    (D : Finset (List α)) (ord : QueueOrder (SubfactK M k)) :
    bottomUpLearnerMinimal M k D ord = minimalUnobserved M k D := by
  have hsol := bottomUpLearnerWith_solvesLearningProblem M k D ord
  have hsub := minimalUnobserved_subset_of_solvesLearningProblem hsol
  have hGunobs : bottomUpLearnerWith M k D ord ⊆ unobservedSubfacts M k D :=
    (consistent_iff_subset_unobserved hsol.subset_subfactK).1 hsol.consistent
  ext g
  constructor
  · rintro ⟨hgG, hgMin⟩
    rcases exists_minimalUnobserved_le M k D (hGunobs hgG) with ⟨m, hm, hmg⟩
    have hEq : m = g := hgMin m (hsub hm) hmg
    exact hEq ▸ hm
  · intro hgMin
    have hmin := (mem_minimalUnobserved_iff M k D g).1 hgMin
    exact ⟨hsub hgMin, fun g' hg'G hg'g => hmin.2 g' (hGunobs hg'G) hg'g⟩

/-- `bottomUpLearnerMinimal` solves the learning problem (`def:lp`). -/
theorem bottomUpLearnerMinimal_solvesLearningProblem (M : WordModel L α) (k : ℕ)
    (D : Finset (List α)) (ord : QueueOrder (SubfactK M k)) :
    SolvesLearningProblem M k D (bottomUpLearnerMinimal M k D ord) := by
  rw [bottomUpLearnerMinimal_eq_minimalUnobserved]
  exact minimalUnobserved_solvesLearningProblem M k D

end Learner

end Papers.arxiv_1906_07886
